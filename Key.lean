import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Gap
variable {A B : Type}

def Same (a : ℤ → A) (k : ℕ) (s t : ℤ) :=
  ∀ i : ℕ, i < k → a (s+i) = a (t+i)

def Sep (a : ℤ → A) (k m : ℕ) :=
  ∃ f : Fin m → ℤ, ∀ i j, Same a k (f i) (f j) → i = j

lemma restrictWord {a : ℤ → A} {k : ℕ} {s t : ℤ}
    (h : Same a (k+1) s t) : Same a k s t :=
  fun i hi => h i (by omega)

lemma branch {a : ℤ → A} {k m : ℕ} (h : Sep a k m)
    {s t : ℤ} (e : Same a k s t) (ne : ¬ Same a (k+1) s t) :
    Sep a (k+1) (m+1) := by
  obtain ⟨f,hf⟩ := h
  have aux : ∃ z, ∀ i, ¬ Same a (k+1) z (f i) := by
    by_contra! bad
    obtain ⟨i,hi⟩ := bad s
    obtain ⟨j,hj⟩ := bad t
    have ij := hf i j (fun l hl =>
      ((restrictWord hi l hl).symm.trans (e l hl)).trans (restrictWord hj l hl))
    subst j
    exact ne (fun l hl => (hi l hl).trans (hj l hl).symm)
  obtain ⟨z,hz⟩ := aux
  refine ⟨Fin.cons (α := fun _ => ℤ) z f, ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
  · exact fun _ => True.intro
  · exact fun h => (hz _ h).elim
  · exact fun h => (hz _ (fun l hl => (h l hl).symm)).elim
  · exact fun h => congrArg Fin.succ (hf _ _ (restrictWord h))

def Fixed (a : ℤ → A) (p : ℕ) := ∀ t, a (t + p) = a t

lemma deterministic {a : ℤ → A} {n k : ℕ} (hn : 0 < k)
    (det : ∀ s t, Same a k s t → Same a (k+1) s t)
    (bad : ¬ Fixed a n.factorial) : Sep a k (n+1) := by
  unfold Fixed at bad
  obtain ⟨z,hz⟩ := not_forall.mp bad
  let f : Fin (n+1) → ℤ := fun i => z - n + i.val
  have aux (i j : Fin (n+1)) (lt : i.val < j.val) (e : Same a k (f i) (f j)) : False := by
    have slide (r : ℕ) : Same a k (f i+r) (f j+r) := by
      induction r with
      | zero => simpa using e
      | succ r ih =>
        intro l hl
        convert det _ _ ih (l+1) (by omega) using 2 <;> omega
    let p := j.val - i.val
    have step (x : ℤ) (hx : z ≤ x) : a (x + p) = a x := by
      have h := (slide (x - f i).toNat 0 hn).symm
      dsimp [f,p] at *
      convert h using 2 <;> omega
    have iter (r : ℕ) : a (z + ↑(p*r : ℕ)) = a z := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, Nat.cast_add, ← add_assoc, step _ (by omega), ih]
    obtain ⟨r,hr⟩ := Nat.dvd_factorial (m := p) (by unfold p; omega) (show p ≤ n by unfold p; omega)
    exact hz (hr.symm ▸ iter r)
  refine ⟨f, ?_⟩
  intro i j h
  rcases lt_trichotomy i.val j.val with l|e|l
  · exact (aux i j l h).elim
  · exact Fin.ext e
  · exact (aux j i l (fun t ht => (h t ht).symm)).elim

theorem wordGap {a : ℤ → A} {n : ℕ} (bad : ¬ Fixed a n.factorial) :
    Sep a n (n+1) := by
  have aux (k : ℕ) (le : k ≤ n) : Sep a k (k+1) ∨ Sep a n (n+1) := by
    induction k with
    | zero => exact Or.inl ⟨fun _ => 0, fun i j _ => Fin.ext (by omega)⟩
    | succ k ih =>
      rcases ih (by omega) with h|h
      · by_cases det : ∀ s t, Same a k s t → Same a (k+1) s t
        · by_cases hk : k = 0
          · subst k
            exfalso
            apply bad
            intro t
            simpa using det (t+n.factorial) t (fun i hi => by omega) 0 (by omega)
          obtain ⟨f,hf⟩ := deterministic (by omega : 0 < k) det bad
          by_cases kn : k ≤ n
          · exact Or.inr ⟨f,fun i j e => hf i j (fun r hr => e r (by omega))⟩
          · omega
        · push Not at det
          obtain ⟨s,t,e,ne⟩ := det
          exact Or.inl (branch h e ne)
      · exact Or.inr h
  exact (aux n le_rfl).elim id id

/-- The two words can have different alphabets. The block labels need only
distinguish the two observations, not equal the observations. -/
theorem gridGap {C : Type} [Fintype C] {n : ℕ} (a : ℤ → A) (b : ℤ → B)
    (block : ℤ → ℤ → C)
    (readout : ∀ s t u v, block s t = block u v →
      Same a n s u ∧ Same b n t v)
    (small : Fintype.card C < (n+1)*(n+1)) :
    Fixed a n.factorial ∨ Fixed b n.factorial := by
  by_contra! bad
  obtain ⟨f,hf⟩ := wordGap bad.1
  obtain ⟨g,hg⟩ := wordGap bad.2
  let h : Fin (n+1) × Fin (n+1) → C := fun p => block (f p.1) (g p.2)
  have hinj : Function.Injective h := by
    intro p q e
    obtain ⟨h₁,h₂⟩ := readout _ _ _ _ e
    exact Prod.ext (hf _ _ h₁) (hg _ _ h₂)
  have le := Fintype.card_le_of_injective h hinj
  rw [Fintype.card_prod, Fintype.card_fin] at le
  exact (not_lt_of_ge le) small

variable {G : Type} [AddCommGroup G]
noncomputable section

def diff (v : G) (f : G → ℝ) (x : G) := f (x+v) - f x

def mixed : List G → (G → ℝ) → G → ℝ
  | [], f => f
  | v :: vs, f => diff v (mixed vs f)

def Bdd (f : G → ℝ) := ∃ M, ∀ x, |f x| ≤ M

lemma commute (w : G) (vs : List G) (f : G → ℝ) :
    mixed vs (diff w f) = diff w (mixed vs f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [mixed, ih, mixed]
    funext x
    unfold diff
    rw [add_right_comm x v w]
    ring

lemma shiftEq {u v : G} {f : G → ℝ} (e : ∀ x, f (x+u) = f (x+v)) (vs : List G) :
    ∀ x, mixed vs f (x+u) = mixed vs f (x+v) := by
  induction vs with
  | nil => exact e
  | cons w vs ih =>
    intro x
    simp only [mixed, diff, add_right_comm x u w, add_right_comm x v w, ih]

lemma boundedDiff {f : G → ℝ} (h : Bdd f) (w : G) : Bdd (diff w f) := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M+M,fun x => (abs_sub _ _).trans (add_le_add (hM _) (hM _))⟩

lemma linearZero {f : G → ℝ} {w : G} (h : Bdd f)
    (eq : ∀ x, diff w (diff w f) x = 0) : ∀ x, diff w f x = 0 := by
  obtain ⟨M,hM⟩ := h
  intro x
  have inc (n : ℕ) : diff w f (x+n • w) = diff w f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      exact (sub_eq_zero.mp (eq _)).trans ih
  have lin (n : ℕ) : f (x+n • w) - f x = (n:ℝ) * diff w f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
      have he := inc n
      unfold diff at he ih ⊢
      linarith
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt ((M+M) / |diff w f x|)
  have lt := (div_lt_iff₀ (abs_pos.mpr ne)).mp hn
  have le := (abs_sub (f (x+n • w)) (f x)).trans (add_le_add (hM _) (hM _))
  rw [lin,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at le
  exact (not_lt_of_ge le) lt

/-- In the quotient by the known periods of f, w is a common positive
multiple of the steps (zero multiples work as well). -/
theorem liftPeriod (vs : List G) (w : G) (f : G → ℝ) (bd : Bdd f)
    (common : ∀ v ∈ vs, ∃ m : ℕ, ∀ x, f (x+w) = f (x+m • v))
    (kill : ∀ x, mixed vs f x = 0) : ∀ x, f (x+w) = f x := by
  induction vs generalizing f with
  | nil =>
    change ∀ x, f x = 0 at kill
    exact fun x => (kill _).trans (kill x).symm
  | cons v vs ih =>
    obtain ⟨m,hm⟩ := common v (by simp)
    have per (x : G) (k : ℕ) : mixed vs f (x+k • v) = mixed vs f x := by
      induction k with
      | zero => simp
      | succ k h =>
        rw [succ_nsmul, ← add_assoc]
        exact (sub_eq_zero.mp (kill _)).trans h
    have z (x : G) : mixed vs (diff w f) x = 0 := by
      rw [commute, diff, shiftEq hm vs, per, sub_self]
    have com : ∀ u ∈ vs, ∃ k : ℕ, ∀ x, diff w f (x+w) = diff w f (x+k • u) := by
      intro u hu
      obtain ⟨k,hk⟩ := common u (List.mem_cons_of_mem _ hu)
      exact ⟨k,shiftEq hk [w]⟩
    have d := ih _ (boundedDiff bd w) com z
    exact fun x => sub_eq_zero.mp (linearZero bd (w := w) (fun y => sub_eq_zero.mpr (d y)) x)

/-- A word reads every coset; the set R indexes representatives.
Completeness is expressed by equivalence of translates of the function. -/
def traceWord {R : Type} (r : R → G) (u : G) (y : G → ℝ) (t : ℤ) (i : R) :=
  y (r i + t • u)

def Covers {R : Type} (r : R → G) (u : G) (y : G → ℝ) :=
  ∀ x, ∃ i t, ∀ a, y (x+a) = y (r i + (t:ℤ) • u + a)

lemma traceLift {R : Type} (r : R → G) (u w : G) (vs : List G)
    (f : G → ℝ) (bd : Bdd f) (q : ℕ)
    (cover : Covers r u (mixed vs f))
    (common : ∀ v ∈ q • u :: vs, ∃ m : ℕ, ∀ x, f (x+w) = f (x+m • v))
    (fix : Fixed (traceWord r u (mixed vs f)) q) : ∀ x, f (x+w) = f x := by
  apply liftPeriod (q • u :: vs) w f bd common
  intro x
  obtain ⟨i,t,ht⟩ := cover x
  have h := congrFun (fix t) i
  simp [traceWord,add_zsmul,← add_assoc] at h
  have b := ht 0
  simp only [add_zero] at b
  rw [mixed,diff,ht (q • u),b,h,sub_self]

theorem pairRigidity {C R S : Type} [Fintype C] {n : ℕ}
    (f g : G → ℝ) (bf : Bdd f) (bg : Bdd g)
    (vs ws : List G) (r : R → G) (s : S → G) (u v w z : G)
    (cf : Covers r u (mixed vs f)) (cg : Covers s v (mixed ws g))
    (mf : ∀ a ∈ n.factorial • u :: vs, ∃ m : ℕ, ∀ x, f (x+w) = f (x+m • a))
    (mg : ∀ a ∈ n.factorial • v :: ws, ∃ m : ℕ, ∀ x, g (x+z) = g (x+m • a))
    (block : ℤ → ℤ → C)
    (readout : ∀ i j k l, block i j = block k l →
      Same (traceWord r u (mixed vs f)) n i k ∧
      Same (traceWord s v (mixed ws g)) n j l)
    (small : Fintype.card C < (n+1)*(n+1)) :
    (∀ x, f (x+w) = f x) ∨ (∀ x, g (x+z) = g x) := by
  exact (gridGap _ _ block readout small).imp
    (traceLift _ _ _ _ _ bf _ cf mf) (traceLift _ _ _ _ _ bg _ cg mg)

/-- After choosing common w_i, a fixed finite list of subgroups suffices.
H is the family of period membership predicates and K is contained in
each H_i + ℤ w_i. -/
theorem uniformCover {I : Type} [Fintype I] [Nonempty I]
    (F : I → G → ℝ) (w : I → G) (H : I → G → Prop) (K : G → Prop)
    (base : ∀ i a, H i a → ∀ x, F i (x+a) = F i x)
    (inc : ∀ i a, K a → ∃ b : G, H i b ∧ ∃ m : ℤ, a = b + m • w i)
    (pairs : ∀ i j, i ≠ j →
        (∀ x, F i (x+w i) = F i x) ∨ (∀ x, F j (x+w j) = F j x)) :
    ∃ i, ∀ a, K a → H i a → ∀ x, (∑ j, F j (x+a)) = ∑ j, F j x := by
  classical
  have pick : ∃ i, ∀ j, j ≠ i → ∀ x, F j (x+w j) = F j x := by
    by_cases h : ∀ j x, F j (x+w j) = F j x
    · exact ⟨Classical.arbitrary I,fun j _ => h j⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,fun j hj => (pairs j i hj).resolve_right hi⟩
  obtain ⟨i,hi⟩ := pick
  refine ⟨i,?_⟩
  intro a ha hia x
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j
    exact base _ _ hia _
  have natPer (y : G) (n : ℕ) : F j (y+n • w j) = F j y := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,← add_assoc,hi j e,ih]
  obtain ⟨b,hb,m,hm⟩ := inc j a ha
  rw [hm,← add_assoc,← base j b hb x]
  cases m with
  | ofNat n => simpa using natPer (x+b) n
  | negSucc n =>
    have h := natPer (x+b - (n+1) • w j) (n+1)
    rw [sub_add_cancel] at h
    simpa [sub_eq_add_neg] using h.symm

end

variable {I : Type} [Fintype I]

lemma mixedZero (vs : List G) (f : G → ℝ)
    (h : ∃ a ∈ vs, ∀ x, f (x+a) = f x) : ∀ x, mixed vs f x = 0 := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    obtain ⟨a,ha,hh⟩ := h
    rcases List.mem_cons.mp ha with e|e
    · subst a
      intro x
      have he := shiftEq (u := v) (v := 0) (f := f) (by simpa using hh) vs x
      rw [mixed,diff,he,add_zero,sub_self]
    · intro x
      have hz := ih ⟨a,e,hh⟩
      rw [mixed,diff,hz,hz,sub_self]

lemma mixedSum (vs : List G) (F : I → G → ℝ) (x : G) :
    mixed vs (fun t => ∑ i, F i t) x = ∑ i, mixed vs (F i) x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    simp only [mixed,diff,ih,Finset.sum_sub_distrib]

def Isolates (vs : List G) (F : I → G → ℝ) (i : I) :=
  ∀ j, j ≠ i → ∃ a ∈ vs, ∀ x, F j (x+a) = F j x

lemma isolation {vs : List G} {F : I → G → ℝ} {i : I}
    (iso : Isolates vs F i) (x : G) :
    mixed vs (fun t => ∑ j, F j t) x = mixed vs (F i) x := by
  classical
  rw [mixedSum, Finset.sum_eq_single i]
  · intro j _ ne
    exact mixedZero _ _ (iso j ne) _
  · simp

def stencil : List G → Set G
  | [] => {0}
  | v :: vs => stencil vs ∪ ((v + ·) '' stencil vs)

lemma localDiff (f : G → ℝ) (vs : List G) (x y : G)
    (h : ∀ a ∈ stencil vs, f (x+a) = f (y+a)) :
    mixed vs f x = mixed vs f y := by
  induction vs generalizing x y with
  | nil => simpa [mixed] using h 0 (by simp [stencil])
  | cons v vs ih =>
    rw [mixed,diff,diff]
    congr 1
    · apply ih
      intro a ha
      rw [add_assoc,add_assoc]
      exact h (v+a) (Or.inr ⟨a,ha,rfl⟩)
    · exact ih _ _ (fun a ha => h a (Or.inl ha))

def Fits {R : Type} (B : Set G) (vs : List G) (r : R → G) (u : G) (n : ℕ) :=
  ∀ i, ∀ l : ℕ, l < n → ∀ a ∈ stencil vs, r i + l • u + a ∈ B

lemma readWord {R : Type} {F : I → G → ℝ} {i : I} {vs : List G}
    {r : R → G} {u v : G} {n : ℕ} {W : Set G}
    (iso : Isolates vs F i) (per : ∀ x, F i (x+v) = F i x)
    (fits : Fits W vs r u n)
    (p q s t : ℤ)
    (agree : ∀ a ∈ W, (∑ j, F j (p • u + q • v + a)) =
                        ∑ j, F j (s • u + t • v + a)) :
    Same (traceWord r u (mixed vs (F i))) n p s := by
  have perN (x : G) (k : ℕ) : F i (x+k • v) = F i x := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,← add_assoc,per,ih]
  have perZ (k : ℤ) (x : G) : F i (x+k • v) = F i x := by
    cases k with
    | ofNat k => simpa using perN x k
    | negSucc k =>
      have he := perN (x - (k+1) • v) (k+1)
      rw [sub_add_cancel] at he
      simpa [sub_eq_add_neg] using he.symm
  intro l hl
  funext b
  let d := r b + l • u
  have eq := localDiff (fun x => ∑ j, F j x) vs
    (p • u + q • v + d) (s • u + t • v + d)
    (fun a ha => by
      rw [add_assoc (p • u + q • v),add_assoc (s • u + t • v)]
      exact agree (d+a) (fits b l hl a ha))
  have obs (m k : ℤ) :
      mixed vs (fun x => ∑ j, F j x) (m • u + k • v + d) =
        traceWord r u (mixed vs (F i)) (m+l) b := by
    rw [isolation iso,add_right_comm]
    have h := shiftEq (u := k • v) (v := 0) (f := F i)
      (by simpa using perZ k) vs (m • u+d)
    rw [h,add_zero]
    simp [traceWord,d,add_zsmul,add_left_comm]
  exact (obs p q).symm.trans (eq.trans (obs s t))

/-- The label type is the set of actual W-blocks of the system;
equal labels certify equality on W. -/
theorem blockRigidity {C R S : Type} [Fintype C] {n : ℕ}
    (F : I → G → ℝ) (i j : I) (bf : Bdd (F i)) (bg : Bdd (F j))
    (vs ws : List G) (r : R → G) (s : S → G) (u v w z : G)
    (cf : Covers r u (mixed vs (F i))) (cg : Covers s v (mixed ws (F j)))
    (mf : ∀ a ∈ n.factorial • u :: vs, ∃ m : ℕ, ∀ x, F i (x+w) = F i (x+m • a))
    (mg : ∀ a ∈ n.factorial • v :: ws, ∃ m : ℕ, ∀ x, F j (x+z) = F j (x+m • a))
    (iso : Isolates vs F i) (iso' : Isolates ws F j)
    (per : ∀ x, F i (x+v) = F i x) (per' : ∀ x, F j (x+u) = F j x)
    (W : Set G) (fit : Fits W vs r u n) (fit' : Fits W ws s v n)
    (block : G → C)
    (locality : ∀ x y, block x = block y → ∀ a ∈ W,
      (∑ k, F k (x+a)) = ∑ k, F k (y+a))
    (small : Fintype.card C < (n+1)*(n+1)) :
    (∀ x, F i (x+w) = F i x) ∨ (∀ x, F j (x+z) = F j x) := by
  refine pairRigidity _ _ bf bg vs ws r s u v w z cf cg mf mg
    (fun p q => block (p • u + q • v)) ?_ small
  intro p q m l h
  refine ⟨readWord iso per fit p q m l (locality _ _ h), ?_⟩
  apply readWord iso' per' fit' q p l m
  rw [add_comm (q • v),add_comm (l • v)]
  exact locality _ _ h


/-- A single finite-window test for a sum of bounded layers.
All direction data can be chosen before the function F is known. -/
theorem finiteWindowCover [Nonempty I] {R C : Type} [Fintype C]
    (F : I → G → ℝ) (H : I → G → Prop) (K : G → Prop)
    (w : I → G) (u : I → I → G) (vs : I → List G)
    (r : I → I → R → G) (W : Set G) (n : ℕ)
    (bd : ∀ i, Bdd (F i))
    (base : ∀ i a, H i a → ∀ x, F i (x+a) = F i x)
    (inc : ∀ i a, K a → ∃ b : G, H i b ∧ ∃ m : ℤ, a = b + m • w i)
    (iso : ∀ i, Isolates (vs i) F i)
    (cross : ∀ i j, i ≠ j → H j (u i j))
    (cover : ∀ i j, i ≠ j → Covers (r i j) (u i j) (mixed (vs i) (F i)))
    (fit : ∀ i j, i ≠ j → Fits W (vs i) (r i j) (u i j) n)
    (common : ∀ i j, i ≠ j → ∀ a ∈ n.factorial • u i j :: vs i,
      ∃ m : ℕ, ∀ x, F i (x+w i) = F i (x+m • a))
    (block : G → C)
    (locality : ∀ x y, block x = block y → ∀ a ∈ W,
      (∑ k, F k (x+a)) = ∑ k, F k (y+a))
    (small : Fintype.card C < (n+1)*(n+1)) :
    ∃ i, ∀ a, K a → H i a → ∀ x, (∑ j, F j (x+a)) = ∑ j, F j x := by
  apply uniformCover F w H K base inc
  intro i j h
  exact blockRigidity F i j (bd i) (bd j) (vs i) (vs j) (r i j) (r j i)
    (u i j) (u j i) (w i) (w j) (cover i j h) (cover j i h.symm)
    (common i j h) (common j i h.symm) (iso i) (iso j)
    (base i _ (cross j i h.symm)) (base j _ (cross i j h)) W
    (fit i j h) (fit j i h.symm) block locality small

end Gap
#print axioms Gap.finiteWindowCover
#print axioms Gap.isolation
#print axioms Gap.readWord
#print axioms Gap.blockRigidity
#print axioms Gap.wordGap
#print axioms Gap.gridGap
#print axioms Gap.linearZero
#print axioms Gap.liftPeriod
#print axioms Gap.traceLift
#print axioms Gap.pairRigidity
#print axioms Gap.uniformCover
