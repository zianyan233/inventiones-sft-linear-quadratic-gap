# A gap between linear and quadratic block growth for shifts of finite type in every dimension

[Zenodo DOI](https://doi.org/10.5281/zenodo.25742086)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Meyerovitch, §6.5, final paragraph](https://arxiv.org/pdf/0902.0223#page=16). Neither polynomial growth exponent of a nonempty finite-alphabet Z^d SFT lies strictly between one and two. The paper proves the full result; Lean verifies the finite-window cover implication for bounded layers.

[Meyerovitch 作者稿 §6.5 末段](https://arxiv.org/pdf/0902.0223#page=16)。任意维非空有限字母表有限型子移位的上下多项式增长指数均不能严格介于 1 和 2。纸面证明完整，Lean 验证有界层的有限窗口覆盖推论。

## Verification

Lean 4.36.0: Key.lean, 11 standard-axiom checks including Gap.finiteWindowCover. The common layer construction, lattice data, scale selection, SFT coding and graph count, and final asymptotics are proved on paper. Six-page PDF built offline with Tectonic.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Inventiones mathematicae 184 (2011), 567–589 · Tom Meyerovitch](https://doi.org/10.1007/s00222-010-0296-1)
- [Author version §6.5, p. 16, unnumbered realization target](https://arxiv.org/pdf/0902.0223#page=16)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
