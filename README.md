# When is the determinant an isomorphism on a McKay critical group?

**New Kingbol** · Preprint, 2026

[Read the paper (PDF)](paper/mckay-determinant-isomorphisms.pdf) · [LaTeX source](paper/mckay-determinant-isomorphisms.tex) · [Lean proofs](lean/MovingPlanes.lean) · [Citation metadata](CITATION.cff)

## The classification

Let $G$ be a nontrivial finite group and $V$ a faithful complex representation of determinant one. The paper gives a proof of the classification asked for by [Benkart, Klivans and Reiner, Question 6.11](https://arxiv.org/pdf/1601.06849v2#page=26), and of the completeness of the list in [Gaetz, Theorem 8 and Question 2](https://www-users.cse.umn.edu/`reiner/HonorsTheses/Gaetz_thesis.pdf#page=14).

Theorem 1 states that the natural map

$$
\det\colon K(V)\longrightarrow \operatorname{Hom}(G,\mathbb C^\times)
$$

is an isomorphism precisely in the following cases, after removing the fixed subspace of $V$.

- The remaining representation has dimension two.
- It is the complexification of a three-dimensional rotation representation with image an odd dihedral group of order $2n$ for odd $n\geq 3$, the tetrahedral group $A_4$, or the icosahedral group $A_5$.

The statement allows all faithful parametrizations of these images. For the trivial group both sides of the map are trivial.

## Proof

Sections 2 and 3 separate the character product by prime and bound each Galois orbit in terms of the moving rank $r(g)=\operatorname{rank}(V(g)-I)$.

Sections 4 and 5 prove a common plane theorem. Suppose $G$ has elements whose orders have at least two distinct prime factors, and the character differences $\dim V-\operatorname{tr} V(g)$ are algebraic units on all such elements. They then move the same plane, on which the whole group acts faithfully. Comparison with the binary lift gives the bound

$$
|\ker(\det)|\geq \prod_{[g]\ne[1]} \frac{r(g)}{2},
$$

with one factor for each nonidentity conjugacy class.

Sections 6–9 treat groups whose nonidentity elements have prime power order. The classification of these groups is used in Section 9. The appendix proves the three character-group obstructions needed from [Determinant quotients of critical groups and moments on Cayley graphs](https://github.com/NewKingbol/determinant-quotients-of-critical-groups).

## Lean verification

Six lemmas have machine-checked proofs. The full classification is a written proof in the paper.

| Declaration | Scope |
| --- | --- |
| `norm_rigidity` | Each factor in a finite product of numbers in $[0,1]$ is one if the product is at least one. |
| `commuting_projections` | Self-adjoint idempotents commute when their compression is idempotent in a proper star ring. |
| `fixed_product` | The fixed set of a product of commuting elements of coprime orders is the intersection of their fixed sets. |
| `class_bound` | The local inequalities in Section 7 give at most two nonidentity $q$-classes. |
| `two_classes` | Two classes force equality in both numerical bounds. |
| `equal_exponents` | The cyclic-subgroup count in Section 8 forces equal exponents under the stated inequalities. |

The project pins Lean 4.37.1 and Mathlib. With [Elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake exe cache get
lake env lean -DwarningAsError=true lean/MovingPlanes.lean
```

The file prints the axiom dependencies of all six declarations.

## Building the paper

The LaTeX file includes the figure and bibliography. With [Tectonic](https://tectonic-typesetting.github.io/) installed, run

```sh
mkdir -p build
tectonic --outdir build paper/mckay-determinant-isomorphisms.tex
```

## Citation

New Kingbol. *When is the determinant an isomorphism on a McKay critical group?* Preprint, 2026.

## AI assistance

OpenAI Codex (model `gpt-6.3-astra`) assisted with the proofs, the manuscript and the Lean formalization.
