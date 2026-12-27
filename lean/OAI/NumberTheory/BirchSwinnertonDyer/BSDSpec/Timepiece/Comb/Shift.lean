module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs

/-!
# Translations in a net
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

/--
Translations at width r, with step s.

There is one operator for each directed edge. It slides exponents by s and −s
at the two ends, acts as identity on this edge's slot at width r,
and preserves seam kernels (every edge, every width).
Together they satisfy the chain and commutation relations.
-/
structure Translation (N : Net I X) (r s : ℝ) where
  U : Edge I → LM I (End X)
  slides_i (e) : N.Slides (U e) (ax e.i) s
  slides_j (e) : N.Slides (U e) (ax e.j) (-s)
  level (e k) : e.Away k → N.Level (U e) (ax k)
  fixed (e) : N.wr e r 0 * U e = N.wr e r 0
  flip (e) : U e * U e.rev = 1
  chain {e f g} : Spans e f g → U e * U f = U g
  commute (e f) : Commute (U e) (U f)
  preserves (e) : N.Preserves (U e)

/-- The monomial relation at all multiples of r. -/
def Translation.Thin {N : Net I X} {r s : ℝ} (t : Translation N r s) (e : Edge I) : Prop :=
  ∀ m : ℕ, N.wr e (m * r) 0 * (t.U e - 1)^m = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
