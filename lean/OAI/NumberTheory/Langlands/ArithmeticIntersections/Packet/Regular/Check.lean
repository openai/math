module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Compatible

/-!
# Test boxes for interpolation

At a given scale a Check has pairs (x,y) of subobjects, the first in
the original product and the second in the twin product. It has
a filter, saying when a condition can be guaranteed. Along this filter:

* x is generated, of comparable size to the normalization, and
  projects injectively modulo the gauge;
* y is supported in the twin wires;
* D contains the rectangle.

Within any frequent set of tests, finitely many of the y's span.

A `Run` over scales has in addition to compatibility: mass tends
to zero and is eventually positive, and Checks eventually exist with
a uniform constant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology
open scoped Pointwise

variable {S : Space} {P : Palette S} {g : Sym} {s : Set Wire}
variable {α : Type} {l : Filter α} {M : α → Mirror P g s}

structure Check (N : Mirror P g s) (c : ℝ) where
  E : Type
  filt : Filter E
  ne : filt.NeBot
  x : E → Cut S
  y : E → Cut S
  test : ∀ᶠ e in filt,
    Gen P .one (x e) ∧
    c * N.mass ≤ P.base.size (x e) ∧ P.base.size (x e) ≤ N.mass ∧
    x e ⊓ N.B.lo = P.base.lo ∧
    (g • P.base).Has (y e) ∧ Supports (g • s) (y e) ∧
    P.base.rect (g • P.base) (x e) (y e) ≤ N.D
  span (p : E → Prop) : (∃ᶠ e in filt, p e) →
    ∃ u : Finset E, (∀ e ∈ u, p e) ∧ (g • P.base).hi ≤ (g • P.base).lo ⊔ u.sup y

attribute [instance] Check.ne


structure Run (l : Filter α) (M : α → Mirror P g s)
    : Prop extends Compatible l M where
  shrink : Tendsto (fun t => (M t).mass) l (𝓝 0)
  pos : ∀ᶠ t in l, 0 < (M t).mass
  check : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in l, Nonempty (Check (M t) c)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
