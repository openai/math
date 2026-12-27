module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Core

/-!
# Interpolating differential forms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}


variable {V : Type} [AddCommGroup V] [Module k V]

/-- Flat pencil test: the assignment of a "value" in V to each tangent vector
is homogeneous and the trace of these values along any split unramified fiber
of a flat pencil (away from the puncture) vanishes. -/
structure FlatTest (v : k →+* ℂ)
    (H : ∀ x : Y.space.pt (.id k), Y.space.Tangent x → V) : Prop where
  homogeneous (x u) (a : k) : H x (a • u) = a • H x u
  trace (B : QP k) (t : Y ⟶ B) (e : B.space.pt (.id k)) : FlatTarget v t e →
    ∀ b, b ≠ e → Clear t v b →
    ∀ (u : B.space.Tangent b) (w : ∀ x : {x // t.hom.app _ x = b}, Y.space.Tangent x.val),
      (∀ x, t.hom.tangentTo x.property (w x) = u) →
      (∑ᶠ x, H x.val (w x)) = 0

/-- A universal interpolation formula for differential forms passing the test.
Denominator `r` and numerators `g` are regular functions on Y.
Sample points `z` are j-étale with chosen tangent vectors `t` normalized to dj=1.
Cleared identity holds at *all* points, with denominator nonvanishing at c. -/
structure Stencil (v : k →+* ℂ) (j : Y ⟶ QP.ga k) (c : Y.space.pt (.id k)) where
  r : Y ⟶ QP.ga k
  ne : val r c ≠ 0
  I : Type
  [finite : Fintype I]
  g : I → (Y ⟶ QP.ga k)
  z : I → Y.space.pt (.id k)
  good (i) : Function.Bijective (j.hom.tangent (z i))
  t : ∀ i, Y.space.Tangent (z i)
  unit (i) : dval j (z i) (t i) = 1
  interpolate {V : Type} [AddCommGroup V] [Module k V]
    {H : ∀ x : Y.space.pt (.id k), Y.space.Tangent x → V} (test : FlatTest v H)
    (x u) :
    val r x • H x u = dval j x u • ∑ i, val (g i) x • H (z i) (t i)

attribute [instance] Stencil.finite

end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
