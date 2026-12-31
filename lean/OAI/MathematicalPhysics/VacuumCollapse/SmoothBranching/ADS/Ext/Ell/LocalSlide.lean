module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Slide

/-!
# The local sliding principle

A deformation local to a disc need not preserve symmetries. We only need
that it be analytic on the disc. This also works for a varying gauge reference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK EE.Spot Cal

section
variable [Zoom]

structure SlideMetric (p w : ℝ) (x : KV 4) (g : KFieldM) : Prop where
  lift : LiftsOn g (disc p x)
  hol : ∀ y ∈ disc p x, Hol g (disc w y)
  metric : ∀ y ∈ disc p x, IsMetricAt g y
  close : ∀ y ∈ disc p x, High 0 (g y - KerrK.bl 0 y)
  first : ∀ y ∈ disc p x, ∀ i, Price (-p) (D i g y)
  second : ∀ y ∈ disc p x, ∀ i j, Price (-2*p) (D i (D j g) y)

structure SlideEq (p w : ℝ) (x : KV 4) (g bg : KFieldM) (Λ : K)
    (S : KFieldM) (H : KFieldV) : Prop where
  pos : 0 ≤ p
  belt : x ∈ kBelt
  width : p ≤ w
  stationary : ∀ y ∈ disc p x, D 0 g y = 0
  metric : SlideMetric p w x g
  refMetric : SlideMetric p w x bg
  holS : ∀ y ∈ disc p x, Hol S (disc w y)
  holH : ∀ y ∈ disc p x, Hol H (disc w y)
  cosmo : Price 0 Λ
  priceS : ∀ y ∈ disc p x, Price (-2*p) (S y)
  priceH : ∀ y ∈ disc p x, Price (-p) (H y)
  firstH : ∀ y ∈ disc p x, ∀ i, Price (-2*p) (D i H y)
  solved : Set.EqOn (DeT.redDen Λ (vol g) g bg H) S (disc p x)

end

class MoveTheory : Prop where
  deriv [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
      {p w : ℝ} {x : KV 4} {V} {f : KV 4 → E} :
    p ≤ w →
    (∀ y ∈ disc p x, Hol f (disc w y)) →
    Slide p x V → Moves p x V f → ∀ i, Moves p x V (D i f)
  iter [Zoom] {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
      {p w : ℝ} {x : KV 4} {V} {f : KV 4 → E} :
    p ≤ w →
    (∀ y ∈ disc p x, Hol f (disc w y)) →
    Slide p x V → Moves p x V f →
    ∀ n v, Moves p x V (fun y => iterZ n f y v)

class LocalSlideTheory : Prop where
  glides [Zoom] {p w : ℝ} {x : KV 4} {g bg : KFieldM} {Λ : K}
      {S : KFieldM} {H : KFieldV} {V} :
    SlideEq p w x g bg Λ S H → Slide p x V →
    Moves p x V bg → Moves p x V S → Moves p x V H →
    Glides p x V g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
