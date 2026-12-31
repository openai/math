module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrand

/-!
# Matching widths to the capsule

Reflecting proof (ADS G-end). Transitions between leg localization
and badge widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

open AxK
variable [Capsule]

class Pin : Prop where
  /-- Leg to badge. In these coordinates the leg field preserves
  the wider angular holomorphic widths. -/
  hoops
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {σ : Bool} {f : Cell A} (hf : Strung σ true f)
    {ξ} (hξ : Vol ξ) {p} (hp : DialTier p ξ)
    (θ) {x} (hx : x ∈ badge) :
    Hol (fun y => f ξ θ (disk σ y)) (hoops p x)
  /-- Rim neutrality through the yard. -/
  neutral
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {σ : Bool} {f : Cell A} (hf : Strung σ true f)
    {ξ} (hξ : Vol ξ) {θ x} (hx : (θ,x) ∈ rect σ true ξ)
    (hr : High (c 174) (chi x - K.pi / 2))
    (φ) : (φ,x) ∈ rect σ true ξ ∧ f ξ φ x = f ξ θ x
  /-- Wide capsule to leg. A coefficient can be extended,
  preserving the widths and value near the wall. -/
  match_rim
    {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module ℝ B] [Reps A B] [RepsCart A B]
    {f : Dial → KV 4 → A} (hf : Satin f)
    (σ) :
    ∃ g : Cell A, Strung σ true g ∧
      ∀ ξ, Vol ξ → ∀ θ x, (θ,x) ∈ rect σ true ξ →
        Price 0 (g ξ θ x) ∧
        (High (c 175) (chi x - K.pi / 2) → g ξ θ x = f ξ (enter σ x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule
