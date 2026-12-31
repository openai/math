module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.LayerChargingDial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale] [Params] [FarApart]

/-- Inner offset and width; potential difference and flux difference. -/
abbrev Offer := (Skin × Skin) × (Skin × Skin)

/-- Vacuum operator. Flux is always per unit reference arclength (and angle). -/
class BankJump where
  /-- Traces: covariant tangential velocity and normal flux. -/
  respond : Offer → Skin × Skin
  /-- Inner potential on the bank, in a consistent gauge. -/
  potential : Offer → Skin

namespace BankJump

open MovingLoop

variable [MovingLoop]

/-- Size convention for differences / jumps. Potential jump has
the disk decay weight **after** arclength differentiation. -/
structure JumpSmall (u : Skin × Skin) (M : ℝ) : Prop where
  psi : ‖u.1‖ ≤ M
  tan : ∀ p ∈ skin.dom, ‖stride u.1 p‖ ≤ weight p * M
  flux : ∀ p ∈ skin.dom, ‖u.2 p‖ ≤ weight p * M

/-- Size convention for the inner traces, including the bore-side
gain on normal flux. -/
structure InnerSmall (u : Skin × Skin) (M : ℝ) : Prop where
  tan : ‖u.1‖ ≤ M
  flux : ∀ p ∈ skin.dom, ‖u.2 p‖ ≤ ‖r p‖ ^ 2 * M

/-- Admissible input sizes. Note:
* width has the extra weight; positivity not required;
* jump in flux has two bounds;
* `slow` specifies whether time rates stay slow (we need the solver
  on both regimes);
* skin fields are bundled, with `Clean` giving reality, periodicity
  and rate conditions. -/
structure Valid (slow : Bool) (a : Offer) : Prop where
  yi : Clean slow a.1.1
  width : Clean slow a.1.2
  psi : Clean slow a.2.1
  flux : Clean slow a.2.2
  yi_le : ∀ p ∈ skin.dom, ‖a.1.1 p‖ ≤ ‖r p‖ ^ 2 * scalePowerNorm (-0.84)
  width_le : ∀ p ∈ skin.dom, ‖a.1.2 p‖ ≤ weight p * ‖r p‖ ^ 2 * scalePowerNorm (-0.84)
  jump : JumpSmall a.2 (scalePowerNorm (-0.995))
  flux_le : ∀ p ∈ skin.dom, ‖a.2.2 p‖ ≤ weight p * ‖r p‖ * scalePowerNorm (-0.99)

variable [BankJump]

/-- Result sizes, rates, and tangential consistency
(covariant tangent trace equals arclength derivative of potential trace,
with arclength on the reference). -/
structure Reply (slow : Bool) (a : Offer) : Prop where
  psi : Clean slow (potential a)
  tan : Clean slow (respond a).1
  flux : Clean slow (respond a).2
  psi_le : ‖potential a‖ ≤ scalePowerNorm 1
  small : InnerSmall (respond a) (scalePowerNorm (-0.995))
  deriv : stride (potential a) = (respond a).1

end BankJump

open BankJump MovingLoop

variable [MovingLoop] [BankJump]

/-- Operator interface for use when solving the through equations.
Includes rigid dependence on the inputs and a comparison that even
allows changing the width (notice: with the weight gain, but without the
squared-radius gain in this compare). The extension to vacuum fields
and the conditions really identifying these quantities as traces are in
`Vacuum` (`Cavity.RefGood`). -/
class BankGood : Prop where
  reply {slow a} : Valid slow a → Reply slow a
  respond_rig (slow) : RigOn respond {a | Valid slow a}
  potential_rig (slow) : RigOn potential {a | Valid slow a}
  compare {slow a b} {M : ℝ} : Valid slow a → Valid slow b →
    a.1.1 = b.1.1 →
    (∀ p ∈ skin.dom, ‖a.1.2 p - b.1.2 p‖ ≤ weight p * M) →
    JumpSmall (a.2 - b.2) M →
    InnerSmall (respond a - respond b) (scalePowerNorm 0.01 * M)

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
