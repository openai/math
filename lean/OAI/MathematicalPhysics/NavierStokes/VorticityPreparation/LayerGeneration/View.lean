module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Premiere
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Warm

/-!
# Through the preparation layer: label placement

* `Ticket.Seat`: how the hatted disk fits in the flat labels
  (including buffered A and B room positions).
* `Ticket.Align`: also, when working with the cabinet geometry, exact
  identification of directions for any longitude (not just registered
  lanes).
* `View`: placement at intermediate replay times. The stove.
  - `Booked`: matched across scales with the actual prepared program.
  - `Scene`: placement (when entering with this ticket) is none other
    than pure positioning in the second winding. Also: exact trajectory
    law, velocity and depth clock, volume and periodic injectivity, and
    the anisotropic margin from this ticket's labels to the stove boundary.

Results together via `attend` in Step.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration
open Analysis.AsymptoticField
open LaunchLabels WindingPlacement Cadence BufferedCylinder LaunchDepth
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Ticket
variable [Premiere] [Ticket]
open Address Premiere

def Same (x y : AsymptoticVector3) : Prop :=
  hor x = hor y ∧ ∃ k ∈ cInt, y 2 = x 2 + k * per

variable [p : Params] [Address] [Day] [Act]

class Seat : Prop where
  w_pos : 0 < w
  per_pos : 0 < per
  w_norm : ‖w‖ = Real.exp (p.B 800 / 2)
  per_norm : ‖per‖ = Real.exp (-p.B 800)
  off_mem : off ∈ Set.Icc 0 per
  w_represents : Represents raw w
  per_represents : Represents (fun i => (program i).T.per) per
  A : Ev i, (program i).A =
    {x | |x 0| ≤ raw i ∧ |x 1| ≤ raw i}
  B : Ev i, (program i).B =
    {x | |x 0 - 4 * raw i| ≤ raw i ∧ |x 1| ≤ raw i}

  ortho (z) : (L z)ᵀ * (L z) = 1
  det (z) : (L z).det = 1
  dir {z j} : phase z ∈ halo j → ∀ x, L z *ᵥ x = O2.rotate2 (fixed (beta j)) x
  L_regular : Regular L
  c_reg : RegularOn c Address.axial
  L_jet (z) : JetBound {v | ‖v‖ ≤ ‖per‖} L z 1
  c_jet {z} : z ∈ Address.axial → JetBound {v | ‖v‖ ≤ ‖per‖} c z ‖w‖
  reg : RegularOn hat disk
  jac {x} : x ∈ disk → (jacobianWithin Set.univ hat x).det = 1
  inj {x y} : x ∈ disk → y ∈ disk → Same (hat x) (hat y) → x = y

  A_pos {x} : x ∈ disk → x ∈ lanes false →
    |hat x 0| ≤ 0.41 * w ∧ |hat x 1| ≤ 0.41 * w
  B_pos {x} : x ∈ disk → x ∈ lanes true →
    |hat x 0 - 4 * w| ≤ 0.41 * w ∧ |hat x 1| ≤ 0.41 * w
  quiet {x} : x ∈ disk → (∀ j, phase (x 2) ∉ halo j) →
    |hat x 0 - 4 * w| ≤ 0.41 * w ∧ |hat x 1| ≤ 0.41 * w

class Align [Cabinet] : Prop where
  theta (z x) : L z *ᵥ x = O2.rotate2 (WindingPlacement.theta z) x

end Ticket

open ChamberPackets.Entry

class View where
  S : Stove

namespace View
open Address Ticket

variable [View]

class Booked [Cache] [Premiere] : Prop where
  seats : Seats Cache.p Premiere.program S

variable [p : Params] [Address] [Day] [Hall] [Act] [Encore] [Cabinet] [Ticket]

class Scene : Prop where
  stove : S.OK
  s : S.s = t2.launch
  f : S.f = t2.gate nodeF
  H (t) : S.H t = VJet.ceval (t2.whole.cmd t)
  zone (t) : S.zone t = {x | ‖x‖ ≤ 1}
  clock {t} : t ∈ S.I →
    ‖S.R t‖ ≤ R₂ (Track.site t2 0 t) * Act.loom.turns ∧
    R₂ (Track.site t2 0 t) ≤ ‖S.R t‖ * Act.loom.turns

  warm {x v : AsymptoticVector3} : x ∈ disk → ‖hor v‖ < ‖Ticket.w‖ → ‖v 2‖ < ‖per‖ →
    hat x + v ∈ S.A

  periodic {x y} : x ∈ S.D → Same x y → y ∈ S.D
  eq_iff {x y} : x ∈ S.D → y ∈ S.D → ∀ t, S.T t x = S.T t y ↔ Same x y
  reg : RegularOn (Function.uncurry S.T) (Set.univ ×ˢ S.D)
  size (t) {x} : x ∈ S.D → ‖S.T t x‖ ≤ 1
  det (t) {x} : x ∈ S.D → (jacobianWithin Set.univ (S.T t) x).det = 1
  ode (t) {x} : x ∈ S.D → HasDerivAt (fun s => S.T s x) (S.H t (S.T t x)) t

  pose (t) {x} : x ∈ disk → S.T t (hat x) = S₂ 0 t x

/-- In particular, every hatted disk label is in the stove. -/
lemma Scene.hat_mem [Premiere] [Seat] [Scene] {x} (hx : x ∈ disk) : hat x ∈ S.A := by
  rw [← add_zero (hat x)]
  exact Scene.warm hx (by rw [map_zero, norm_zero, Seat.w_norm]; positivity)
    (by rw [Pi.zero_apply, norm_zero, Seat.per_norm]; positivity)

end View
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
