module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Input
public import OAI.Analysis.AsymptoticField.Flow.Definition


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TwoRegionControl.Align

open Set Metric Analysis.AsymptoticField
open scoped FastCol

section
variable [Scale] [p : Params]

abbrev I : Set 𝓡 := Icc 0 1

/-- Chart during the maneuver: label in `U`, position `F t x`. -/
structure Roads (v : Wind) (U : Set AsymptoticVector3) (A : ℝ) (F : Wind) : Prop where
  ni : NearlyInternalOn (Function.uncurry F) (I ×ˢ U)
  reg (t) (ht : t ∈ I) : RegularOn (F t) U
  traj (x) (hx : x ∈ U) : CTraj v (fun t => F t x) I
  jet (t) (ht : t ∈ I) (x) (hx : x ∈ U) : JetBound (closedBall 0 A⁻¹) (F t) x A
  norm_le (t) (ht : t ∈ I) (x) (hx : x ∈ U) : ‖F t x‖ ≤ wi 0.5

/-- Test for restraint on the placement velocity, with a clock
for the graph maneuver. On a broad core in the workspace:
either we just do the graph, or we're in thin strip and
the graph clock reads zero. -/
structure Restrained (l : Shore) (v : Wind) (c : 𝓡 → 𝓡) : Prop where
  reg : Regular c
  start : c 0 = 0
  finish : c 1 = 1
  bound (t) (ht : t ∈ I) : ‖c t‖ ≤ 1
  supp (t) (ht : t ∈ I) (x) (hx : ‖x‖ ≤ wi 0.76) :
    v t x = Pi.single 2 (deriv c t * l.g x) ∨
      c t = 0 ∧ thin x

/-- Maneuver guarantees, given the return data. -/
structure Success (l : Shore) (B : ReturnData) (place enter : Wind)
    (dest : ReturnData := fun x => Nscl • x) : Prop where
  restrains : ∃ c, Restrained l place c
  target : ∃ F, Roads place l.target (Real.exp (p.B 274)) F ∧
    EqOn (F 0) l.fromSub l.target ∧ EqOn (F 1) id l.target
  clears (t) (ht : t ∈ I) (x) (hx : x ∈ reserve) : enter t x = 0
  travel : ∃ F G, Roads place packed (Real.exp (p.B 304)) F ∧
    Roads enter packed (Real.exp (p.B 304)) G ∧
    ∀ x ∈ packed, F 0 x = x ∧ G 0 x ∈ coveBall ∧ B (G 0 x) = F 1 x ∧ G 1 x = dest x

/-- Fixed parts of the motors; recoding. -/
structure Machine where
  place : Wind
  enter : Wind
  recode : ReturnData → Anchor

structure Ready (l : Shore) (m : Machine)
    (dest : ReturnData := fun x => Nscl • x) : Prop where
  place : Motor m.place (e 183) (e 183)
  enter : Motor m.enter (e 183) (e 183)
  recodes : Recodes m.recode l
  success {B} : Cove l B →
    Success l B (m.place + Handle.wind (m.recode B).2) (m.enter + Handle.wind (m.recode B).1) dest

end

end HarmonicTransfer.TwoRegionControl.Align

end

end OAI.MathematicalPhysics.NavierStokes
