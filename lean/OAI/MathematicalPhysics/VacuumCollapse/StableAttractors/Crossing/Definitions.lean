module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportDualDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderSign
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOptic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Radial crossing API (V G2.1–4)

Given seam adjoint data on an echo, a sign decomposition, and vanishing
flux against all pulses, obtain the one-order improvement crossing
the critical value.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wave Wave.HF Torus Render Filter ER
open scoped Topology

variable {c : Source.Config} (T : Trial c)

abbrev adjFlow (e : Bool) : Flow 3 IdS :=
  ((HF.flow T.wave e).shift c.r).dual

/-- Shifted sign equation through one period. -/
def Sol (e : Bool) (y : ℝ → V 3 IdS) : Prop :=
  let I := Set.Icc 0 T.L
  (H 3 IdS).ContOn (-1) y I ∧
  (H 3 IdS).Has 1 (y T.L - y 0) ∧
  Exterior (Cyl.ball 1) 1 y I ∧
  ∃ Q g, Generator (adjFlow T e) Q ∧ (H 3 IdS).ContOn 1 g I ∧ Eqn I Q y g

/-- Pairing of shifted displacement and velocity covectors with
pulses after the opposite shift tends to zero. -/
def Flux (f h : V 3 IdS) : Prop :=
  ∀ φ, Source.Valid φ →
    Tendsto (fun n => (H 3 IdS).pair f (up ((c.r:ℝ)-1) (T.test φ n).1) +
      (H 3 IdS).pair h (up ((c.r:ℝ)-1) (T.test φ n).2)) atTop (𝓝 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
