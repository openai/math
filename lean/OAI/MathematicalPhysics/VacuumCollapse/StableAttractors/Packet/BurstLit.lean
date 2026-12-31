module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSpark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutRates
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell

/-!
# Stage illumination

Criterion on a pulse's (possibly virtual) regular background at one
time. Through the plot we have smooth regular data and the exact ODE
germ for aligned subtraction. An anchor at the tuned solution lets
us separate high-estimate and compactness questions.

Difference profiles of the regular data are given a budget `faint`
as symbols with plot and spacetime derivative costs. This small
power of H allows low jets too to have size-1 symbol estimates
(and ordinary bounds). For the hearth itself one uses separately
proven control.

See `Heat` and `Blaze` for
verification and use for the beam.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H hearth chart rates cfg)
open Wedge Cyl ER Filter Topology Function

variable [Epoch]

/-- Scale law condition used here. -/
def Stage.Glow (s : Stage) (t : ℝ) : Prop :=
  let z := Raw.z (s.fr.a (s.chart (X.cons t focus)))
  X.tail z = 0 ∧ HasDerivAt s.amp ((-1 - z 0) * s.amp t) t

/-- Axis and transport equations at a time (to be required on germs). -/
def Stage.Aligned (s : Stage) (t : ℝ) : Prop :=
  (s.slots t).Valid ∧ s.Glow t ∧
    HasDerivAt s.slots (Source.velocity s.fr s.g rates t (s.slots t)) t ∧
    skew cfg rates (fun y => pullMetric s.chart (tensor s.g) (X.cons t y)) = 0

/-- Near-axis condition: aligned spatial position power-close to focus. -/
def Wick (x : ℋ (X 3)) : Prop :=
  ¬ K.Lo 0 (x - focus)

/-- Small amplitude after paying plot motion prices. -/
def faint : ℋ ℝ := H.val ^ (-1e-8 : ℝ)

/-- Stage input at t, at plot point p, rate R and plot derivative cost pc. -/
structure Lit {n : ℕ} (s : ℋ (X n → Stage)) (p : ℋ (X n))
    (t R : ℋ ℝ) (pc : ℋ (X n)) : Prop where
  rate : Ev (R ∈ Set.Icc Ep.RI Ep.RSolver)
  anchor : Ev (s p = hearth)
  aligned : Ev (∀ᶠ z in 𝓝 (p, t), (s z.1).Aligned z.2)
  slots : K.g.Sym ⊤ (uncurry fun q => (s q).slots - hearth.slots)
    (p, t) (Sum.elim pc (fun _ => R)) faint
  amp : K.g.Sym ⊤ (uncurry fun q => (s q).amp - 1)
    (p, t) (Sum.elim pc (fun _ => R)) faint
  g {x : ℋ (X 3)} : Wick x →
    K.g.Sym ⊤ (uncurry fun q => (s q).g - hearth.g)
      (p, chart (X.cons t x)) (Sum.elim pc (fun _ => R)) faint
  fr {x : ℋ (X 3)} : Wick x →
    K.g.Sym ⊤ (uncurry fun q => (s q).fr.data - hearth.fr.data)
      (p, chart (X.cons t x)) (Sum.elim pc (fun _ => R)) faint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
