module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge

/-!
# Classical initiation

Contract for the physical incoming action history of a reversal experiment.
Compare ADS `xlocal.4` (strip), `ydegree.1`. The gauge equations are imposed
through the entire prehistory. The history is off-shell only before a
specified point in the short launch strip; already solves the actual gravity
equations on an interval there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years
open scoped FastInstances FastInstances.Normed
open Set RM
open scoped ContDiff

variable [Request] [Design] [Dial] [Fleet] [Seed]

section
variable [Voyage] [UIdx] [Moment] [StagePt]

/-- Properties at one parameter value. -/
structure Initial [Primitive] (w : Control) : Prop where
  book : Book (time (-1)) (time 6) (seed w)
  gauged : Gauged (time 6) (seed w)
  old : EqOn (seed w) pump (iSlab (Iic (time (-9))))
  smooth : Cm ESU ∞ (calm w)
  prior : EqOn (calm w) pump (iSlab (Iic (time (-9))))
  quiet : w.1 ≤ 1 / 2 → seed w = calm w

/-- Classical bounds through arbitrary fixed orders. On `w.1 ≤ 1/2` the
two coincide, and thus the `m` bounds hold on both. -/
structure Cost (w : Control) (v : List (Fin 4)) (c : ℝ) (p : ESU) : Prop where
  smooth :
    ‖Ederivs v (paper (calm w)) p‖ ≤ m * M ^ c
  smooth_res :
    ‖Ederivs v (residual (calm w) - residual pump) p‖ ≤ m * M ^ c
  actual :
    ‖Ederivs v (paper (seed w)) p‖ ≤ m⁻¹ ^ v.length * M ^ c
  actual_res :
    ‖Ederivs v (residual (seed w) - residual pump) p‖ ≤ m⁻¹ ^ v.length * M ^ c
  conn :
    ‖(paper (seed w) p).vals.a‖ ≤ m * M ^ c

/-- Continuous family in the spatial and temporal variables, with all derivatives. -/
def Join {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Control → ESU → F) : Prop :=
  ∀ v : List (Fin 4), ContinuousOn
    (fun q : Control × ESU => Ederivs v (f q.1) q.2)
    (controlSet ×ˢ iSlab (Iic (time 6)))

structure Family (f : Control → ESU → Phase) : Prop where
  phase : Join f
  paper : Join (paper ∘ f)
  residual : Join (residual ∘ f)

end

class Basic [Scene] [Stage] [Primitive] : Prop where
  valid [Voyage] : Ev (∀ w ∈ controlSet, Initial w)
  cont [Voyage] : Ev (Family seed ∧ Family calm)
  cost [Voyage] (j : ℕ) : ∃ c : ℝ, Ev (∀ v : List (Fin 4), v.length ≤ j →
    ∀ w ∈ controlSet, ∀ p ∈ iSlab (Iic (time 6)), Cost w v c p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip
