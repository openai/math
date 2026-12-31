module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJInput
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationPortrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerAccuracy

/-!
# Calibrated station in the contracting chamber: tests at the launch seam

Here we treat the tests for the
emitter, Jacobi maximum and tide arguments that can be prepared *at
calibration*. They involve no launched solution. See Ih and observables.

* Stationary scaled-window tests, including the DAG and growth tests
  (in particular tests at the **non**-red fixed points).
* More focused portraits on all tickets: we keep track of the exact
  source rates, for the refined Jacobi exponent measurement.

All tests work after sufficiently many repetitions (no further parity
choice, for instance).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Slope EngineConfig Facet

/-- AJ theorem input on launches. A post-launch class. -/
class AJGO [EngineConfig] [EmitterStart] [Chambers] [BaseStation] : Prop where
  success : ∀ᶠ n in atTop,
    Obs.AJInputs fw script EmitterStart.profile BaseStation.gi (Chambers.gi n)

namespace Facet

/-- Calibration tests involving the stationary metric. -/
structure Bench {p : Profile} (s : Station p) (κ a b : ℝ) : Prop where
  good : Good p s s.g
  slices : Slices s.g p.D
  curvature : s.Curvature true
  test : JTest s
  portrait : Portrait p.D p.P s.g s.z κ a b
  /-- Distinguish the source by its affine speed ratio. -/
  unique : s.MarksRed

/-- Tests involving ticket metrics. -/
structure Prints (T : ℝ) (G : ℕ → MatField) (κ : ℝ) (a : ℕ → ℝ) (b : ℝ) : Prop where
  sliced : ∀ᶠ n in atTop, ∀ y : V 4, rad (sp y) < 0.13 → Sliced (G n y)
  fire : ∀ᶠ n in atTop, ∃ z, Portrait World.disk T (G n) z κ (a n) b

end Facet

/-- Stride requirements. -/
class Staged [EmitterStart] [BaseStation] [EngineConfig] [Era] [Issue] [Stride] : Prop where
  bench : ∃ (b : ℝ) (s : Station (EmitterStart.onPeriod Stride.T)),
    s.g = BaseStation.gi ∧ Bench s fw.κ script.lim b ∧
    Tangential s.g s.z BaseStation.P fw.κ script.lim ∧
    Prints Stride.T Issue.gi fw.κ (fun n : ℕ => Era.cal.alpha script (n : ℤ)) b

/-- Calibration requirements. -/
class Ready [EmitterStart] [BaseStation] [EngineConfig] [Era] [Issue] : Prop where
  d_eq : EmitterStart.d = 2 - (fw.κ : ℝ)
  κ_lt : (fw.κ : ℝ) < 0.01
  lo_pos : 0 < fw.lo
  stride : ∀ᶠ n : ℕ in atTop, ∀ [Stride], Stride.reps = n → Staged

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter
