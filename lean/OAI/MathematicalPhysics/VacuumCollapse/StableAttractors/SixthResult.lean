module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochExtract -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.StowSeed -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Course -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryDischarge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondStocked

-- internal

/-!
# Local attraction: extraction

This is the final gathering point: here we put together

* the station-level result at a selectable rate, and
* the Epoch-usual result of the high-frequency construction
  (`stowed`, in Sixth.Stowed), at that rate.

We extract with the free rate challenge strictly after
both regularities and the choice of interval.

`P` is the model and orbit specification. This is a parameter so
the extraction can be reused for any stronger result for which
the hypothesis of `stowed` is verified.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

section
namespace Ep.Course
open scoped Tactic.Generic
open Filter Set Cyl Cyl.Stow

variable (P : ℕ → ℕ → ℝ → ℝ → Model → Orbit → Prop)

def Target (m j : ℕ) (z : ℝ × ℝ) (k δ : ℝ) : Prop :=
  z.1 < z.2 ∧ (k ∈ Ioo z.1 z.2 → Size m j k ∧ ∃ p q, P m j k δ p q)

theorem valid (finish : Usually (Finishes P)) :
    BySchedule (Target P preM J (lo, hi) challenge tol) := by
  generic e =>
    obtain ⟨-, lt, on⟩ := demand% selectable
    refine ⟨lt, fun mem => ?_⟩
    rw [← on mem]
    exact demand% (stowed P finish).bySchedule

theorem attraction (finish : Usually (Finishes P)) :
    ∀ᶠ M in atTop, ∀ᶠ J : ℕ in atTop,
      ∃ a b : ℝ, a < b ∧ ∀ κ ∈ Ioo a b,
        κ ∈ Ioo (0 : ℝ) 0.001 ∧ |1/2 + 1/κ - 0.8 * J| < 2 ∧
        ∀ δ > 0, ∃ m q, P M J κ δ m q := by
  obtain ⟨m, first⟩ := extractM (Target P) (lo, hi)
    ((early_lo.map Prod.mk).ap early_hi) (valid P finish)
  filter_upwards [eventually_ge_atTop m] with M hM
  obtain ⟨j, second⟩ := first M hM
  filter_upwards [eventually_ge_atTop j] with J hJ
  obtain ⟨z, h⟩ := second J hJ
  refine ⟨z.1, z.2, (h 0 1 zero_lt_one).1, fun k mem => ?_⟩
  have size := ((h k 1 zero_lt_one).2 mem).1
  exact ⟨size.kappa, size.rate, fun δ pos => ((h k δ pos).2 mem).2⟩

end Ep.Course
end

-- end internal

namespace Cyl
open Filter

/-- Local attraction. We state the local result used by Global;
see `Sixth.Local` for details of what it asserts. -/
public theorem local_attraction :
    ∀ᶠ M in atTop, ∀ᶠ J in atTop, LocalResult M J := /-impl-/
  Ep.Course.attraction (fun M J κ δ m q => LocalModel m q M J κ δ ∧ Stable m M J)
    (Usually.all fun _ _ _ => Ev.all (fun _ lm st _ => ⟨lm, st⟩))

end Cyl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
