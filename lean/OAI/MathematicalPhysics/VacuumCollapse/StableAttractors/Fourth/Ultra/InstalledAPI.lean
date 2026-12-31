module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Work
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Twin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Install.Pulse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

-- internal

/-!
# Very high frequency conclusions in the propagation regions

Used for EUltra in the interior inversion, EXUltra in the exterior
continuation, and Outer (with principal perturbations).
See `Installation`, `Pulse`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Slab Cyl Region
open scoped Real

/-- Identification (including smooth periodic representability). -/
theorem std_eq : Usually (Ev (∀ R k, (std R k).val = k.wave R.frozen R.actual)) := /-impl-/
  Install.env_exists.mono fun _ => by
    let : Fintype Region := ⟨{.interior, .annulus, .exterior}, by rintro (_ | _ | _) <;> simp⟩
    exact Ev.forall_finite.mpr fun R => Ev.forall_finite.mpr (Install.rep R)

/-! ## Interior -/

/-- Cap preservation on work 20 prefixes for the canonical interior equation. -/
theorem preserves : Usually (∀ k : Shape, Preserves Ep.eps0
    (Twin.single (E := ℝ) (k.wave interior.frozen interior.actual))) := /-impl-/
  Install.env_exists.mono fun _ => Install.preserves Install.beats

/-- Outer use with cap `x` sufficiently large and `n` sufficiently high. -/
theorem reconstructs : Usually
    (∃ n₀, ∀ n ≥ n₀, ∀ k (G : ℋ _), Close k G →
      ∀ x ≥ cap, Reconstructs G n threshold x) := /-impl-/
  Install.env_exists.mono fun _ => by
    obtain ⟨n₀, high⟩ := Install.exists_high
    exact ⟨n₀, fun n hn _ _ h _ hx =>
      Install.reconstructs Install.beats h (high n hn) hx⟩

/-! ## Exterior -/

theorem hyper_X : Usually (∀ (r : Side) k, Bounds xScale slope (std r.region k)) := /-impl-/
  Install.env_exists.mono fun _ _ _ =>
    (Install.canonical _ _ _).mono slope_pos.le

theorem quiet_X : Usually (∀ (r : Side) k, Quiet xScale slope (std r.region k)) := /-impl-/
  Install.env_exists.mono fun _ => Install.quiet_X

theorem xLane_rate : Usually (∀ r, xLane.rate (Ep.nX r) < 0) := /-impl-/
  Install.env_exists.mono fun _ => Install.rate_X

/-- Very high frequency hypotheses for any mild setup whose zone fits
in `vacZoneX` in the central cell. -/
theorem rays_X : Usually
    (∀ (r : Side) (k : Shape) (s : ℋ (Setup k.Idx)),
      Ev (s.base = std r.region k) →
      Ev (∀ t x, ‖x‖ ≤ π → X.cons t x ∈ Zone xScale.val s →
        X.cons t x ∈ Ep.vacZoneX r) →
      Mild xScale slope s → Rays xScale s xLane false) := /-impl-/
  Install.env_exists.mono fun _ _ _ _ => Install.rays_X Install.beats

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra
