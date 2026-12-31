module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDefs
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

-- end internal

/-!
# Filling a fictitious cap (V E4; Stow)
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings

set_option autoImplicit false

open Set Filter Topology Cyl

/-- Exterior stress cutoff in an auxiliary region. Suppose the
channel-free reduced equation already holds before and through the
horizon (with room). Then put in a stress in the cap so the reduced
equation holds on the whole tube. -/
theorem insert_cap {k j : ℕ∞} {L : ℝ} {p : Settings} {g : TenF} {H : Horizon} {g₀ : GField}
    (a : ℝ) (hp : p.Periodic L) (hz : p.f = 0)
    (hr : p.RegBase (k+1) (tube 1))
    (hh : IsHorizon j .outer g₀ univ H)
    (hg : COn (k+2) g (tube 1)) (ht : ∀ x ∈ tube 1, Temporal (tensor g x))
    (per : Cyl.Periodic g L)
    (room : ∃ δ > 0, ∀ x ∈ tube 1, -δ < gap H x → p.base.F g x = 0) :
    ∃ f : TenF, let q := { p with gauge := [], scale := [], constraint := [], cap := [], f }
      q.Cap a L H ∧ q.RegBase k (tube 1) ∧ ∀ x ∈ tube 1, q.base.F g x = 0 := /-impl-/ by
  classical
  let f := (tube 1).indicator (p.base.stress g)

  -- Away from the cap.
  have off (x) (hx : 0 ≤ gap H x) : f =ᶠ[𝓝 x] 0 := by
    obtain ⟨δ, d, hh'⟩ := room
    have e : max (-δ) (-0.1) < max (-0.1) (gap H x) :=
      lt_of_lt_of_le (max_lt (neg_lt_zero.mpr d) (by norm_num)) (hx.trans (le_max_right ..))
    filter_upwards [hh.continuous_guard.continuousAt.eventually (lt_mem_nhds e)] with y hy
    by_cases hy' : y ∈ tube 1
    · have hy := lt_max_iff.mp hy |>.resolve_left (not_lt.mpr (le_max_right ..))
      have s := hh' y hy' ((le_max_left ..).trans_lt hy)
      exact (indicator_of_mem hy' _).trans ((Frozen.F_zero_iff _ (ht y hy')).mp s)
    · exact indicator_of_notMem hy' _

  have reg : COn k f (tube 1) := by
    intro x hx
    rcases le_total 0 (gap H x) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (off x h)
    refine (Frozen.stress_cAt (hg x hx) (ht x hx) (Ports.base_data hr hx)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_rad.continuousAt (ge_mem_nhds (hh.rad_lt_of_gap h))] with y hy
    exact indicator_of_mem (show y ∈ tube 1 from hy) _

  have pf : Cyl.Periodic f L := by
    have link : FrozenLink univ L p.base p.base := by
      simpa only [Int.cast_one, one_mul] using hp.base (D := univ) 1
    have ps := congrFun (link.stress (.of_eq (funext per))).shift_eq
    intro x
    have e : x + X.cons L 0 ∈ tube 1 ↔ x ∈ tube 1 := by
      rw [tube_mem, tube_mem, periodic_rad_add (L := L)]
    unfold f indicator
    exact if_ctx_congr e (fun _ => ps x) (fun _ => rfl)

  refine ⟨f, ⟨{ hp with f := funext pf }, rfl, rfl, rfl, ?_, 1, zero_lt_one, ?_⟩,
    { hr.lower le_self_add with f := reg }, ?_⟩
  · intro x hx
    exact lt_of_not_ge fun h => notMem_tsupport_iff_eventuallyEq.mpr (off x h) hx
  · constructor <;> simp
  · intro x hx
    rw [Frozen.F_zero_iff _ (ht x hx)]
    have h : p.base.f x = 0 := congrFun hz x
    unfold Frozen.stress Raw.stress
    change _ - f x = 0
    rw [show f x = _ from indicator_of_mem hx _, Frozen.stress, Raw.stress, h, sub_zero]
    exact sub_self _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings
