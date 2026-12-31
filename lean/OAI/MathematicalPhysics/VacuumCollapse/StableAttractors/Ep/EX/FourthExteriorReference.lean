module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemote
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Station geometry bundle for the exterior and Course

Small package of the shared epoch hypotheses and comparison tools.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Tactic.Generic
open Cyl Set

/-- Geometry hypotheses at a good epoch: station, fixed reference,
convergence, horizon certificates. -/
structure Reference [Epoch] : Prop where
  ready : cfg.Ready
  flat : flatStation.Good
  moving : Ev station.Good
  cv : Station.Cvg station flatStation
  period : flatStation.L = Δ
  spec (s : Side) : ∃ c > 0, Ev (
    Cert (preM-10:ℕ) s (station.G s) univ (station.H s) (cert s) c ∧ Periodic (cert s) Δ)
  ref_spec (s : Side) : ∃ c,
    Cert (preM-10:ℕ) s (flatStation.G s) univ (flatStation.H s) (refCert s) c ∧
    Periodic (refCert s) Δ
  cmp (s : Side) : CertCmp (preM-10:ℕ) (cert s) 0 (refCert s)

theorem reference : Usually Reference := /-impl-/ by
  generic e =>
    exact ⟨demand% ready, demand% flatStation_good, demand% station_good,
      demand% station_cvg, demand% flatStation_period,
      demand% cert_spec, demand% refCert_spec, demand% certCv⟩

namespace Reference

variable [Epoch] (r : Reference)
include r

theorem level : 100 ≤ preM := /-impl-/ by
  have := r.ready
  exact le_trans (by norm_num) (Source.Config.Ready.large (c := cfg))

theorem cert_order : 2 ≤ ((preM-10:ℕ):ℕ∞) := /-impl-/ by
  have := r.level
  norm_cast
  omega

theorem fixed : StationGeo preM α Δ flatStation.G flatStation.H flatStation.mark := /-impl-/
  r.period ▸ r.flat.bg.geometry.geo

theorem pos : 0 < Δ := /-impl-/ r.fixed.pos

theorem moving_period : Ev (station.L = Δ) := /-impl-/ by
  evt [r.cv.period] with h
  exact h.trans r.period

theorem mobile : Ev (StationGeo preM α Δ station.G station.H station.mark) := /-impl-/ by
  evt [r.moving, r.moving_period] with h e
  rw [← e]
  exact h.bg.geometry.geo

/-! Recenter geometry comparisons on arbitrary time tiles.
Keep enough derivatives also for Course. -/

theorem met11 (s : Side) :
    MetCmp 11 (station.G s) 0 (flatStation.G s) := /-impl-/ by
  have := r.ready
  apply MetCmp.of_le (r.cv.met s)
  have h := Source.Config.EReady.M_lt (c := cfg)
  have hm : 100 ≤ cfg.M := r.level
  have : cfg.M ≤ cfg.M ^ 2 := Nat.le_self_pow (by decide) _
  unfold Station.farLevel; norm_cast; omega

theorem met_tile (s : Side) (n : ℋ ℤ) :
    MetCmp 11 (station.G s) (n*Δ) (flatStation.G s) := /-impl-/ by
  apply MetCmp.shift (r.met11 s)
  evt [r.mobile] with st
  rw [sub_zero]
  exact (st.periodic s).int_mul n

theorem hor_tile (s : Side) (n : ℋ ℤ) :
    HorCmp 1 (station.H s) (n*Δ) (flatStation.H s) := /-impl-/ by
  have := r.ready
  apply HorCmp.recenter (HorCmp.of_le (r.cv.hor r.flat r.moving s)
    (le_trans (by decide) r.cert_order))
  evt [r.mobile] with st
  rw [sub_zero]
  exact (st.horPeriodic s).int_mul n

theorem cert_tile (s : Side) (n : ℋ ℤ) :
    CertCmp 2 (cert s) (n*Δ) (refCert s) := /-impl-/ by
  apply CertCmp.recenter (CertCmp.lower (r.cmp s) r.cert_order)
  obtain ⟨_, _, h⟩ := r.spec s
  evt [h]
  rw [sub_zero]
  exact h.2.int_mul n

/-- The certificate positioning hypotheses (`Cyl.post_speed` and
`Cyl.position_estimate`): data on station; frozen limit on any window. -/
theorem position (s : Side) :
    Ev ((∀ x ∈ tube 1, GoodAt 1 (station.G s) x) ∧
      IsHorizon 1 s (station.G s) univ (station.H s) ∧
      ∃ c, Cert 2 s (station.G s) univ (station.H s) (cert s) c) ∧
    ∀ A : ℋ ℝ, ∃ (B : ℋ ℝ) (g₀ : GField) (h₀ : Horizon) (f₀ : X 4 → ℝ) (c₀ : ℝ),
      (∃ a : ℝ, Cv (A-B) a) ∧ (∀ x ∈ tube 1, GoodAt 1 g₀ x) ∧
      IsHorizon 1 s g₀ univ h₀ ∧ Cert 2 s g₀ univ h₀ f₀ c₀ ∧
      MetCmp 1 (station.G s) B g₀ ∧ HorCmp 1 (station.H s) B h₀ ∧
      CertCmp 2 (cert s) B f₀ := /-impl-/ by
  have := r.level
  have hm : 1 ≤ (preM:ℕ∞) := by norm_cast; omega
  have hg : 1 ≤ 4*(preM:ℕ∞) := by norm_cast; omega
  constructor
  · obtain ⟨_, _, hc⟩ := r.spec s
    evt [r.mobile, hc] with st hc
    exact ⟨(st.good.of_le hg).good s, (st.horizon s).of_le hm, _, hc.1.mono r.cert_order subset_rfl⟩
  · intro A
    obtain ⟨n, a, ha⟩ := cv_echo A r.pos
    obtain ⟨_, h, _⟩ := r.ref_spec s
    exact ⟨_, _, _, _, _, ⟨a, ha⟩, (r.fixed.good.of_le hg).good s, (r.fixed.horizon s).of_le hm,
      h.mono r.cert_order subset_rfl, MetCmp.of_le (r.met_tile s n) (by decide),
      r.hor_tile s n, r.cert_tile s n⟩

end Reference

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
