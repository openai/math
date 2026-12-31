module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemoteDefs
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthConeRemoteDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePeriods -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Converging certificates for the station geometries
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

open Set Cyl

lemma refCert_spec : Usually (∀ s, ∃ c,
    Cert (preM-10:ℕ) s (flatStation.G s) univ (flatStation.H s) (refCert s) c ∧
    Periodic (refCert s) Δ) := /-impl-/
  (flatStation_good.and flatStation_period).mono (by
    rintro _ ⟨hg, hL⟩ s
    rw [← hL]
    exact Classical.epsilon_spec (hg.bg.geometry.geo.cert s))

-- begin internal

private theorem both : Usually (∀ s,
    CertCmp (preM-10:ℕ) (cert s) 0 (refCert s) ∧
    ∃ c > 0, Ev (Cert (preM-10:ℕ) s (station.G s) univ (station.H s) (cert s) c ∧
      Periodic (cert s) Δ)) := by
  generic e =>
    have := demand% ready
    intro s
    obtain ⟨c₀, hc, hpc⟩ := (demand% refCert_spec) s
    have hg₀ := demand% flatStation_good
    have hg := demand% station_good
    have cv := demand% station_cvg
    have period := demand% station_period
    have period₀ := demand% flatStation_period
    let k := cfg.M-10
    have hgeo₀ := hg₀.bg.geometry.geo
    have hm := Source.Config.Ready.large (c := cfg)
    have hr := Source.Config.EReady.M_lt (c := cfg)
    have hk : 2 ≤ (k : ℕ∞) := by norm_cast; omega
    have hk' : (k : ℕ∞) ≤ (cfg.M : ℕ∞) := by norm_cast; omega
    have h1 : (1 : ℕ∞) ≤ 4 * (cfg.M : ℕ∞) := by norm_cast; omega
    have hfar : (1 : ℕ∞) ≤ Station.farLevel cfg := by
      have : cfg.M ≤ cfg.M ^ 2 := Nat.le_self_pow (by decide) _
      unfold Station.farLevel; norm_cast; omega

    have hh₀ := (hgeo₀.horizon s).of_le hk'
    have hh : Ev (IsHorizon k s (station.G s) univ (station.H s)) := by
      evt [hg]
      exact (hg.bg.geometry.geo.horizon s).of_le hk'
    have cvh : HorCmp k (station.H s) 0 (flatStation.H s) := cv.hor hg₀ hg s
    have cvg : MetCmp 1 (station.G s) 0 (flatStation.G s) := MetCmp.of_le (cv.met s) hfar
    have cvf : CertCmp k (refCert s) 0 (refCert s) := CertCmp.constant hc.trial.reg
    unfold cert
    refine ⟨cvf.adapt_cert cvh hh hh₀ hc, ?_⟩
    have ha : Ev ((∀ x ∈ tube 1, GoodAt 1 (station.G s) x) ∧
        IsHorizon k s (station.G s) univ (station.H s) ∧ Trial k (refCert s)) := by
      evt [hg, hh]
      exact ⟨(hg.bg.geometry.geo.good.of_le h1).good s, hh, hc.trial⟩

    -- Strong transfer from the reference; freeze at any time by periodicity.
    obtain ⟨d, hd, certifies⟩ := transfer_cert_strong hk ha (by
      intro A
      obtain ⟨n, a, hn⟩ := cv_echo A (period₀ ▸ hgeo₀.pos : 0 < Δ)
      refine ⟨_, _, _, _, _, ⟨a, hn⟩, (hgeo₀.good.of_le h1).good s, hh₀.of_le hk,
        hc.mono hk subset_rfl, cvg.shift ?_, HorCmp.recenter (cvh.of_le hk) ?_,
        CertCmp.recenter (cvf.lower hk) ?_⟩
      · evt [hg, period]
        rw [sub_zero, ← period]
        exact (hg.bg.geometry.geo.periodic s).int_mul n
      · evt [hg, period]
        rw [sub_zero, ← period]
        exact (hg.bg.geometry.geo.horPeriodic s).int_mul n
      · evt []
        rw [sub_zero]
        exact hpc.int_mul n)
    refine ⟨d, hd, ?_⟩
    evt [hg, period, certifies]
    exact ⟨certifies, hpc.adapt_cert (period ▸ hg.bg.geometry.geo.horPeriodic s)⟩

-- end internal

lemma cert_spec : Usually (∀ s, ∃ c > 0, Ev (
    Cert (preM-10:ℕ) s (station.G s) univ (station.H s) (cert s) c ∧ Periodic (cert s) Δ)) := /-impl-/
  both.mono (by intro _ h s; exact (h s).2)

lemma certCv : Usually (∀ s, CertCmp (preM-10:ℕ) (cert s) 0 (refCert s)) := /-impl-/
  both.mono (by intro _ h s; exact (h s).1)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
