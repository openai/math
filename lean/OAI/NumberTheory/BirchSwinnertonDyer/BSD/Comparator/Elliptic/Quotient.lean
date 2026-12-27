module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.EllipticQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Mount
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite


public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open BSD.Common Cubic BSDSpec.Elliptic _root_.CategoryTheory CategoryTheory Filter Topology

private theorem entireL_spec (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    EntireL E (ec E).entireL := by
  refine ⟨(ec E).entireL_differentiable, fun z hz => ?_⟩
  exact ((ec E).entireL_eq_L hz).trans (comparison E (ec E).toAV (Iso.refl _) z hz).2.symm

private theorem eq_entireL (E : WeierstrassCurve ℚ) [E.IsElliptic] {L : ℂ → ℂ}
    (h : EntireL E L) : L = (ec E).entireL := by
  funext z
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2)
    (fun _ _ => h.1.analyticAt _) (fun _ _ => (entireL_spec E).1.analyticAt _)
    isPreconnected_univ trivial ?_ trivial
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with y hy
  exact (h.2 y hy).trans ((entireL_spec E).2 y hy).symm

private lemma eventually_ne (E : EC ℚ) : ∀ᶠ z in 𝓝[≠] (1:ℂ), E.entireL z ≠ 0 := by
  have n : analyticOrderAt E.entireL 1 ≠ ⊤ := by simp [E.analyticOrderAt_one]
  exact (E.entireL_differentiable.analyticAt 1).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun g => n (analyticOrderAt_eq_top.mpr g))

theorem quotient_value : QuotientValue where
  coverage E _ :=
    ⟨fun _ h => (comparison E (ec E).toAV (Iso.refl _) _ h).1,
      exists_minimal E, invariant E, _, entireL_spec E⟩
  arithmetic E _ m :=
    ⟨arithmetic E m, _, (ec E).B_pos, fun _ _ _ g w => arithmeticValue_eq E m g w⟩
  value ι _ E r P Ω L n h m g w d s := by
    simp_rw [fun i => arithmeticValue_eq _ (m i) (g i) (w i),
      fun i => eq_entireL _ (d i)]
    obtain ⟨ne,f,a,e,z⟩ := P6.Interpolation.relative_quotient (fun i => ec (E i)) n (by
      simpa only [fun i => rank_eq _ (g i)] using s)
    refine ⟨f, a, e ▸ ne, e, ?_⟩
    exact (eventually_all.mpr (fun i => eventually_ne (ec (E i)))).and z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
