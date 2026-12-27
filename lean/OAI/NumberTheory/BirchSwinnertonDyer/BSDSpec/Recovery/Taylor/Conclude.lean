module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Taylor
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Countability
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Arc
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Draw
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Echo

/-!
# From pairs to isogeny classes
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor

open MeasureTheory

open Filter
open scoped Topology ENNReal

open BSD.Common in
private theorem representatives :
    ∃ s : Set Target, s.Countable ∧ ∀ T : Target, ∃ U ∈ s, T.A.Isogenous U.A := by
  obtain ⟨s, hs, cover⟩ := CountFT.countable_groups
    (fun T : Target => T.av.av.toGS) (fun _ => inferInstance)
  refine ⟨s, hs, fun T => ?_⟩
  obtain ⟨U, mem, ⟨e⟩⟩ := cover T
  exact ⟨U, mem, (T.isogenous_iff U).mpr (GS.Isogenous.of_iso e)⟩

private theorem intrinsic (T U : Target) (h : T.A.Isogenous U.A) : c T = c U := by
  have germ : filled T =ᶠ[𝓝 0] filled U := by
    have mer := T.spectrum.extends_derivative.1 0
    filter_upwards [eventually_nhdsWithin_iff.mp mer.eventually_analyticAt] with z hz
    rw [filled, filled, T.m_congr U h]
    split
    · rfl
    · next ne =>
        rw [T.Q_congr U h (not_lt.mpr (hz ne).meromorphicOrderAt_nonneg)]
  funext n
  rw [c, c, germ.iteratedDeriv_eq]

private theorem random (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    ∀ᵐ i ∂draws b, ∀ (T U : Target) (S : Set ℕ), Sparse S →
      rate T U (fun j => a j + (i j : ℕ)) Sᶜ = (radius T U)⁻¹ := by
  obtain ⟨s, hs, cover⟩ := representatives
  have := hs.to_subtype
  have ae := ae_all_iff.mpr (fun T : s => ae_all_iff.mpr (fun U : s =>
    random_pair a b ha hb T U))
  filter_upwards [ae] with i hi T U S h
  obtain ⟨t, st, ht⟩ := cover T
  obtain ⟨u, su, hu⟩ := cover U
  rw [rate, intrinsic T t ht, intrinsic U u hu,
    radius, T.m_congr t ht, U.m_congr u hu]
  exact hi ⟨t, st⟩ ⟨u, su⟩ S h

/-- Pre-nonvanishing high-frequency isogeny. -/
private theorem high {T U : Target} (r : ℝ)
    (h : ∀ z, z ≠ 0 → r < ‖z‖ → T.m z = U.m z) : T.A.Isogenous U.A := by
  have finite : {z | T.m z ≠ U.m z ∧ z.im ≠ 0}.Finite := by
    apply (small T U r).subset
    rintro z ⟨gap, im⟩
    have zn : z ≠ 0 := by rintro rfl; exact im rfl
    exact ⟨zn, sub_ne_zero.mpr gap, not_lt.mp (fun lt => gap (h z zn lt))⟩
  exact BSD.Sonar.echo_real T.av U.av T.marks U.marks finite

public theorem results_impl : Results where
  filled_analytic := filled_analytic
  intrinsic := intrinsic
  recovery T U rat J S b R hr wide lo hi hs low := by
    have annulus := recover_at (T := T) (U := U) hr wide lo hi hs low
    refine ⟨annulus, ?_⟩
    rintro rfl
    exact high (innerRadius b) fun z zn lt =>
      annulus z zn (enorm_lt_top) (Or.inl lt)
  periodic := periodic
  distance T U := by
    refine ⟨radius_pos, ?_⟩
    rw [radius_top]
    constructor
    · exact fun h => high 0 fun z zn _ => h z zn
    · intro h
      rw [T.m_congr U h]; exact fun _ _ => rfl
  random := random

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Taylor
