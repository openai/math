module

public import OAI.NumberTheory.Langlands.BetaDefs
import OAI.NumberTheory.Langlands.Beta

/-! A short-window upper bound at a prime power atom. -/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set Filter Topology

theorem betaMeasure_window (m : Nat.Primes × ℕ+) :
    ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ u, 0 < u → u ≤ δ →
      betaMeasure univ (Icc (primeTime m - u) (primeTime m + u)) ≤
        ENNReal.ofReal (primeWeight m + C*u) := by
  let t := primeTime m
  have ht : 0 < t := primeTime_pos _
  let S := primeTime '' {m | primeTime m ≤ t + 1}
  have hf : S.Finite := (finite_primeTime_le _).image _
  let d := archDensity (1/2)
  let A := d t + 1
  have ha : 0 < A := add_pos (archDensity_pos _ ht) zero_lt_one
  have he : ∀ᶠ x in 𝓝 t, d x ≤ A ∧ (x ∈ S → x = t) := by
    have hc := (continuousOn_archDensity (1/2)).continuousAt (Ioi_mem_nhds ht)
    have hn : (S \ {t})ᶜ ∈ 𝓝 t := hf.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [hc.eventually (ge_mem_nhds (show d t < A from lt_add_one _)), hn]
      with x hx hn
    exact ⟨hx, fun h ↦ by_contra fun ne ↦ hn ⟨h,ne⟩⟩
  obtain ⟨δ,hδ,H⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨A*2, by positivity, min δ 1, by positivity, ?_⟩
  intro u hu hub
  obtain ⟨hdu,h1⟩ := le_min_iff.mp hub
  let s := Icc (t-u) (t+u)
  have hs : s ⊆ Metric.closedBall t δ := by
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hp : primeMeasure univ s ≤ ENNReal.ofReal (primeWeight m) := by
    rw [← primeMeasure_primeTime_of_mem (S := univ) (mem_univ _)]
    apply measure_mono_ae
    apply primeMeasure_ae_iff.mpr
    intro r hr
    exact (H (hs hr)).2 ⟨r.val, hr.2.trans (by linarith), rfl⟩
  have hc : archMeasure (1/2) s ≤ ENNReal.ofReal (A*2*u) := by
    rw [archMeasure, withDensity_apply _ (show MeasurableSet s from measurableSet_Icc)]
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal A ∂(volume.restrict (Ioi 0)) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc
          fun _ hx ↦ ENNReal.ofReal_le_ofReal (H (hs hx)).1)
      _ = ENNReal.ofReal A * (volume.restrict (Ioi 0)) s := setLIntegral_const ..
      _ ≤ ENNReal.ofReal A * volume s := by
        gcongr
        exact Measure.restrict_le_self
      _ = _ := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul ha.le]; congr 1; ring
  rw [betaMeasure, Measure.add_apply, ENNReal.ofReal_add (primeWeight_pos _).le (by positivity),
    add_comm]
  exact add_le_add hp hc

end OAI.NumberTheory.Langlands
