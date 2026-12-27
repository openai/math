module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Set
open scoped Topology

namespace BSD.P3.Potential

/-- The filter of sets of planar density one at a point. Membership means
the relative outer area of the complement in closed balls tends to zero. -/
def ap (z : ℂ) : Filter ℂ where
  sets := {s | Tendsto (fun r => volume (closedBall z r \ s) / volume (closedBall z r))
    (𝓝[>] 0) (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    simp only [_root_.Set.mem_ofPred]
    intro s t hs h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le) ?_
    intro r
    apply ENNReal.div_le_div_right
    exact measure_mono fun _ hx => ⟨hx.1, mt (@h _) hx.2⟩
  inter_sets := by
    simp only [_root_.Set.mem_ofPred]
    intro s t hs ht
    have h := hs.add ht
    rw [add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    intro r
    dsimp
    have eq : closedBall z r \ (s ∩ t) = (closedBall z r \ s) ∪ (closedBall z r \ t) := by
      ext; simp; tauto
    rw [← ENNReal.add_div, eq]
    exact ENNReal.div_le_div_right (measure_union_le _ _) _

theorem mem_ap {z : ℂ} {s : Set ℂ} :
    s ∈ ap z ↔ Tendsto (fun r => volume (closedBall z r \ s) / volume (closedBall z r))
      (𝓝[>] 0) (𝓝 0) := Iff.rfl

theorem ap_le_ae (z : ℂ) : ap z ≤ ae volume := by
  intro s hs
  have h (r : ℝ) : volume (closedBall z r \ s) = 0 :=
    measure_mono_null (fun _ hx => hx.2) (mem_ae_iff.mp hs)
  simp [mem_ap, h]

theorem ap_le_nhds (z : ℂ) : ap z ≤ 𝓝 z := by
  intro s hs
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hs with ⟨ε, hε, h⟩
  rw [mem_ap]
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT hε] with r hr
  rw [Set.sdiff_eq_empty.mpr ((closedBall_subset_closedBall hr.2).trans h)]
  simp

theorem ap_le_nhdsWithin_compl_singleton (z : ℂ) : ap z ≤ 𝓝[≠] z := by
  refine le_inf (ap_le_nhds z) (le_principal_iff.mpr (ap_le_ae z ?_))
  simp [mem_ae_iff]

instance (z : ℂ) : (ap z).NeBot := by
  constructor
  intro h
  have s : ∅ ∈ ap z := by simp [h]
  rw [mem_ap] at s
  have : (0 : ENNReal) = 1 := by
    apply tendsto_nhds_unique s
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [sdiff_empty]
    exact (ENNReal.div_self (measure_closedBall_pos volume z hr).ne' measure_closedBall_lt_top.ne).symm
  exact zero_ne_one this

theorem mem_ap_ball {z : ℂ} {s : Set ℂ} :
    s ∈ ap z ↔ Tendsto (fun r => volume (ball z r \ s) / volume (ball z r))
      (𝓝[>] 0) (𝓝 0) := by
  have eq (r : ℝ) : ball z r =ᵐ[volume] closedBall z r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume z r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [mem_ap]
  simp_rw [measure_congr ((eq _).diff (EventuallyEq.refl _ s)), measure_congr (eq _)]

private theorem real_prop_iff {s : Set ℂ} (b : ℝ → Set ℂ) :
    Tendsto (fun r => volume.real (b r \ s) / volume.real (b r)) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun r => volume (b r \ s) / volume (b r)) (𝓝[>] 0) (𝓝 0) := by
  have h (r : ℝ) : volume (b r \ s) / volume (b r) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by
      rw [one_mul]
      exact measure_mono sdiff_subset)
  simpa [measureReal_def, ENNReal.toReal_div] using
    (ENNReal.tendsto_toReal_iff (fi := 𝓝[>] (0 : ℝ))
      (fun r => ((h r).trans_lt ENNReal.one_lt_top).ne) (x := 0) (by simp))

theorem mem_ap_real {z : ℂ} {s : Set ℂ} :
    s ∈ ap z ↔ Tendsto (fun r => volume.real (closedBall z r \ s) / volume.real (closedBall z r))
      (𝓝[>] 0) (𝓝 0) := by rw [real_prop_iff, mem_ap]

theorem mem_ap_ball_real {z : ℂ} {s : Set ℂ} :
    s ∈ ap z ↔ Tendsto (fun r => volume.real (ball z r \ s) / volume.real (ball z r))
      (𝓝[>] 0) (𝓝 0) := by rw [real_prop_iff, mem_ap_ball]

theorem tendsto_ap_real_iff {z : ℂ} {f : ℂ → ℝ} {x : ℝ} :
    Tendsto f (ap z) (𝓝 x) ↔
      ∀ ε > 0, Tendsto (fun r =>
        volume.real {w ∈ ball z r | ε < |f w - x|} / volume.real (ball z r)) (𝓝[>] 0) (𝓝 0) := by
  rw [nhds_basis_closedBall.tendsto_right_iff]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [Filter.Eventually, mem_ap_ball_real]
  have h (r : ℝ) :
      ball z r \ {w | f w ∈ closedBall x ε} = {w ∈ ball z r | ε < |f w - x|} := by
    ext; simp [mem_closedBall, Real.dist_eq]
  simp_rw [h]

end BSD.P3.Potential

end OAI.NumberTheory.BirchSwinnertonDyer
