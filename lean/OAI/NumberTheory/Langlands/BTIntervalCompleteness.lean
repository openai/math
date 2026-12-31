module

public import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-!
# Tails, clipping, and interval completeness

On each order interval the rank and d₂ uniformities agree.
In particular complete BT metric spaces satisfy `RankCC`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {s t : ℝ}

/-- L² tail at strike t. -/
def tail₂ (x y : X) (t : ℝ) : ℝ :=
  √(sqGap x (shift y t) + sqGap y (shift x t))

theorem tail₂_nonneg (x y : X) (t : ℝ) : 0 ≤ tail₂ x y t :=
  Real.sqrt_nonneg _

theorem tail₂_comm (x y : X) (t : ℝ) : tail₂ x y t = tail₂ y x t := by
  rw [tail₂, tail₂, add_comm]

theorem tail₂_sq (x y : X) (t : ℝ) :
    tail₂ x y t ^ 2 = sqGap x (shift y t) + sqGap y (shift x t) :=
  Real.sq_sqrt (add_nonneg (sqGap_nonneg ..) (sqGap_nonneg ..))

@[simp] theorem tail₂_zero (x y : X) : tail₂ x y 0 = d₂ x y := by
  rw [← sq_eq_sq₀ (tail₂_nonneg ..) (d₂_nonneg ..), tail₂_sq, d₂_sq, shift_zero, shift_zero]

theorem tail₂_eq_zero {x y : X} :
    tail₂ x y t = 0 ↔ x ≤ shift y t ∧ y ≤ shift x t := by
  rw [← sq_eq_zero_iff, tail₂_sq,
    add_eq_zero_iff_of_nonneg (sqGap_nonneg ..) (sqGap_nonneg ..),
    sqGap_eq_zero, sqGap_eq_zero]

theorem tail₂_antitone (x y : X) : Antitone (tail₂ x y) := fun _ _ h =>
  Real.sqrt_le_sqrt (add_le_add
    (sqGap_anti_right (shift_mono_right _ h) _)
    (sqGap_anti_right (shift_mono_right _ h) _))

theorem tail₂_triangle (x y z : X) (s t : ℝ) :
    tail₂ x z (s + t) ≤ tail₂ x y s + tail₂ y z t := by
  apply BT.le_add_of_sq_div (tail₂_nonneg ..) (tail₂_nonneg ..)
  intro a b ha hb
  have h₁ := sqGap_div_triangle x (shift y s) (shift (shift z t) s) ha hb
  have h₂ := sqGap_div_triangle z (shift y t) (shift (shift x s) t) hb ha
  rw [sqGap_shift_shift, shift_shift, add_comm t s] at h₁
  rw [sqGap_shift_shift, shift_shift, add_comm b a] at h₂
  simp only [tail₂_sq, add_div]
  linarith

theorem tendsto_sqGap_shift (x y : X) :
    Tendsto (fun t => sqGap x (shift y t)) atTop (𝓝 0) := by
  simpa only [sqGap_shift_right, mul_zero] using!
    (tendsto_integral_Ioi_zero (μ := volume) (f := fun t => gap x (shift y t))
      tendsto_id).const_mul 2

theorem tendsto_tail₂ (x y : X) : Tendsto (tail₂ x y) atTop (𝓝 0) := by
  unfold tail₂
  simpa using ((tendsto_sqGap_shift x y).add (tendsto_sqGap_shift y x)).sqrt

theorem sqGap_le_shift (x y : X) (ht : 0 ≤ t) :
    sqGap x y ≤ sqGap x (shift y t) + 2 * t * gap x y := by
  rw [← sub_le_iff_le_add', sqGap_sub_shift]
  have h : ∫ s in (0 : ℝ)..t, gap x (shift y s) ≤ ∫ _ in (0 : ℝ)..t, gap x y :=
    intervalIntegral.integral_mono_on ht ((continuous_gap_shift ..).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun _ hs => gap_anti_right (le_shift y hs.1) x)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  linarith

theorem d₂_sq_le_tail₂ (x y : X) (ht : 0 ≤ t) :
    d₂ x y ^ 2 ≤ tail₂ x y t ^ 2 + 2 * t * rdist x y := by
  rw [d₂_sq, tail₂_sq, rdist]
  linarith [sqGap_le_shift x y ht, sqGap_le_shift y x ht]

theorem sqGap_chop_left (o x : X) (t : ℝ) :
    sqGap (chop o x t) x = sqGap o (shift x t) := by
  rw [chop, sup_comm, sqGap_sup_of_le _ inf_le_left, sqGap_shift_left, neg_neg]

theorem sqGap_chop_right (o x : X) (ht : 0 ≤ t) :
    sqGap x (chop o x t) = sqGap x (shift o t) := by
  refine le_antisymm ?_ (sqGap_anti_right (chop_le o x ht) _)
  calc
    _ ≤ sqGap x (x ⊓ shift o t) := sqGap_anti_right le_sup_left _
    _ = _ := by rw [inf_comm, sqGap_inf_of_le _ le_rfl]

theorem d₂_chop_self (o x : X) (ht : 0 ≤ t) :
    d₂ (chop o x t) x = tail₂ o x t := by
  rw [← sq_eq_sq₀ (d₂_nonneg ..) (tail₂_nonneg ..), d₂_sq,
    sqGap_chop_left, sqGap_chop_right _ _ ht, tail₂_sq]

theorem tail₂_sq_eq_sqGap (x y : X) (ht : 0 ≤ t) :
    tail₂ x y t ^ 2 = sqGap (x ⊔ y) (shift (x ⊓ y) t) := by
  rw [tail₂_sq, shift_inf, sqGap_sup_inf_of_le (le_shift _ ht) (le_shift _ ht)]

theorem tail₂_le_of_mem_Icc {x y a b : X} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (ht : 0 ≤ t) :
    tail₂ x y t ≤ tail₂ a b t := by
  apply le_of_sq_le_sq _ (tail₂_nonneg ..)
  rw [tail₂_sq_eq_sqGap _ _ ht, tail₂_sq]
  exact (sqGap_mono_left (sup_le hx.2 hy.2) _).trans
    ((sqGap_anti_right (shift_mono_left _ (le_inf hx.1 hy.1)) _).trans
      (le_add_of_nonneg_left (sqGap_nonneg ..)))

variable [MetricSpace X] [BTMetric X]

theorem dist_chop_self (o x : X) (ht : 0 ≤ t) :
    dist (chop o x t) x = tail₂ o x t := by
  rw [dist_eq_d₂, d₂_chop_self o x ht]

theorem tendsto_chop (o x : X) : Tendsto (chop o x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact (tendsto_tail₂ o x).congr' ((eventually_ge_atTop 0).mono fun t ht =>
    (dist_chop_self _ _ ht).symm)

theorem dense_isScalarBound (o : X) : Dense {x | IsScalarBound o x} := fun x =>
  mem_closure_of_tendsto (tendsto_chop o x)
    (Eventually.of_forall fun _ => isScalarBound_chop ..)


namespace BTMetric

theorem tendsto_dist_iff {ι : Type*} {l : Filter ι} {x y : ι → X} :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) ↔
    Tendsto (fun i => rdist (x i) (y i)) l (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t, 0 ≤ t ∧ ∀ᶠ i in l, tail₂ (x i) (y i) t < ε := by
  constructor
  · intro h
    constructor
    · refine squeeze_zero (fun _ => rdist_nonneg ..) (fun _ => rdist_le_dist ..) ?_
      simpa using h.const_mul (√(BT.mass X))
    · intro ε hε
      refine ⟨0, le_rfl, ?_⟩
      simpa only [tail₂_zero, ← dist_eq_d₂] using h.eventually (gt_mem_nhds hε)
  · rintro ⟨hr, hu⟩
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le dist_nonneg, ?_⟩
    intro ε hε
    obtain ⟨t, ht, ht'⟩ := hu _ (half_pos hε)
    have hsmall : 2 * t * 0 < ε ^ 2 / 2 := by rw [mul_zero]; positivity
    filter_upwards [ht', (hr.const_mul (2 * t)).eventually (gt_mem_nhds hsmall)] with i hi hi'
    rw [dist_eq_d₂, ← sq_lt_sq₀ (d₂_nonneg ..) hε.le]
    have hs := (sq_lt_sq₀ (tail₂_nonneg ..) (half_pos hε).le).mpr hi
    refine (d₂_sq_le_tail₂ _ _ ht).trans_lt ?_
    nlinarith

theorem tendsto_dist_iff_of_mem_Icc {ι : Type*} {l : Filter ι} {x y : ι → X}
    {a b : X} (hx : ∀ᶠ i in l, x i ∈ Icc a b) (hy : ∀ᶠ i in l, y i ∈ Icc a b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) ↔
    Tendsto (fun i => rdist (x i) (y i)) l (𝓝 0) := by
  rw [tendsto_dist_iff]
  apply and_iff_left
  intro ε hε
  obtain ⟨t, ht, ht'⟩ :=
    ((eventually_ge_atTop 0).and ((tendsto_tail₂ a b).eventually (gt_mem_nhds hε))).exists
  refine ⟨t, ht, ?_⟩
  filter_upwards [hx, hy] with i hi hi' using (tail₂_le_of_mem_Icc hi hi' ht).trans_lt ht'

private theorem complete_iff {Y : Type*} [MetricSpace Y] (s : Set Y) :
    IsComplete s ↔ ∀ (f : Filter Y), f.NeBot → (∀ᶠ x in f, x ∈ s) →
      Tendsto (fun p : Y × Y => dist p.1 p.2) (f ×ˢ f) (𝓝 0) →
      ∃ y ∈ s, Tendsto (fun x => dist x y) f (𝓝 0) := by
  constructor
  · intro h f hf hs hd
    obtain ⟨x, hx, hxl⟩ := h f ⟨hf, tendsto_id'.mp
      (tendsto_uniformity_iff_dist_tendsto_zero.mpr hd)⟩ (le_principal_iff.mpr hs)
    exact ⟨x, hx, tendsto_iff_dist_tendsto_zero.mp (tendsto_id'.mpr hxl)⟩
  · rintro h f ⟨hf, hd⟩ hs
    obtain ⟨x, hx, hxl⟩ := h f hf (le_principal_iff.mp hs)
      (tendsto_uniformity_iff_dist_tendsto_zero.mp (tendsto_id'.mpr hd))
    exact ⟨x, hx, tendsto_id'.mp (tendsto_iff_dist_tendsto_zero.mpr hxl)⟩

private theorem complete_Icc_iff (a b : X) :
    IsComplete (Icc a b) ↔ (letI := Ranked.metricSpace X; IsComplete (Icc a b)) := by
  refine (complete_iff _).trans
    (Iff.trans ?_ (@complete_iff X (Ranked.metricSpace X) _).symm)
  refine forall_congr' fun f => imp_congr_ctx Iff.rfl (fun _ => imp_congr_ctx Iff.rfl fun hs => ?_)
  refine imp_congr_ctx (tendsto_dist_iff_of_mem_Icc (tendsto_fst.eventually hs)
    (tendsto_snd.eventually hs)) (fun _ => exists_congr fun x => ?_)
  exact and_congr_right fun hx => tendsto_dist_iff_of_mem_Icc hs (Eventually.of_forall fun _ => hx)

theorem isComplete_Icc [RankCC X] (a b : X) : IsComplete (Icc a b) :=
  (complete_Icc_iff a b).mpr (RankCC.complete a b)

theorem rankCC_of_isComplete_Icc (h : ∀ a b : X, IsComplete (Icc a b)) : RankCC X :=
  ⟨fun a b => (complete_Icc_iff a b).mp (h a b)⟩

variable (X) in
theorem rankCC [CompleteSpace X] : RankCC X := by
  have := orderClosedTopology X
  exact rankCC_of_isComplete_Icc (fun _ _ => isClosed_Icc.isComplete)

end BTMetric
end OAI.NumberTheory.Langlands
