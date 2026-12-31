module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Paths and integrals with values in cubes

* Mean value inequalities. Along a path of cubes with a right derivative at each
  vertex, the upper right slope of `Box.N` is bounded by `Box.N` of the derivative.
* Bochner integral estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Mean value -/

namespace Box

variable (b : Box)

private theorem N_smul_pos {r : ℝ} (hr : 0 < r) (x : Cu E) : b.N (r • x) = r * b.N x := by
  simp only [N, cdif_const_smul, norm_smul_of_nonneg hr.le, mul_div_assoc, Finset.mul_sum]

variable {t r : ℝ} {f : Cu (ℝ → E)} {v : Cu E}

/-- The upper right slope of N is bounded by N of the right derivative. -/
theorem slope_N_lt (hf : b.At (HasDerivWithinAt f v (Ici t) t)) (hr : b.N v < r) :
    ∀ᶠ u in 𝓝[>] t, slope (fun x => b.N (f x)) t u < r := by
  have h : b.At (Tendsto (slope f t) (𝓝[>] t) (𝓝 v)) :=
    fun _ hj => (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
      ((hf hj).mono Ioi_subset_Ici_self)
  filter_upwards [(b.tendsto_N h).eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with u hu ht
  have htu : 0 < (u-t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht)
  change b.N (slope f t u) < r at hu
  simp only [slope_def_module] at hu
  rw [N_smul_pos b htu] at hu
  rw [slope_def_module, smul_eq_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) htu.le) hu
  simpa only [sub_add_cancel] using b.N_add_le (f u - f t) (f t)

theorem slope_osc_lt (hf : b.At (HasDerivWithinAt f v (Ici t) t)) (hr : b.osc v < r) :
    ∀ᶠ u in 𝓝[>] t, slope (fun x => b.osc (f x)) t u < r := by
  have hd : b.At (HasDerivWithinAt
      (fun x => f x - vertex ∅ (f x)) (v - vertex ∅ v) (Ici t) t) :=
    fun _ hj => (hf hj).sub (hf.vertex (Finset.empty_subset _))
  simpa only [N_sub_vertex] using b.slope_N_lt hd (by rwa [N_sub_vertex])

variable {a c : ℝ} {f' : Cu (ℝ → E)} {B B' : ℝ → ℝ}

private theorem toRight {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : ℝ → G} {w : G} (ht : t ∈ Ico a c) (hd : HasDerivWithinAt g w (Icc a c) t) :
    HasDerivWithinAt g w (Ici t) t :=
  hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2)
    (Icc_subset_Icc ht.1 le_rfl))

/-- Mean value inequality in N, comparison with a scalar function. -/
theorem N_le_of_deriv
    (hd : ∀ x ∈ Icc a c, b.At (HasDerivWithinAt f (f' x) (Icc a c) x))
    (ha : b.N (f a) ≤ B a)
    (hB : ∀ x ∈ Icc a c, HasDerivWithinAt B (B' x) (Icc a c) x)
    (h : ∀ x ∈ Icc a c, b.N (f' x) ≤ B' x)
    (ht : t ∈ Icc a c) :
    b.N (f t) ≤ B t := by
  have hc : ContinuousOn (fun x => b.N (f x)) (Icc a c) :=
    fun x hx => b.tendsto_N fun _ hj => (hd x hx hj).continuousWithinAt
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := B') hc ha
    (fun x hx => (hB x hx).continuousWithinAt)
    (fun x hx => toRight hx (hB x (Ico_subset_Icc_self hx))) ?_ ht
  intro x hx r hr
  have hx' := Ico_subset_Icc_self hx
  exact (b.slope_N_lt (fun _ hj => toRight hx (hd x hx' hj))
    ((h x hx').trans_lt hr)).frequently

theorem N_sub_le_of_deriv (hac : a ≤ c)
    (hd : ∀ x ∈ Icc a c, b.At (HasDerivWithinAt f (f' x) (Icc a c) x))
    (hB : ∀ x ∈ Icc a c, HasDerivWithinAt B (B' x) (Icc a c) x)
    (h : ∀ x ∈ Icc a c, b.N (f' x) ≤ B' x) :
    b.N (f c - f a) ≤ B c - B a := by
  refine b.N_le_of_deriv (f := fun x => f x - f a) (f' := f') (B := fun x => B x - B a)
    (fun x hx _ hj => (hd x hx hj).sub_const (f a)) ?_
    (fun x hx => (hB x hx).sub_const (B a)) h ⟨hac, le_rfl⟩
  simp

end Box

/-! ### Bochner integrals -/

section

variable {s : Finset ℕ}

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : Cu (α → E)}

omit [NormedSpace ℝ E] in
theorem integrable_cdif (h : OnCube s (Integrable f μ)) :
    Integrable (fun x => cdif s (f x)) μ := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [cdif_empty]
    exact h.vertex (Finset.empty_subset _)
  | @insert i s hi ih =>
    obtain ⟨h0, h1⟩ := onCube_insert.mp h
    simp only [cdif_insert hi]
    exact (ih (f := cshift {i} f) h1).sub (ih h0)

theorem cdif_integral (h : OnCube s (Integrable f μ)) :
    cdif s (∫ x, f x ∂μ) = ∫ x, cdif s (f x) ∂μ := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [vertex]
  | @insert i s hi ih =>
    obtain ⟨h0, h1⟩ := onCube_insert.mp h
    change OnCube s (Integrable (cshift {i} f) μ) at h1
    simp only [cdif_insert hi]
    refine (congrArg₂ (· - ·) (ih h1) (ih h0)).trans ?_
    exact (integral_sub (integrable_cdif h1) (integrable_cdif h0)).symm

namespace Box

variable (b : Box)

theorem coeff_integral (h : OnCube s (Integrable f μ)) :
    b.coeff s (∫ x, f x ∂μ) = ∫ x, b.coeff s (f x) ∂μ := by
  unfold coeff
  rw [cdif_integral h, integral_smul]

omit [NormedSpace ℝ E] in
theorem integrable_N (h : b.At (Integrable f μ)) : Integrable (fun x => b.N (f x)) μ :=
  integrable_finsetSum _ fun _ hs =>
    (integrable_cdif (h.subset (Finset.mem_powerset.mp hs))).norm.div_const _

omit [NormedSpace ℝ E] in
theorem integrable_osc (h : b.At (Integrable f μ)) : Integrable (fun x => b.osc (f x)) μ :=
  integrable_finsetSum _ fun _ hs =>
    (integrable_cdif (h.subset (Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2))).norm.div_const _

theorem N_integral_le (h : b.At (Integrable f μ)) :
    b.N (∫ x, f x ∂μ) ≤ ∫ x, b.N (f x) ∂μ := by
  unfold N
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro t ht
    rw [cdif_integral (h.subset (Finset.mem_powerset.mp ht)), integral_div]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (b.step_nonneg _)
  · exact fun _ ht => (integrable_cdif (h.subset (Finset.mem_powerset.mp ht))).norm.div_const _

theorem osc_integral_le (h : b.At (Integrable f μ)) :
    b.osc (∫ x, f x ∂μ) ≤ ∫ x, b.osc (f x) ∂μ := by
  unfold osc
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro t ht
    rw [cdif_integral (h.subset (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2)), integral_div]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (b.step_nonneg _)
  · exact fun _ ht =>
      (integrable_cdif (h.subset (Finset.mem_powerset.mp (Finset.mem_erase.mp ht).2))).norm.div_const _

end Box

end

variable {μ : Measure ℝ} {a c : ℝ} {f : Cu (ℝ → E)}

theorem cdif_intervalIntegral (h : OnCube s (IntervalIntegrable f μ a c)) :
    cdif s (∫ x in a..c, f x ∂μ) = ∫ x in a..c, cdif s (f x) ∂μ := by
  unfold intervalIntegral
  rw [cdif_sub]
  exact congrArg₂ (· - ·) (cdif_integral fun _ hj => (h hj).1)
    (cdif_integral fun _ hj => (h hj).2)

namespace Box
variable (b : Box)

omit [NormedSpace ℝ E] in
theorem intervalIntegrable_N (h : b.At (IntervalIntegrable f μ a c)) :
    IntervalIntegrable (fun x => b.N (f x)) μ a c :=
  ⟨b.integrable_N (fun _ hj => (h hj).1), b.integrable_N (fun _ hj => (h hj).2)⟩

theorem N_intervalIntegral_le (hac : a ≤ c) (h : b.At (IntervalIntegrable f μ a c)) :
    b.N (∫ x in a..c, f x ∂μ) ≤ ∫ x in a..c, b.N (f x) ∂μ := by
  simp only [intervalIntegral.integral_of_le hac]
  exact b.N_integral_le fun _ hj => (h hj).1

omit [NormedSpace ℝ E] in
theorem intervalIntegrable_osc (h : b.At (IntervalIntegrable f μ a c)) :
    IntervalIntegrable (fun x => b.osc (f x)) μ a c :=
  ⟨b.integrable_osc (fun _ hj => (h hj).1), b.integrable_osc (fun _ hj => (h hj).2)⟩

theorem osc_intervalIntegral_le (hac : a ≤ c) (h : b.At (IntervalIntegrable f μ a c)) :
    b.osc (∫ x in a..c, f x ∂μ) ≤ ∫ x in a..c, b.osc (f x) ∂μ := by
  simp only [intervalIntegral.integral_of_le hac]
  exact b.osc_integral_le fun _ hj => (h hj).1

end Box
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
