module

public import OAI.Analysis.Fourier.RectangularTorus.Definition
public import OAI.Analysis.VectorCalculus.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The period lattice and the fundamental box

* Index norms and shifts
* Unique representatives, compactness and volume
* Distance on the torus, including local comparison with Euclidean distance
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open Set Metric _root_.MeasureTheory
open scoped FastNormed FastVector

variable {d : ℕ} {L : ℝ}

/-! ## The action of the period lattice -/

section

variable (L)

@[simp] theorem perShift_apply (k : Fin d → ℤ) (i) :
    perShift L k i = L * k i := rfl

@[simp] theorem perShift_zero : perShift L (0 : Fin d → ℤ) = 0 := by ext; simp

@[simp] theorem perShift_neg (k : Fin d → ℤ) : perShift L (-k) = -perShift L k := by ext; simp

@[simp] theorem perShift_add (k j : Fin d → ℤ) :
    perShift L (k + j) = perShift L k + perShift L j := by ext; simp [mul_add]

@[simp] theorem perShift_sub (k j : Fin d → ℤ) :
    perShift L (k - j) = perShift L k - perShift L j := by ext; simp [mul_sub]

theorem perShift_sum (k : Fin d → ℤ) :
    perShift L k = ∑ i, k i • (L • unitVec i) := by
  ext i
  simp [unitVec, Pi.single_apply, mul_comm L]

theorem perShift_unit (i : Fin d) : perShift L (Pi.single i 1) = L • unitVec i := by
  ext j
  by_cases h : j = i <;> simp [h, unitVec]

variable {L} {E : Type*} {f : V d → E}

theorem IsPer.perShift (h : IsPer L f) (x k) : f (x + perShift L k) = f x := by
  have h' (s : Finset (Fin d)) : Function.Periodic f (∑ i ∈ s, k i • (L • unitVec i)) := by
    induction s using Finset.induction_on with
    | empty => intro; simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact Function.Periodic.add_period (Function.Periodic.zsmul (h i) _) ih
  rw [perShift_sum]; exact h' _ x

theorem isPer_iff : IsPer L f ↔ ∀ x k, f (x + perShift L k) = f x :=
  ⟨IsPer.perShift, fun h i x => by rw [← perShift_unit, h]⟩

end

/-! ## Integer boxes and norms -/

section

/-- Box of cutoff indices; the norm on the integer vectors is **max**,
though our spatial variables have Euclidean norm. -/
def perModes (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

variable {N : ℕ} {k : Fin d → ℤ}

@[simp] theorem mem_perModes : k ∈ perModes d N ↔ ‖k‖ ≤ N := by
  rw [perModes, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (by positivity)]
  apply forall_congr'
  intro i
  rw [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs]
  norm_cast

@[simp] theorem card_perModes (d N : ℕ) : (perModes d N).card = (2 * N + 1) ^ d := by
  rw [perModes, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc,
    Finset.card_univ, Fintype.card_fin]
  congr 1; omega

@[simp] theorem perModes_zero (d : ℕ) : perModes d 0 = {0} := by ext; simp

theorem mem_perModes_iff_lt : k ∈ perModes d N ↔ ‖k‖ < N + 1 := by
  rw [mem_perModes, pi_norm_le_iff_of_nonneg (by positivity), pi_norm_lt_iff (by positivity)]
  apply forall_congr'
  intro i
  rw [Int.norm_eq_abs]
  exact_mod_cast (Int.lt_add_one_iff (a := |k i|) (b := (N : ℤ))).symm

theorem le_norm_of_notMem_perModes (h : k ∉ perModes d N) : N + 1 ≤ ‖k‖ :=
  le_of_not_gt fun hk => h (mem_perModes_iff_lt.mpr hk)

theorem one_le_norm_index (h : k ≠ 0) : 1 ≤ ‖k‖ := by
  have hk : k ∉ perModes d 0 := by simpa [perModes_zero]
  simpa using le_norm_of_notMem_perModes hk

private theorem norm_shift_coord (L : ℝ) (k : Fin d → ℤ) (i : Fin d) :
    ‖perShift L k i‖ = |L| * ‖k i‖ := by simp [Int.norm_eq_abs]

theorem norm_perShift_le (L : ℝ) (k : Fin d → ℤ) :
    ‖perShift L k‖ ≤ d * (|L| * ‖k‖) := by
  apply (norm_le_sum_coord _).trans
  simp_rw [norm_shift_coord]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (norm_le_pi_norm k i) (abs_nonneg L))

theorem norm_perShift_ge (L : ℝ) (k : Fin d → ℤ) :
    |L| * ‖k‖ ≤ ‖perShift L k‖ := by
  rcases (abs_nonneg L).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact norm_nonneg _
  rw [← le_div_iff₀' h, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_div_iff₀' h, ← norm_shift_coord]
  exact PiLp.norm_apply_le ..

theorem norm_perShift_lower (L) {k : Fin d → ℤ} (hk : k ≠ 0) : |L| ≤ ‖perShift L k‖ :=
  (le_mul_of_one_le_right (abs_nonneg L) (one_le_norm_index hk)).trans (norm_perShift_ge L k)

end

/-! ## Inscribed and circumscribed balls -/

theorem mem_perBox_of_norm_lt {x : V d} (h : ‖x‖ < L / 2) : x ∈ perBox L := by
  intro i
  rw [neg_div]
  exact Ioo_subset_Ico_self (abs_lt.mp ((PiLp.norm_apply_le _ i).trans_lt h))

theorem ball_subset_perBox (L) : ball (0 : V d) (L / 2) ⊆ perBox L :=
  fun _ hx => mem_perBox_of_norm_lt (mem_ball_zero_iff.mp hx)

theorem closedBall_subset_perBox {r : ℝ} (h : r < L / 2) :
    closedBall (0 : V d) r ⊆ perBox L :=
  (closedBall_subset_ball h).trans (ball_subset_perBox L)

theorem zero_mem_perBox (hL : 0 < L) : (0 : V d) ∈ perBox L :=
  ball_subset_perBox L (mem_ball_self (by positivity))

theorem abs_coord_le_of_mem_perBox {x : V d} (hx : x ∈ perBox L) (i) : |x i| ≤ L / 2 := by
  rw [abs_le, ← neg_div]; exact ⟨(hx i).1, (hx i).2.le⟩

theorem norm_sq_le_of_mem_perBox {x : V d} (h : x ∈ perBox L) :
    ‖x‖ ^ 2 ≤ d * (L / 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (abs_coord_le_of_mem_perBox h i) _).trans_eq (by simp)

theorem norm_le_of_mem_perBox_three (hL : 0 ≤ L) {x : R3} (h : x ∈ perBox L) :
    ‖x‖ ≤ 0.9 * L :=
  le_of_sq_le_sq ((norm_sq_le_of_mem_perBox h).trans (by linarith only [sq_nonneg L]))
    (by positivity)

theorem norm_le_side_of_mem_perBox {x : R3} (hL : 0 ≤ L) (hx : x ∈ perBox L) :
    ‖x‖ ≤ L :=
  (norm_le_of_mem_perBox_three hL hx).trans (mul_le_of_le_one_left hL (by norm_num))

/-! ## Fundamental domain -/

theorem existsUnique_shift_mem_perBox (hL : 0 < L) (x : V d) :
    ∃! k, x + perShift L k ∈ perBox L := by
  have he (i) : ∃! n : ℤ, x i + L * n ∈ Ico (-L / 2) (L / 2) := by
    rw [show L / 2 = -L / 2 + L by ring]
    simpa only [zsmul_eq_mul, mul_comm L] using
      existsUnique_add_zsmul_mem_Ico hL (x i) (-L / 2)
  choose k hk hk' using he
  exact ⟨k, hk, fun j hj => funext fun i => hk' i _ (hj i)⟩

theorem exists_shift_mem_perBox (hL : 0 < L) (x : V d) :
    ∃ k, x + perShift L k ∈ perBox L :=
  (existsUnique_shift_mem_perBox hL x).exists

theorem shift_eq_zero_of_mem_perBox (hL : 0 < L) {x : V d} {k}
    (hx : x ∈ perBox L) (hk : x + perShift L k ∈ perBox L) : k = 0 :=
  (existsUnique_shift_mem_perBox hL x).unique hk (by simpa)

/-! ## Volume -/

section

variable (L)

theorem isBounded_perBox : Bornology.IsBounded (perBox (d := d) L) :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨_, fun _ hx =>
    mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_perBox hx))⟩

theorem isCompact_closure_perBox : IsCompact (closure (perBox (d := d) L)) :=
  (isBounded_perBox L).isCompact_closure

theorem perBox_preimage_pi :
    perBox (d := d) L = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ => Set.Ico (-L / 2) (L / 2)) := by
  ext; simp [perBox, Set.mem_pi]

theorem measurableSet_perBox : MeasurableSet (perBox (d := d) L) := by
  rw [perBox_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp _).measurable

theorem volume_perBox : volume (perBox (d := d) L) = ENNReal.ofReal L ^ d := by
  rw [perBox_preimage_pi, (PiLp.volume_preserving_ofLp _).measure_preimage, volume_pi_pi]
  · simp only [Real.volume_Ico, show L / 2 - -L / 2 = L by ring]
    simp
  · exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet

theorem volume_perBox_lt_top : volume (perBox (d := d) L) < ⊤ := by
  rw [volume_perBox]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

instance : IsFiniteMeasure (volume.restrict (perBox (d := d) L)) where
  measure_univ_lt_top := by rw [Measure.restrict_apply_univ]; exact volume_perBox_lt_top L

theorem real_volume_perBox {L : ℝ} (hL : 0 < L) :
    volume.real (perBox (d := d) L) = L ^ d := by
  rw [measureReal_def, volume_perBox, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le]

theorem continuous_integrableOn_perBox {E : Type*} [NormedAddCommGroup E]
    {f : V d → E} (hf : Continuous f) : IntegrableOn f (perBox L) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closure_perBox L)).mono_set subset_closure

end

/-! ## Compactness -/

namespace IsPer

open scoped Topology

variable {E : Type*} {f g : V d → E}

theorem ext (hL : 0 < L) (hf : IsPer L f) (hg : IsPer L g)
    (he : EqOn f g (perBox L)) : f = g := by
  funext x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  rw [← hf.perShift x k, ← hg.perShift x k]
  exact he hk

theorem range_eq_image (hp : IsPer L f) (hL : 0 < L) {s : Set (V d)} (h : perBox L ⊆ s) :
    range f = f '' s := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  exact ⟨_, h hk, hp.perShift x k⟩

theorem isCompact_range [TopologicalSpace E] (hp : IsPer L f) (hL : 0 < L)
    (hc : Continuous f) : IsCompact (range f) := by
  rw [hp.range_eq_image hL subset_closure]
  exact (isCompact_closure_perBox L).image hc

theorem bddAbove_norm [SeminormedAddGroup E] (hp : IsPer L f) (hL : 0 < L)
    (hc : Continuous f) : BddAbove (range fun x => ‖f x‖) :=
  IsCompact.bddAbove <|
    IsPer.isCompact_range (fun i x => congrArg _ (hp i x)) hL hc.norm

theorem exists_norm_le [SeminormedAddGroup E] (hp : IsPer L f) (hL : 0 < L)
    (hc : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C :=
  let ⟨C, h⟩ := hp.bddAbove_norm hL hc
  ⟨C, fun x => h (mem_range_self x)⟩

theorem uniformContinuous [UniformSpace E] (hp : IsPer L f) (hL : 0 < L)
    (hc : Continuous f) : UniformContinuous f := by
  intro s hs
  obtain ⟨δ, hδ, h⟩ := mem_uniformity_dist.mp
    ((isCompact_closure_perBox L).uniformContinuousAt_of_continuousAt f
      (fun _ _ => hc.continuousAt) hs)
  change (Prod.map f f) ⁻¹' s ∈ uniformity (V d)
  refine mem_uniformity_dist.mpr ⟨δ, hδ, ?_⟩
  intro x y hxy
  change (f x, f y) ∈ s
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  rw [← hp.perShift x k, ← hp.perShift y k]
  exact h ((dist_add_right ..).trans_lt hxy) (subset_closure hk)

end IsPer

/-! ## Distance -/

variable (L)

theorem perDist_le_shift (x y : V d) (k) : perDist L x y ≤ dist (x + perShift L k) y :=
  ciInf_le (by exact ⟨0, forall_mem_range.mpr fun _ => dist_nonneg⟩) k

theorem perDist_le (x y : V d) : perDist L x y ≤ dist x y := by
  simpa using perDist_le_shift L x y 0

theorem perDist_nonneg (x y : V d) : 0 ≤ perDist L x y :=
  le_ciInf fun _ => dist_nonneg

@[simp] theorem perDist_self (x : V d) : perDist L x x = 0 :=
  le_antisymm ((perDist_le L x x).trans_eq (dist_self x)) (perDist_nonneg L x x)

theorem perDist_comm (x y : V d) : perDist L x y = perDist L y x := by
  suffices ∀ x y : V d, perDist L x y ≤ perDist L y x from le_antisymm (this x y) (this y x)
  intro x y
  refine le_ciInf fun k => (perDist_le_shift L x y (-k)).trans_eq ?_
  rw [dist_comm, ← dist_add_right _ _ (perShift L k), perShift_neg, neg_add_cancel_right]

theorem perDist_triangle (x y z : V d) :
    perDist L x z ≤ perDist L x y + perDist L y z := by
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun j => ?_
  rw [sub_le_comm]
  refine le_ciInf fun k => (sub_le_iff_le_add).mpr ?_
  rw [← dist_add_right (x + perShift L k) y (perShift L j)]
  apply le_trans _ (dist_triangle ..)
  rw [add_assoc, ← perShift_add]
  exact perDist_le_shift ..

@[simp] theorem perDist_add_right (x y z : V d) :
    perDist L (x + z) (y + z) = perDist L x y := by
  unfold perDist
  refine iInf_congr fun _ => ?_
  rw [add_right_comm, dist_add_right]

@[simp] theorem perDist_add_left (x y z : V d) :
    perDist L (x + y) (x + z) = perDist L y z := by
  rw [add_comm, add_comm x, perDist_add_right]

@[simp] theorem perDist_shift_left (x y : V d) (k) :
    perDist L (x + perShift L k) y = perDist L x y := by
  unfold perDist
  refine Eq.trans ?_ (Equiv.addLeft k).iInf_comp
  exact iInf_congr fun j => by rw [add_assoc, ← perShift_add]; rfl

@[simp] theorem perDist_shift_right (x y : V d) (k) :
    perDist L x (y + perShift L k) = perDist L x y := by
  rw [perDist_comm, perDist_shift_left, perDist_comm]

theorem isPer_perDist (x : V d) : IsPer L (perDist L x) :=
  isPer_iff.mpr (perDist_shift_right L x)

theorem abs_perDist_sub_perDist_le (x y z : V d) :
    |perDist L x y - perDist L x z| ≤ perDist L y z :=
  abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (by rw [perDist_comm L y]; exact perDist_triangle ..),
    sub_le_iff_le_add'.mpr (perDist_triangle ..)⟩

theorem lipschitzWith_perDist (x : V d) : LipschitzWith 1 (perDist L x) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (abs_perDist_sub_perDist_le L x y z).trans (perDist_le ..)

theorem continuous_perDist (x : V d) : Continuous (perDist L x) :=
  (lipschitzWith_perDist L x).continuous

variable {L}

/-! ## Local comparison with Euclidean distance -/

/-- In a coordinate where we make a nontrivial shift, we cannot stay close
to zero both before and after shifting. -/
theorem le_abs_shift_add_abs (x L : ℝ) {k : ℤ} (hk : k ≠ 0) :
    |L| ≤ |x + L * k| + |x| := by
  have h : 1 ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  calc
    |L| ≤ |L * k| := by rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) h
    _ ≤ _ := by simpa using abs_sub (x + L * k) x

private theorem coord_le (x : ℝ) (hx : |x| ≤ L / 2) (k : ℤ) :
    |x| ≤ |x + L * k| := by
  by_cases hk : k = 0
  · simp [hk]
  linarith only [hx, le_abs_self L, le_abs_shift_add_abs x L hk]

theorem perDist_of_coord {x y : V d} (h : ∀ i, |(x - y) i| ≤ L / 2) :
    perDist L x y = dist x y := by
  refine le_antisymm (perDist_le ..) (le_ciInf fun k => ?_)
  rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (coord_le _ (h i) _) _

theorem perDist_of_sub_mem_perBox {x y : V d} (h : x - y ∈ perBox L) :
    perDist L x y = dist x y :=
  perDist_of_coord (abs_coord_le_of_mem_perBox h)

theorem perDist_of_dist_le {x y : V d} (h : dist x y ≤ L / 2) :
    perDist L x y = dist x y :=
  perDist_of_coord fun i => (PiLp.norm_apply_le (x - y) i).trans ((dist_eq_norm ..).symm.le.trans h)

theorem perDist_zero_of_mem_perBox {x : V d} (h : x ∈ perBox L) :
    perDist L 0 x = ‖x‖ := by
  rw [perDist_comm, perDist_of_sub_mem_perBox (by simpa using h), dist_zero_right]

/-- A closest representative of y relative to x, using the fundamental
box centered at x. -/
theorem exists_perDist_rep (hL : 0 < L) (x y : V d) :
    ∃ k, y + perShift L k - x ∈ perBox L ∧ dist (y + perShift L k) x = perDist L x y := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL (y - x)
  rw [sub_add_eq_add_sub] at hk
  exact ⟨k, hk, by rw [← perDist_of_sub_mem_perBox hk, perDist_shift_left, perDist_comm]⟩

theorem exists_perDist_eq (hL : 0 < L) (x y : V d) :
    ∃ k, perDist L x y = dist (x + perShift L k) y := by
  obtain ⟨k, -, hk⟩ := exists_perDist_rep hL y x
  exact ⟨k, (perDist_comm ..).trans hk.symm⟩

theorem perDist_eq_zero (hL : 0 < L) {x y : V d} :
    perDist L x y = 0 ↔ ∃ k, x + perShift L k = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_perDist_eq hL x y
    exact ⟨k, dist_eq_zero.mp (hk.symm.trans h)⟩
  · rintro ⟨k, rfl⟩
    simp

variable {x z : V d} {r : ℝ}

/-- Test for separation from a center `z` within the period box. -/
theorem le_perDist_of_box (hx : x ∈ perBox L) (hz : r + ‖z‖ ≤ L / 2)
    (h : r ≤ dist x z) : r ≤ perDist L z x := by
  rw [perDist_comm]
  refine le_ciInf fun k => ?_
  by_contra! hlt
  have mem := (dist_triangle _ z 0).trans_lt
    ((add_lt_add_left hlt (dist z 0)).trans_le (by simpa using hz))
  have hL : 0 < L := by linarith only [dist_nonneg.trans_lt mem]
  rw [shift_eq_zero_of_mem_perBox hL hx (ball_subset_perBox L mem), perShift_zero, add_zero] at hlt
  exact h.not_gt hlt

end RectangularTorus

end

end OAI.Analysis.Fourier
