module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Nearly orthogonal families in nonarchimedean normed modules

For a finite linear combination, the ultrametric triangle inequality and
`IsBoundedSMul` bound its norm above by the maximum of `‖a i‖ * ‖v i‖`.
A nearly orthogonal family satisfies the reverse inequality up to a factor
`C ≥ 1`. In a normed space such a family of nonzero vectors is linearly
independent. For an orthonormal family the norm equals the largest coefficient norm.
-/

@[expose] public section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open IsUltrametricDist Module
open scoped NNReal

/-- A family for which weighted sup norm and actual norm agree within a factor `C ≥ 1`. -/
structure NearOrthogonal (R : Type*) [SeminormedRing R]
    {E : Type*} [SeminormedAddCommGroup E] [Module R E] {ι : Type*}
    (C : ℝ) (v : ι → E) : Prop where
  one_le : 1 ≤ C
  bound (s : Finset ι) (a : ι → R) (i : ι) (hi : i ∈ s) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j ∈ s, a j • v j‖

namespace NearOrthogonal

section Basic

variable {R E F ι κ : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {C D : ℝ} {v : ι → E}

lemma pos (hv : NearOrthogonal R C v) : 0 < C :=
  lt_of_lt_of_le zero_lt_one hv.one_le

lemma nonneg (hv : NearOrthogonal R C v) : 0 ≤ C := hv.pos.le

lemma mono (hv : NearOrthogonal R C v) (h : C ≤ D) : NearOrthogonal R D v :=
  ⟨hv.one_le.trans h, fun _ _ _ hi => (hv.bound _ _ _ hi).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

/-- Reindexing or restriction to a subfamily. -/
lemma comp (hv : NearOrthogonal R C v) (f : κ → ι) (hf : Function.Injective f) :
    NearOrthogonal R C (fun i => v (f i)) := by
  classical
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  have := hv.bound (s.image f) (Function.extend f a 0) (f i) (Finset.mem_image_of_mem f hi)
  rw [Finset.sum_image hf.injOn] at this
  simpa only [hf.extend_apply] using this

lemma reindex {b : Basis ι R E} (hb : NearOrthogonal R C b) (e : ι ≃ κ) :
    NearOrthogonal R C (b.reindex e) := by
  rw [show ⇑(b.reindex e) = _ from funext (b.reindex_apply e)]
  exact hb.comp _ e.symm.injective

lemma isEmpty [IsEmpty ι] (h : 1 ≤ C) : NearOrthogonal R C v :=
  ⟨h, fun _ _ i => isEmptyElim i⟩

lemma bound_finsupp (hv : NearOrthogonal R C v) (a : ι →₀ R) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖Finsupp.linearCombination R v a‖ := by
  by_cases hi : a i = 0
  · rw [hi, norm_zero, zero_mul]
    exact mul_nonneg hv.nonneg (norm_nonneg _)
  rw [Finsupp.linearCombination_apply]
  exact hv.bound _ _ _ (Finsupp.mem_support_iff.mpr hi)

lemma of_finsupp (hC : 1 ≤ C) (h : ∀ (a : ι →₀ R) (i : ι),
    ‖a i‖ * ‖v i‖ ≤ C * ‖Finsupp.linearCombination R v a‖) : NearOrthogonal R C v := by
  refine ⟨hC, fun s a i hi => ?_⟩
  let b := Finsupp.indicator s (fun j _ => a j)
  have hs : b ∈ Finsupp.supported R R (s : Set ι) :=
    (Finsupp.mem_supported _ _).mpr (Finsupp.support_indicator_subset _ _)
  have hba (j : ι) (hj : j ∈ s) : b j = a j := Finsupp.indicator_of_mem hj _
  have hb : Finsupp.linearCombination R v b = ∑ j ∈ s, a j • v j := by
    rw [Finsupp.linearCombination_apply_of_mem_supported R hs]
    exact Finset.sum_congr rfl (fun j hj => by rw [hba j hj])
  simpa only [hb, hba i hi] using h b i

lemma bound_univ [Fintype ι] (hv : NearOrthogonal R C v) (a : ι → R) (i : ι) :
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖ :=
  hv.bound _ _ _ (Finset.mem_univ _)

lemma of_univ [Fintype ι] (hC : 1 ≤ C) (h : ∀ (a : ι → R) (i : ι),
    ‖a i‖ * ‖v i‖ ≤ C * ‖∑ j, a j • v j‖) : NearOrthogonal R C v := by
  refine of_finsupp hC fun a i => ?_
  rw [Finsupp.linearCombination_apply_of_mem_supported R (s := Finset.univ)]
  · exact h _ _
  · simp

/-- Basis coefficients are bounded on the weighted scale. -/
lemma bound_repr {b : Basis ι R E} (hb : NearOrthogonal R C b) (x : E) (i : ι) :
    ‖b.repr x i‖ * ‖b i‖ ≤ C * ‖x‖ := by
  simpa only [b.linearCombination_repr] using hb.bound_finsupp (b.repr x) i

lemma of_repr {b : Basis ι R E} (hC : 1 ≤ C) (h : ∀ (x : E) (i : ι),
    ‖b.repr x i‖ * ‖b i‖ ≤ C * ‖x‖) : NearOrthogonal R C b := by
  refine of_finsupp hC fun a i => ?_
  simpa only [b.repr_linearCombination] using h (Finsupp.linearCombination R b a) i

lemma map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (hv : NearOrthogonal R C v) (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    NearOrthogonal R C (fun i => f (v i)) := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  simp only [← map_smul, ← map_sum, hf]
  exact hv.bound s a i hi

lemma of_map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖)
    (h : NearOrthogonal R C (fun i => f (v i))) :
    NearOrthogonal R C v := by
  refine ⟨h.one_le, fun s a i hi => ?_⟩
  simpa only [← map_smul, ← map_sum, hf] using h.bound s a i hi

lemma subsingleton [NormSMulClass R E] [Subsingleton ι] :
    NearOrthogonal R 1 v := by
  refine ⟨le_rfl, fun s a i hi => ?_⟩
  have hs : s = {i} := Finset.ext fun j => by
    obtain rfl := Subsingleton.elim i j
    simp [hi]
  rw [hs, Finset.sum_singleton, norm_smul, one_mul]

end Basic

lemma linearIndependent {R E ι : Type*} [NormedRing R] [SeminormedAddCommGroup E]
    [Module R E] {C : ℝ} {v : ι → E}
    (hv : NearOrthogonal R C v) (h : ∀ i, 0 < ‖v i‖) : LinearIndependent R v := by
  rw [linearIndependent_iff]
  intro a ha
  ext i
  rw [Finsupp.zero_apply]
  by_contra hi
  have hi' : 0 < ‖a i‖ * ‖v i‖ := mul_pos (norm_pos_iff.mpr hi) (h i)
  apply hi'.not_ge
  simpa only [ha, norm_zero, mul_zero] using hv.bound_finsupp a i

section Estimates

variable {R E F ι : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {C : ℝ} {v : ι → E}

/-- Mapping a nearly orthogonal tuple to a tuple with controlled norms. -/
lemma norm_sum_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {w : ι → F} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖)
    (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • w i‖ ≤ d * C * ‖∑ i ∈ s, a i • v i‖ := by
  refine norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg hd hv.nonneg) (norm_nonneg _)) fun i hi => ?_
  calc
    _ ≤ ‖a i‖ * ‖w i‖ := norm_smul_le _ _
    _ ≤ ‖a i‖ * (d * ‖v i‖) := mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv.bound _ _ _ hi) hd

lemma norm_linearCombination_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {w : ι → F} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hw : ∀ i, ‖w i‖ ≤ d * ‖v i‖)
    (a : ι →₀ R) :
    ‖Finsupp.linearCombination R w a‖ ≤ d * C * ‖Finsupp.linearCombination R v a‖ := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact hv.norm_sum_le hd hw _ _

/-- To bound a linear map it suffices to bound it on a nearly orthogonal basis. -/
lemma norm_map_le [IsUltrametricDist F] [IsBoundedSMul R F]
    {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    {b : Basis ι R E} {d : ℝ} (hb : NearOrthogonal R C b)
    (f : G) (hd : 0 ≤ d) (hf : ∀ i, ‖f (b i)‖ ≤ d * ‖b i‖) (x : E) :
    ‖f x‖ ≤ d * C * ‖x‖ := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul]
  exact hb.norm_sum_le hd hf _ _

variable [IsUltrametricDist E] [IsBoundedSMul R E]

lemma norm_sum_eq_of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖)
    (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • w i‖ = ‖∑ i ∈ s, a i • v i‖ := by
  by_contra hne
  have hpos : 0 < max ‖∑ i ∈ s, a i • w i‖ ‖∑ i ∈ s, a i • v i‖ :=
    (lt_or_gt_of_ne hne).elim
      (fun h => ((norm_nonneg _).trans_lt h).trans_le (le_max_right _ _))
      (fun h => ((norm_nonneg _).trans_lt h).trans_le (le_max_left _ _))
  have h := hv.norm_sum_le (w := fun i => w i - v i) hd hw s a
  simp only [smul_sub, Finset.sum_sub_distrib] at h
  rw [sub_eq_add_neg] at h
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hne), norm_neg] at h
  exact (mul_lt_of_lt_one_left hpos hsmall).not_ge (h.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg hd hv.nonneg)))

lemma norm_eq_of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖)
    (i : ι) : ‖w i‖ = ‖v i‖ := by
  simpa only [Finset.sum_singleton, one_smul] using hv.norm_sum_eq_of_near hd hsmall hw {i}
    (fun _ => 1)

/-- A small perturbation preserves near orthogonality. -/
lemma of_near {w : ι → E} {d : ℝ} (hv : NearOrthogonal R C v)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hw : ∀ i, ‖w i - v i‖ ≤ d * ‖v i‖) :
    NearOrthogonal R C w := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  rw [hv.norm_eq_of_near hd hsmall hw, hv.norm_sum_eq_of_near hd hsmall hw]
  exact hv.bound _ _ _ hi

lemma norm_sum_le_iff (hv : NearOrthogonal R 1 v) (s : Finset ι) (a : ι → R)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∑ i ∈ s, a i • v i‖ ≤ r ↔ ∀ i ∈ s, ‖a i‖ * ‖v i‖ ≤ r := by
  constructor
  · intro h i hi
    exact (hv.bound _ _ _ hi).trans ((one_mul _).le.trans h)
  · intro h
    exact norm_sum_le_of_forall_le_of_nonneg hr fun i hi =>
      (norm_smul_le _ _).trans (h i hi)

lemma norm_sum_eq (hv : NearOrthogonal R 1 v) (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • v i‖ =
    ↑(s.sup fun i => ‖a i‖₊ * ‖v i‖₊) := by
  apply le_antisymm
  · rw [hv.norm_sum_le_iff _ _ (NNReal.coe_nonneg _)]
    intro i hi
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ‖a i‖₊ * ‖v i‖₊) hi)
  · change _ ≤ ‖∑ i ∈ s, a i • v i‖₊
    rw [Finset.sup_le_iff]
    intro i hi
    exact NNReal.coe_le_coe.mp ((hv.bound _ _ _ hi).trans (one_mul _).le)

lemma norm_le_iff {b : Basis ι R E} (hb : NearOrthogonal R 1 b) (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖b.repr x i‖ * ‖b i‖ ≤ r := by
  constructor
  · intro h i
    exact (hb.bound_repr _ _).trans ((one_mul _).le.trans h)
  · intro h
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
        hb.norm_sum_le_iff _ _ hr]
    exact fun i _ => h i

end Estimates

lemma smul {R E ι : Type*} [SeminormedRing R] [SeminormedAddCommGroup E]
    [Module R E] [IsBoundedSMul R E] [NormMulClass R]
    {C : ℝ} {v : ι → E} (hv : NearOrthogonal R C v) (w : ι → R) :
    NearOrthogonal R C (fun i => w i • v i) := by
  refine ⟨hv.one_le, fun s a i hi => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← norm_mul]
  simp only [← smul_assoc, smul_eq_mul]
  exact hv.bound s (fun j => a j * w j) i hi

end NearOrthogonal

/-- Unit-norm orthogonal family. -/
structure OrthonormalFamily (R : Type*) [SeminormedRing R]
    {E : Type*} [SeminormedAddCommGroup E] [Module R E] {ι : Type*}
    (v : ι → E) : Prop extends NearOrthogonal R 1 v where
  norm_eq_one (i : ι) : ‖v i‖ = 1

namespace OrthonormalFamily

section Basic

variable {R E F ι κ : Type*} [SeminormedRing R]
  [SeminormedAddCommGroup E] [Module R E]
  [SeminormedAddCommGroup F] [Module R F]
  {v : ι → E}

lemma comp (hv : OrthonormalFamily R v) (f : κ → ι) (hf : Function.Injective f) :
    OrthonormalFamily R (fun i => v (f i)) :=
  ⟨hv.toNearOrthogonal.comp f hf, fun _ => hv.norm_eq_one _⟩

lemma reindex {b : Basis ι R E} (hb : OrthonormalFamily R b) (e : ι ≃ κ) :
    OrthonormalFamily R (b.reindex e) := by
  rw [show ⇑(b.reindex e) = _ from funext (b.reindex_apply e)]
  exact hb.comp _ e.symm.injective

lemma map {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    (hv : OrthonormalFamily R v) (f : G) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    OrthonormalFamily R (fun i => f (v i)) :=
  ⟨hv.toNearOrthogonal.map f hf, fun _ => (hf _).trans (hv.norm_eq_one _)⟩

lemma coeff_le (hv : OrthonormalFamily R v) (s : Finset ι)
    (a : ι → R) (i : ι) (hi : i ∈ s) :
    ‖a i‖ ≤ ‖∑ j ∈ s, a j • v j‖ := by
  simpa only [hv.norm_eq_one, mul_one, one_mul] using hv.bound s a i hi

lemma of_coeff_le (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ∀ (s : Finset ι) (a : ι → R) (i : ι), i ∈ s → ‖a i‖ ≤ ‖∑ j ∈ s, a j • v j‖)
    (h1 : 1 ≤ ‖(1 : R)‖) : OrthonormalFamily R v := by
  have hu (i : ι) : ‖v i‖ = 1 := by
    refine le_antisymm (hv i) (h1.trans ?_)
    simpa only [Finset.sum_singleton, one_smul] using h {i} (fun _ => 1) i (by simp)
  refine ⟨⟨le_rfl, fun s a i hi => ?_⟩, hu⟩
  rw [hu, mul_one, one_mul]
  exact h s a i hi

lemma coeff_le_univ [Fintype ι] (hv : OrthonormalFamily R v)
    (a : ι → R) (i : ι) :
    ‖a i‖ ≤ ‖∑ j, a j • v j‖ :=
  hv.coeff_le _ _ _ (Finset.mem_univ _)

lemma repr_le {b : Basis ι R E} (hb : OrthonormalFamily R b) (x : E) (i : ι) :
    ‖b.repr x i‖ ≤ ‖x‖ := by
  simpa only [hb.norm_eq_one, mul_one, one_mul] using hb.bound_repr x i

variable [IsUltrametricDist E] [IsBoundedSMul R E]

lemma norm_sum_le_iff (hv : OrthonormalFamily R v) (s : Finset ι) (a : ι → R)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖∑ i ∈ s, a i • v i‖ ≤ r ↔ ∀ i ∈ s, ‖a i‖ ≤ r := by
  simpa only [hv.norm_eq_one, mul_one] using hv.toNearOrthogonal.norm_sum_le_iff s a hr

lemma norm_sum_eq (hv : OrthonormalFamily R v) (s : Finset ι) (a : ι → R) :
    ‖∑ i ∈ s, a i • v i‖ = ↑(s.sup fun i => ‖a i‖₊) := by
  have h (i : ι) : ‖v i‖₊ = 1 := NNReal.eq (hv.norm_eq_one i)
  simpa only [h, mul_one] using hv.toNearOrthogonal.norm_sum_eq s a

lemma norm_le_iff {b : Basis ι R E} (hb : OrthonormalFamily R b) (x : E)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖b.repr x i‖ ≤ r := by
  simpa only [hb.norm_eq_one, mul_one] using hb.toNearOrthogonal.norm_le_iff x hr

lemma of_near {w : ι → E} (hv : OrthonormalFamily R v)
    (hw : ∀ i, ‖w i - v i‖ < 1) :
    OrthonormalFamily R w := by
  have he (i : ι) : ‖w i‖ = 1 := by
    have hi : ‖w i - v i‖ < ‖v i‖ := (hw i).trans_eq (hv.norm_eq_one i).symm
    rw [← sub_add_cancel (w i) (v i), norm_add_eq_max_of_norm_ne_norm hi.ne,
        max_eq_right hi.le, hv.norm_eq_one]
  refine ⟨⟨le_rfl, fun s a i hi => ?_⟩, he⟩
  rw [he, mul_one, one_mul]
  by_cases hp : 0 < ‖∑ j ∈ s, a j • v j‖
  · have he' : ‖∑ j ∈ s, a j • w j - ∑ j ∈ s, a j • v j‖ <
        ‖∑ j ∈ s, a j • v j‖ := by
      simp only [← Finset.sum_sub_distrib, ← smul_sub]
      obtain ⟨j, hj, hj'⟩ := exists_norm_finsetSum_le_of_nonempty (t := s) ⟨_, hi⟩
        (fun j => a j • (w j - v j))
      exact (((hj'.trans (norm_smul_le _ _)).trans
        (mul_le_mul_of_nonneg_right (hv.coeff_le _ _ _ hj) (norm_nonneg _))).trans_lt
          (mul_lt_of_lt_one_right hp (hw j)))
    have hh := norm_add_eq_max_of_norm_ne_norm he'.ne
    rw [sub_add_cancel, max_eq_right he'.le] at hh
    rw [hh]
    exact hv.coeff_le _ _ _ hi
  · exact ((hv.coeff_le _ _ _ hi).trans (not_lt.mp hp)).trans (norm_nonneg _)

end Basic

lemma linearIndependent {R E ι : Type*} [NormedRing R] [SeminormedAddCommGroup E]
    [Module R E] {v : ι → E} (hv : OrthonormalFamily R v) : LinearIndependent R v :=
  hv.toNearOrthogonal.linearIndependent fun i => by rw [hv.norm_eq_one i]; exact zero_lt_one

lemma norm_map_le {R E F ι : Type*} [SeminormedRing R]
    [SeminormedAddCommGroup E] [Module R E]
    [SeminormedAddCommGroup F] [Module R F] [IsUltrametricDist F] [IsBoundedSMul R F]
    {G : Type*} [FunLike G E F] [LinearMapClass G R E F]
    {b : Basis ι R E} {d : ℝ} (hb : OrthonormalFamily R b)
    (f : G) (hd : 0 ≤ d) (hf : ∀ i, ‖f (b i)‖ ≤ d) (x : E) :
    ‖f x‖ ≤ d * ‖x‖ := by
  simpa only [mul_one] using hb.toNearOrthogonal.norm_map_le f hd
    (fun i => by rw [hb.norm_eq_one, mul_one]; exact hf i) x

end OrthonormalFamily

end OAI.Analysis.Nonarchimedean.NormedSpace
