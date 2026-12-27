module
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Small basis

Log house O(1 + log root discriminant) suffices for a set of algebraic
integers spanning the number field over ℚ.

Blichfeldt's count and packing give a span of more than half the
dimension. If the pairwise products failed to span, some nonzero
linear form ℓ would annihilate them all. The span would then lie in
its own orthogonal complement for the nondegenerate pairing
`(x, y) ↦ ℓ (x * y)`, contradicting its dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed

namespace SmallBasis

open MeasureTheory Metric Module
open scoped NNReal ENNReal Pointwise

section Count
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma pack {I : Type} [Fintype I] (x : I → E) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ i, ‖x i‖ ≤ R) (hsep : Pairwise fun i j => 1 ≤ ‖x i - x j‖) :
    (Fintype.card I : ℝ≥0∞) ≤ ENNReal.ofReal ((2*R+1)^finrank ℝ E) := by
  borelize E
  let y i := (2:ℝ) • x i
  let μ : Measure E := Measure.addHaar
  have h : (⋃ i, ball (y i) 1) ⊆ ball (0:E) (2*R+1) :=
    Set.iUnion_subset fun i => ball_subset_ball' (by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hs i])
  have hd : Pairwise fun i j => Disjoint (ball (y i) 1) (ball (y j) 1) := by
    intro i j hij
    apply ball_disjoint_ball
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hsep hij]
  have e := measure_mono (μ := μ) h
  rw [measure_iUnion hd (fun i => measurableSet_ball), μ.addHaar_ball_of_pos 0 (by positivity),
    tsum_fintype] at e
  simp only [μ.addHaar_ball_of_pos (y _) zero_lt_one, one_pow, ENNReal.ofReal_one, one_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne).mp e

lemma ball_count [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {L : AddSubgroup E} [Countable L]
    {s : Set E} (fund : IsAddFundamentalDomain L s μ)
    (hsep : ∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖)
    {R : ℝ} (hR : 0 ≤ R) (V : Submodule ℝ E)
    (hV : ∀ x ∈ L, ‖x‖ ≤ 2*R → x ∈ V) :
    μ (ball 0 R) ≤ ENNReal.ofReal ((2*(2*R)+1)^finrank ℝ V) * μ s := by
  classical
  rw [fund.measure_eq_tsum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  have h (x : L) : μ ((x +ᵥ ball (0:E) R) ∩ s) =
      ∫⁻ y in s, (ball (x:E) R).indicator 1 y ∂μ := by
    rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
      ← vadd_ball_zero R (x:E)]
    rfl
  simp_rw [h]
  rw [← lintegral_finsetSum t (fun _ _ => measurable_one.indicator measurableSet_ball),
    ← setLIntegral_const]
  refine lintegral_mono fun y => ?_
  simp only [Set.indicator, Pi.one_apply, Finset.sum_boole]
  set u := t.filter (fun x : L => y ∈ ball (x:E) R)
  rcases u.eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have hs (x : u) : ‖(x.val:E) - a‖ ≤ 2*R := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_left ..).trans (add_le_add
      (Finset.mem_filter.mp x.property).2.le (Finset.mem_filter.mp ha).2.le)
  let f (x : u) : V := ⟨_, hV _ (L.sub_mem x.val.property a.property) (hs x)⟩
  rw [← Fintype.card_coe]
  refine pack f (by positivity) hs fun x z hne => ?_
  change 1 ≤ ‖((x.val:E)-a) - ((z.val:E)-a)‖
  rw [sub_sub_sub_cancel_right]
  exact hsep _ (L.sub_mem x.val.property z.val.property)
    (sub_ne_zero.mpr fun e => hne (Subtype.ext (Subtype.ext e)))

end Count

open NumberField mixedEmbedding

variable {K : Type} [Field K] [NumberField K]

open scoped Classical
lemma ball_eq (R : ℝ≥0) (hR : 0 < (R:ℝ)) :
    ball 0 R = convexBodyLT K (fun _ => R) := by
  ext x
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hR,
    convexBodyLT, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left]

lemma abs_le_norm (x : K) (w : InfinitePlace K) :
    w x ≤ ‖mixedEmbedding K x‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun R h => ?_
  have p := lt_of_le_of_lt (norm_nonneg _) h
  have e : mixedEmbedding K x ∈ ball (0 : mixedSpace K) (⟨R,p.le⟩ : ℝ≥0) :=
    mem_ball_zero_iff.mpr h
  erw [ball_eq (K:=K) ⟨R,p.le⟩ p, convexBodyLT_mem] at e
  exact (e w).le

lemma sep : ∀ x ∈ mixedEmbedding.integerLattice K, x ≠ 0 → 1 ≤ ‖x‖ := by
  rintro _ ⟨x,rfl⟩ h
  have hx : x ≠ 0 := fun e => h (by rw [e,map_zero])
  change 1 ≤ ‖mixedEmbedding K (x:K)‖
  by_contra! f
  have g (w : InfinitePlace K) := (abs_le_norm (x:K) w).trans_lt f
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (g w).not_ge (InfinitePlace.one_le_of_lt_one hx fun _ _ => g _)

lemma one_le_discr : (1:ℝ) ≤ |(discr K : ℝ)| := by
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

lemma covol_le :
    volume (ZSpan.fundamentalDomain (latticeBasis K)) ≤ ENNReal.ofReal |(discr K:ℝ)| := by
  rw [volume_fundamentalDomain_latticeBasis]
  refine (le_trans (mul_le_of_le_one_left' (pow_le_one' (by simp) _)) ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, le_self_pow₀ one_le_discr (by decide)⟩

lemma volume_lower (f : InfinitePlace K → ℝ≥0) :
    ENNReal.ofReal (∏ w, (f w : ℝ) ^ w.mult) ≤ volume (convexBodyLT K f) := by
  rw [convexBodyLT_volume]
  refine le_trans ?_ (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K))
  rw [ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
  simp [ENNReal.ofReal_pow]

def box (R : ℝ) : Set K :=
  {x | IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w x ≤ R}

lemma dimension_estimate (R : ℝ) (hR : 1 ≤ R) (U : Submodule ℚ K)
    (hu : box (2*R) ⊆ (U : Set K)) :
    R^(Module.finrank ℚ K) ≤ (5*R)^Module.finrank ℚ U * |(discr K:ℝ)| := by
  have rp : 0 < R := zero_lt_one.trans_le hR
  let b := Module.finBasis ℚ U
  let e := ((mixedEmbedding K).toRatAlgHom.toLinearMap).comp U.subtype
  let V := Submodule.span ℝ (Set.range fun i => e (b i))
  have hv : Module.finrank ℝ V ≤ Module.finrank ℚ U :=
    (finrank_range_le_card _).trans_eq (Fintype.card_fin _)
  have mem (x : U) : e x ∈ V := by
    rw [← b.sum_repr x, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact (V.restrictScalars ℚ).smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  let L := (mixedEmbedding.integerLattice K).toAddSubgroup
  have sub (x) (hx : x ∈ L) (h : ‖x‖ ≤ 2*R) : x ∈ V := by
    obtain ⟨z,rfl⟩ := hx
    exact mem ⟨z,hu ⟨z.property,fun w => (abs_le_norm (z:K) w).trans h⟩⟩
  have : Countable L := inferInstanceAs (Countable (mixedEmbedding.integerLattice K))
  have g := ball_count (L := L) (fundamentalDomain_integerLattice K) sep rp.le V sub
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity)]
  have h := volume_lower (K:=K) (fun _ => ⟨R,rp.le⟩)
  erw [← ball_eq (K:=K) ⟨R,rp.le⟩ rp] at h
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h
  refine h.trans (g.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) covol_le))
  exact (pow_le_pow_left₀ (by positivity) (show _ ≤ 5*R by linarith) _).trans
    (pow_le_pow_right₀ (by linarith) hv)

lemma mul_top (U : Submodule ℚ K) (h : Module.finrank ℚ K < 2 * Module.finrank ℚ U) :
    U * U = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro f hf
  let g : U →ₗ[ℚ] Module.Dual ℚ K :=
    (LinearMap.llcomp ℚ K K ℚ f).comp ((LinearMap.mul ℚ K).comp U.subtype)
  let l := g.codRestrict U.dualAnnihilator fun x =>
    (Submodule.mem_dualAnnihilator _).mpr fun y hy =>
      (Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.mul_mem_mul x.property hy)
  have hn : ¬Function.Injective l := by
    intro hi
    have := LinearMap.finrank_le_finrank_of_injective hi
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x, hx, hne⟩ := hn
  have xn : (x:K) ≠ 0 := fun h => hne (Subtype.ext h)
  apply show f = 0 from LinearMap.ext fun y => ?_
  have eq : f (x * ((x:K)⁻¹ * y)) = 0 :=
    LinearMap.congr_fun (congrArg Subtype.val hx) _
  simpa [xn] using eq

lemma span_box {H : ℝ} (hH : 12 * (1 + Real.log |(discr K:ℝ)| / Module.finrank ℚ K) ≤ H) :
    Submodule.span ℚ (box (Real.exp H) : Set K) = ⊤ := by
  let n := (Module.finrank ℚ K : ℝ)
  have np : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  have pos := lt_of_lt_of_le zero_lt_one (one_le_discr (K:=K))
  set d := Real.log |(discr K:ℝ)| / n
  change 12 * (1 + d) ≤ H at hH
  have d0 : 0 ≤ d := div_nonneg (Real.log_nonneg one_le_discr) np.le
  have nd : Real.log |(discr K:ℝ)| = n*d := (mul_div_cancel₀ _ np.ne').symm
  let R := Real.exp (5*(1+d))
  have rp : 0 < R := Real.exp_pos _
  have r1 : 1 ≤ R := Real.one_le_exp_iff.mpr (by linarith)
  let U := Submodule.span ℚ (box (2*R) : Set K)
  have large : Module.finrank ℚ K < 2 * Module.finrank ℚ U := by
    by_contra! e
    have g := Real.log_le_log (pow_pos rp _) (dimension_estimate R r1 U Submodule.subset_span)
    rw [Real.log_mul (pow_pos (by positivity) _).ne' pos.ne', Real.log_pow, Real.log_pow, nd,
      Real.log_mul (by norm_num) rp.ne', Real.log_exp] at g
    have b : (2:ℝ) * Module.finrank ℚ U ≤ n := by unfold n; exact_mod_cast e
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  replace large := mul_top U large
  unfold U at large
  rw [Submodule.span_mul_span] at large
  rw [eq_top_iff, ← large]
  apply Submodule.span_mono
  rintro _ ⟨x,⟨hx,hw⟩,y,⟨hy,hv⟩,rfl⟩
  refine ⟨hx.mul hy,fun w => ?_⟩
  rw [map_mul]
  refine (mul_le_mul (hw w) (hv w) (apply_nonneg _ _) (by positivity)).trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) rp.ne', Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

open scoped nonZeroDivisors

/-- Minkowski with a loose budget (discriminant not square root). -/
lemma ideal_element {J : FractionalIdeal (𝓞 K)⁰ K} (hJ : J ≠ 0)
    (b : InfinitePlace K → ℝ)
    (h : Real.log (FractionalIdeal.absNorm J) + Real.log |(discr K:ℝ)| + Module.finrank ℚ K <
      ∑ w, w.mult * b w) :
    ∃ x ∈ J, x ≠ (0:K) ∧ ∀ w, w x < Real.exp (b w) := by
  let f : InfinitePlace K → ℝ≥0 := fun w => ⟨Real.exp (b w), (Real.exp_pos _).le⟩
  apply exists_ne_zero_mem_ideal_lt K (f := f) (Units.mk0 J hJ)
  refine lt_of_lt_of_le ?_ (volume_lower f)
  rw [minkowskiBound, mixedEmbedding.finrank,
    volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_mk0]
  have pj : 0 < (FractionalIdeal.absNorm J : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg J).lt_of_ne'
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hJ)
  have pd : 0 < |(discr K:ℝ)| := zero_lt_one.trans_le one_le_discr
  change _ < ENNReal.ofReal (∏ w, Real.exp (b w) ^ w.mult)
  simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
  have eh := Real.exp_lt_exp.mpr h
  rw [Real.exp_add, Real.exp_add, Real.exp_log pj, Real.exp_log pd] at eh
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr eh)
  rw [ENNReal.ofReal_mul (mul_nonneg pj.le pd.le), ENNReal.ofReal_mul pj.le]
  refine mul_le_mul' (mul_le_mul' le_rfl covol_le) ?_
  rw [← mul_one (Module.finrank ℚ K : ℝ), Real.exp_nat_mul, ENNReal.ofReal_pow (by positivity)]
  apply pow_le_pow_left'
  simpa using ENNReal.ofReal_le_ofReal (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])

lemma tuple_scalar {ι : Type} [Finite ι] {x : ι → 𝓞 K} (hx : x ≠ 0)
    (d : ℕ) (b : InfinitePlace K → ℝ)
    (h : d * (∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (x i))) +
        Real.log |(discr K:ℝ)| + Module.finrank ℚ K <
      ∑ w, w.mult * b w) :
    ∃ a : K, a ≠ 0 ∧ (∀ i, IsIntegral ℤ (a * (x i : K)^d)) ∧
      ∀ w, w a < Real.exp (b w) := by
  obtain ⟨k,hk : x _ ≠ 0⟩ := Function.ne_iff.mp hx
  have hp (v : FinitePlace K) : 0 < ⨆ i, v (x i) :=
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr (by simpa)) (le_ciSup_of_le (Set.finite_range _).bddAbove k le_rfl)
  rw [← Real.log_finprod hp] at h
  let I := Ideal.span (Set.range x)
  let J : FractionalIdeal (𝓞 K)⁰ K := I
  have hj : J ≠ 0 := by
    rw [FractionalIdeal.coeIdeal_ne_zero]
    intro e
    have : x k ∈ I := Ideal.subset_span (Set.mem_range_self k)
    rw [e] at this
    exact hk this
  have e : (FractionalIdeal.absNorm ((J^d)⁻¹):ℝ) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ^ d := by
    rw [map_inv₀, map_pow, FractionalIdeal.coeIdeal_absNorm, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_natCast, ← inv_pow,
      inv_eq_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hx)]
  obtain ⟨a,ha,hn,hw⟩ := ideal_element (inv_ne_zero (pow_ne_zero d hj)) b
    (by rw [e, Real.log_pow]; exact h)
  refine ⟨a,hn,fun i => ?_,hw⟩
  have hm : (x i : K)^d ∈ J^d := by
    rw [← FractionalIdeal.coeIdeal_pow, FractionalIdeal.mem_coeIdeal]
    exact ⟨(x i)^d,Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) d,map_pow ..⟩
  have m := FractionalIdeal.mul_mem_mul ha hm
  rw [inv_mul_cancel₀ (pow_ne_zero d hj), FractionalIdeal.mem_one_iff] at m
  obtain ⟨z,ez⟩ := m
  rw [← ez]
  exact z.property

end SmallBasis
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed
