module

public import OAI.NumberTheory.Langlands.MGL.Swap
public import OAI.NumberTheory.Langlands.LocalIwasawa
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Bounding Iwasawa factors at the crossing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open MGL Matrix
open scoped Matrix.Norms.Elementwise

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {a b n : ℕ}


lemma ultra_mul_le (A : Matrix (Fin a) (Fin b) K) (B : Matrix (Fin b) (Fin n) K) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k _
  rw [norm_mul]
  exact mul_le_mul (norm_entry_le_entrywise_sup_norm A)
    (norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)

lemma det_bound (A : MGL a K) (h : ‖A⁻¹.val‖ ≤ 1) :
    max 1 ‖A.val‖ ≤ ‖(MGL.det A).val‖ := by
  let B := A⁻¹.val
  let t : Matrix (Fin a) (Fin a) (integers K) :=
    .of fun i j => ⟨B i j, (Matrix.norm_le_iff zero_le_one).mp h i j⟩
  let f := (integers K).subtype
  have e : f.mapMatrix t = B := rfl
  have E : Matrix.det B = ((MGL.det A).val)⁻¹ := by
    change (MGL.det A⁻¹).val = _
    rw [map_inv, Units.val_inv_eq_inv_val]
  have pos : 0 < ‖(MGL.det A).val‖ := norm_pos_iff.mpr (Units.ne_zero _)
  apply max_le
  · have ht : ‖f (Matrix.det t)‖ ≤ 1 := (Matrix.det t).prop
    rw [f.map_det, e, E, norm_inv, inv_le_one₀ pos] at ht
    exact ht
  · have ht : ‖f.mapMatrix t.adjugate‖ ≤ 1 :=
      (Matrix.norm_le_iff zero_le_one).mpr fun i j => (t.adjugate i j).prop
    have u : B * A.val = 1 := Units.inv_mul A
    have ad : B.adjugate = Matrix.det B • A.val := by
      rw [← mul_one B.adjugate, ← u, ← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc,
        one_mul]
    rw [f.map_adjugate, e, ad, E, norm_smul, norm_inv, inv_mul_le_iff₀ pos, mul_one] at ht
    exact ht

lemma cat_singleL {R : Type} [Zero R] (h : a+b=n) (i : Fin a) (x : R) :
    cat h (Pi.single i x) 0 = Pi.single (catL h i) x := by
  refine cat_ext h (fun j => ?_) (fun j => ?_)
  · rw [cat_left]
    simp only [Pi.single_apply, ← catIdx_inl, Equiv.apply_eq_iff_eq, Sum.inl.injEq]
  · rw [cat_right]
    simp only [Pi.single_apply, ← catIdx_inl, ← catIdx_inr, Equiv.apply_eq_iff_eq,
      reduceCtorEq, ↓reduceIte, Pi.zero_apply]

lemma cat_singleR {R : Type} [Zero R] (h : a+b=n) (i : Fin b) (x : R) :
    cat h 0 (Pi.single i x) = Pi.single (catR h i) x := by
  refine cat_ext h (fun j => ?_) (fun j => ?_)
  · rw [cat_left]
    simp only [Pi.single_apply, ← catIdx_inl, ← catIdx_inr, Equiv.apply_eq_iff_eq,
      reduceCtorEq, ↓reduceIte, Pi.zero_apply]
  · rw [cat_right]
    simp only [Pi.single_apply, ← catIdx_inr, Equiv.apply_eq_iff_eq, Sum.inr.injEq]

private lemma core (h : a+b=n) (h' : b+a=n) (Y : Matrix (Fin a) (Fin b) K)
    (A : MGL a K) (B : MGL b K) (Z : Matrix (Fin b) (Fin a) K)
    (k : MGL n K) (hk : k ∈ maxK n K)
    (he : swap₂ a b h * rad₂ a b h Y =
      rad₂ b a h' Z * block₂ b a h' (B,A) * k) :
    ‖A⁻¹.val‖ ≤ 1 ∧ ‖B.val‖ ≤ 1 ∧ max 1 ‖Y‖ ≤ ‖(MGL.det A).val‖ := by
  have act x y u v (e : k.val *ᵥ cat h x y = cat h' u v) :
      cat h' y (x + Y *ᵥ y) =
      cat h' (B.val *ᵥ u + Z *ᵥ (A.val *ᵥ v)) (A.val *ᵥ v) := by
    replace he := congrArg (fun g => g.val *ᵥ cat h x y) he
    simpa only [Units.val_mul, ← mulVec_mulVec, rad₂_mulVec_cat, swap₂_mulVec_cat,
      e, block₂_mulVec_cat] using he
  have bot x y i : (A⁻¹.val *ᵥ (x + Y *ᵥ y)) i =
      (k.val *ᵥ cat h x y) (catR h' i) := by
    obtain ⟨u,v,e⟩ := cat_surj h' (k.val *ᵥ cat h x y)
    have eq : x + Y *ᵥ y = A.val *ᵥ v := by
      funext j
      simpa only [cat_right] using congrFun (act x y u v e) (catR h' j)
    rw [e, cat_right, eq, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mulVec]
  have hA : ‖A⁻¹.val‖ ≤ 1 := by
    refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
    have eq := bot (Pi.single j 1) 0 i
    rw [mulVec_zero, add_zero, cat_singleL, mulVec_single_one, mulVec_single_one] at eq
    exact le_of_eq_of_le (congrArg norm eq) (norm_le_one_of_mem_maxK hk _ _)
  refine ⟨hA, ?_, ?_⟩
  · refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
    obtain ⟨x,y,e⟩ := cat_surj h (k⁻¹.val *ᵥ cat h' (Pi.single j 1) 0)
    have eq := act x y (Pi.single j 1) 0 (by
      rw [← e, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec])
    replace eq := congrFun eq (catL h' i)
    replace e := congrFun e (catR h i)
    rw [cat_left, cat_left, mulVec_zero, mulVec_zero, add_zero, mulVec_single_one] at eq
    rw [cat_singleL, mulVec_single_one, cat_right] at e
    exact le_of_eq_of_le (congrArg norm (e.trans eq).symm)
      (norm_le_one_of_mem_maxK ((maxK n K).inv_mem hk) _ _)
  · refine le_trans (max_le_max le_rfl ?_) (det_bound A hA)
    have ht : ‖A⁻¹.val * Y‖ ≤ 1 := by
      refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
      have eq := bot 0 (Pi.single j 1) i
      rw [zero_add, mulVec_mulVec, cat_singleR, mulVec_single_one, mulVec_single_one] at eq
      exact le_of_eq_of_le (congrArg norm eq) (norm_le_one_of_mem_maxK hk _ _)
    calc
      _ = ‖A.val * (A⁻¹.val * Y)‖ := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
      _ ≤ _ := (ultra_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ht)

omit [IsUltrametricDist K] in
lemma detNorm_swap [LocalFld K] (h : a+b=n) : detNorm (swap₂ a b h (R := K)) = 1 := by
  rw [detNorm_eq_modulus, coe_modulus]
  change ‖(MGL.det (swap₂ a b h (R := K))).val‖ ^ _ = _
  rw [det_swap₂]
  simp

lemma cross_bounds [LocalFld K] (h : a+b=n) (h' : b+a=n) (Y : Matrix (Fin a) (Fin b) K) :
    ∃ A : MGL a K, ∃ B : MGL b K, ∃ Z, ∃ k : maxK n K,
    swap₂ a b h * rad₂ a b h Y = rad₂ b a h' Z * block₂ b a h' (B,A) * k.val ∧
    detNorm B * detNorm A = 1 ∧ ‖A⁻¹.val‖ ≤ 1 ∧ ‖B.val‖ ≤ 1 ∧
    max 1 ‖Y‖ ^ absDegree K ≤ detNorm A := by
  obtain ⟨u,d,k,e⟩ := (Blocks.bin b a h').iwasawa_block (swap₂ a b h * rad₂ a b h Y)
  obtain ⟨⟨B,A⟩,rfl⟩ := (pairEquiv b a h').surjective d
  rw [← block₂_apply, ← rad₂_slice h' u.prop] at e
  obtain ⟨hA,hB,hY⟩ := core h h' Y A B _ k.val k.prop e
  refine ⟨A,B,_,k,e,?_,hA,hB,?_⟩
  · replace e := congrArg detNorm e
    rw [map_mul, detNorm_swap, one_mul, map_mul,
      detNorm_of_mem_maxK k.prop, mul_one] at e
    have eq (g : MGL n K) : detNorm g = uvol (MGL.det g) := rfl
    rw [eq, eq] at e
    rw [det_rad₂, map_mul MGL.det, det_rad₂, det_block₂, map_one, one_mul, map_mul] at e
    exact e.symm
  · rw [detNorm_eq_modulus, coe_modulus]
    exact pow_le_pow_left₀ (by positivity) hY _

open _root_.MeasureTheory Metric
open scoped Pointwise

lemma integrable_power (𝕜 : Type) [NontriviallyNormedField 𝕜]
    {E : Type} [NormedAddCommGroup E] [ProperSpace E] [NormedSpace 𝕜 E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ r : ℝ, r ≤ 0 ∧ Integrable (fun x => max 1 ‖x‖ ^ r) μ := by
  obtain ⟨a,h⟩ := NormedField.exists_one_lt_norm 𝕜
  have hpos := zero_lt_one.trans h
  let b := Units.mk0 a (norm_pos_iff.mp hpos)
  let D : ℝ := distribHaarChar E b
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt D h
  let r : ℝ := -(n:ℝ)
  have hr : r ≤ 0 := neg_nonpos.mpr (by positivity)
  have geo : Summable (fun m : ℕ => (‖a‖ ^ r * D) ^ m) := by
    apply summable_geometric_of_lt_one (by unfold D; positivity)
    rw [show r = -(n:ℝ) by rfl, Real.rpow_neg hpos.le, Real.rpow_natCast,
      inv_mul_lt_iff₀ (pow_pos hpos _), mul_one]
    exact hn
  let s (m : ℕ) : Set E := closedBall 0 (‖a‖ ^ (m+1)) ∩ {x | ‖a‖ ^ m ≤ max 1 ‖x‖}
  have hs m : IsCompact (s m) := (isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const (continuous_const.max continuous_norm))
  have u : ⋃ m, s m = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨m,h₁,h₂⟩ := exists_nat_pow_near (le_max_left 1 ‖x‖) h
    exact Set.mem_iUnion.mpr ⟨m, mem_closedBall_zero_iff.mpr
      ((le_max_right ..).trans h₂.le), h₁⟩
  refine ⟨r, hr, ?_⟩
  rw [← integrableOn_univ, ← u]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro m
    exact ((continuous_const.max continuous_norm).rpow_const
      (fun _ => .inl (by positivity))).continuousOn.integrableOn_compact (hs m)
  refine (geo.mul_right (μ.real (closedBall 0 ‖a‖))).of_norm_bounded fun m => ?_
  have vol : μ.real (s m) ≤ D^m * μ.real (closedBall 0 ‖a‖) := by
    refine (measureReal_mono Set.inter_subset_left (isCompact_closedBall ..).measure_ne_top).trans_eq ?_
    have eq : b^m • closedBall (0:E) ‖a‖ = closedBall 0 (‖a‖ ^ (m+1)) := by
      change a^m • closedBall (0:E) ‖a‖ = _
      rw [smul_closedBall _ _ hpos.le, norm_pow, smul_zero, pow_succ]
    rw [← eq, Measure.real, ← distribHaarChar_mul, map_pow, ENNReal.toReal_mul,
      ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
    rfl
  rw [mul_pow, mul_assoc, Real.rpow_pow_comm hpos.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left vol (by positivity))
  apply norm_setIntegral_le_of_norm_le_const (hs m).measure_lt_top
  intro x hx
  rw [norm_norm, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (pow_pos hpos _) hx.2 hr
end OAI.NumberTheory.Langlands.FiniteRS
