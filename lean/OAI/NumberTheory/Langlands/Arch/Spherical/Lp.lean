module

public import OAI.NumberTheory.Langlands.Arch.Spherical.Column
import OAI.NumberTheory.Langlands.MGL.Frame
import OAI.NumberTheory.Langlands.MGL.BinaryK
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.Topology.Langlands.SubgroupSecondCountable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrability on the upper unipotent
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MGL Blocks Real _root_.MeasureTheory
open scoped Matrix

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}

lemma append_lower (b : (ones n).lower K) (h : detNorm b.val = 1) :
    ∃ b' : (ones (n+1)).lower K,
      b'.val = embedUL (Nat.le_succ _) b.val ∧ P b'.val = P b.val := by
  let b' : (ones (n+1)).lower K := ⟨embedUL (Nat.le_succ _) b.val, by
    rw [mem_lower_iff_transpose, transpose_embedUL]
    exact (embedUL_mem_borel ..).mpr (((ones n).mem_lower_iff_transpose).mp b.property)⟩
  refine ⟨b',rfl,?_⟩
  have d : entries b' = Fin.snoc (entries b) 1 := by
    funext i
    induction i using Fin.lastCases with
    | cast i =>
      rw [Fin.snoc_castSucc]
      apply Units.ext
      rw [entries_val,entries_val]
      exact embedUL_apply_castSucc ..
    | last =>
      rw [Fin.snoc_last]
      apply Units.ext
      rw [entries_val]
      simp [b',embedUL_apply]
  change uvol (det b.val) = 1 at h
  rw [P_entries,P_entries,d,borelDelta_snoc, ← map_prod, ← det_entries,h]
  simp

lemma frame_formula (u : unip n K) :
    ∃ a : MGL n K, detNorm a = 1 ∧ ∀ x,
      P (uframe u x).val = P u.val * P (column (a.val *ᵥ x)) := by
  obtain ⟨b,k,h⟩ := (ones n).iwasawa_lower u.val
  have d := det_cost b.val k (h ▸ u.property)
  refine ⟨b.val⁻¹, by rw [map_inv, d, inv_one], fun x => ?_⟩
  obtain ⟨b',e,f⟩ := append_lower b d
  let k' : maxK (n+1) K := ⟨_,(embedUL_mem_maxK (Nat.le_succ _) _).mpr k.property⟩
  have q : (uframe u x).val = b'.val * column ((b.val⁻¹).val *ᵥ x) * k'.val := by
    change column x * embedUL _ u.val = _
    rw [h, map_mul, e, embedUL_mul_column, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec, mul_assoc]
  rw [q, P_right, P_mul, f, h, P_right]

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable [IsArch K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure] {r : ℝ}

lemma columns (hr : 1 < r) :
    Integrable (fun x : Fin n → K => P (column x) ^ r) (Measure.pi fun _ => μ) := by
  let s := (absDegree K : ℝ) * r
  have hs : (Module.finrank ℝ K : ℝ) < s := by
    rw [← absDegree_eq_real_finrank]
    exact lt_mul_of_one_lt_right (by exact_mod_cast absDegree_pos K) hr
  have h := (integrable_one_add_norm (μ:=μ) hs).const_mul ((2:ℝ)^s)
  refine (Integrable.fintype_prod (fun _ : Fin n => h)).mono' ?_ (.of_forall fun x => ?_)
  · exact ((continuous_P.comp continuous_column).rpow_const
      (fun x => .inl (P_pos _).ne')).aestronglyMeasurable
  rw [norm_of_nonneg (Real.rpow_nonneg (P_pos _).le r)]
  have hr0 : 0 ≤ r := by linarith
  refine (Real.rpow_le_rpow (P_pos _).le (P_column x) hr0).trans ?_
  rw [← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    ← Real.div_rpow (by positivity) (by positivity), coe_modulus]
  unfold s
  rw [Real.rpow_mul (by positivity), Real.rpow_natCast,
    show 2 / (1 + ‖x i‖) = ((1 + ‖x i‖)/2)⁻¹ by rw [inv_div], inv_pow]
  apply Real.rpow_le_rpow (by positivity) _ hr0
  apply inv_anti₀ (by positivity)
  rcases le_total ‖x i‖ 1 with q|q
  · exact le_max_of_le_left (pow_le_one₀ (by positivity) (by linarith))
  · exact le_max_of_le_right (pow_le_pow_left₀ (by positivity) (by linarith) _)

lemma p_integrable (hr : 1 < r) (n : ℕ) :
    Integrable (fun u => P u.val ^ r) (unipHaar n μ) := by
  have c (m : ℕ) : Continuous (fun u : unip m K => P u.val ^ r) :=
    (continuous_P.comp continuous_subtype_val).rpow_const (fun _ => .inl (P_pos _).ne')
  induction n with
  | zero => exact (c _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | succ n ih =>
    have f := measurePreserving_uframe (n:=n) μ
    rw [← f.integrable_comp (c _).aestronglyMeasurable, integrable_prod_iff
      (((c _).measurable.comp f.measurable).aestronglyMeasurable)]
    simp only [Function.comp_def, norm_of_nonneg (Real.rpow_nonneg (P_pos _).le r)]
    constructor
    · refine .of_forall fun u => ?_
      obtain ⟨a,-,h⟩ := frame_formula u
      simp_rw [h, Real.mul_rpow (P_pos _).le (P_pos _).le]
      exact ((jacobian_mulVec _ a).integrable.mpr (columns μ hr)).const_mul _
    · let C := ∫ x : Fin n → K, P (column x) ^ r ∂(Measure.pi fun _ => μ)
      refine (ih.mul_const C).congr (.of_forall fun u => ?_)
      obtain ⟨a,d,h⟩ := frame_formula u
      simp_rw [h, Real.mul_rpow (P_pos _).le (P_pos _).le]
      rw [integral_const_mul, (jacobian_mulVec _ a).integral (fun x => P (column x) ^ r),
        d, inv_one, one_smul]

public lemma integrable_unip (du : Measure (unip n K)) [du.IsHaarMeasure] (hr : 1 < r) :
    Integrable (fun u => P u.val ^ r) du := by
  rw [du.isMulLeftInvariant_eq_smul (unipHaar n Measure.addHaar)]
  exact (p_integrable _ hr n).smul_measure_nnreal

omit [IsArch K] in
public lemma P_unip (u : unip n K) : P u.val ≤ 1 := by
  induction n with
  | zero =>
    rw [show u.val = (1 : maxK 0 K).val from Subsingleton.elim .., P_k]
  | succ n ih =>
    by_contra! h
    let S := {v : unip (n+1) K | 1 < P v.val}
    have o : IsOpen S := isOpen_lt continuous_const (continuous_P.comp continuous_subtype_val)
    have p := o.measure_pos (unipHaar _ Measure.addHaar) ⟨u,h⟩
    have f := measurePreserving_uframe (R:=K) (n:=n) Measure.addHaar
    rw [← f.map_eq, Measure.map_apply f.measurable o.measurableSet] at p
    obtain ⟨⟨v,x⟩,w⟩ := nonempty_of_measure_ne_zero p.ne'
    change 1 < P (uframe v x).val at w
    obtain ⟨a,-,e⟩ := frame_formula v
    rw [e] at w
    exact w.not_ge ((mul_le_of_le_one_left (P_pos _).le (ih _)).trans (P_column_le _))

end OAI.NumberTheory.Langlands.Arch.Spherical
