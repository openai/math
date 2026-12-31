module

public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
public import OAI.Analysis.Langlands.PositiveReal
public import OAI.NumberTheory.Langlands.HaarBase
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.NumberTheory.Langlands.Unimodular
public import OAI.NumberTheory.Langlands.BasicTop
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive real splitting at an archimedean place

For positive rank n, the determinant-norm map has a canonical splitting by positive real
central elements. Consequently the kernel is unimodular.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Analysis.Langlands

open Topology
open scoped NNReal

variable (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]

lemma detShell.isClosed : IsClosed (detShell n K : Set (MGL n K)) :=
  isClosed_eq MGL.continuous_detNorm continuous_const

instance : LocallyCompactSpace (detShell n K) := (detShell.isClosed n K).locallyCompactSpace

instance : SecondCountableTopology (detShell n K) :=
  IsEmbedding.subtypeVal.secondCountableTopology

/-- Determinant norm. -/
def detPos : MGL n K →ₜ* ℝ≥0ˣ where
  toFun g := Units.mk0 (⟨MGL.detNorm g, (MGL.detNorm_pos g).le⟩ : ℝ≥0)
    (pos_iff_ne_zero.mp (MGL.detNorm_pos g))
  map_one' := Units.ext (NNReal.eq (map_one _))
  map_mul' _ _ := Units.ext (NNReal.eq (map_mul ..))
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    (MGL.continuous_detNorm.subtype_mk _)

variable [IsArch K]

/-- Positive reals inside local field units. -/
def positive : ℝ≥0ˣ →ₜ* Kˣ where
  toFun r := Units.mk0 (realHom K (r : ℝ))
    (((map_ne_zero_iff _ (realHom K).injective)).mpr r.coe_nnreal_pos.ne')
  map_one' := Units.ext (map_one _)
  map_mul' _ _ := Units.ext (map_mul ..)
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (isometry_realHom K).continuous.comp (NNReal.continuous_coe.comp Units.continuous_val)

/-- Scalar splitting determinant norm. -/
def splitScalar : ℝ≥0ˣ →ₜ* Kˣ :=
  (positive K).comp (rpowHom (↑(absDegree K * n) : ℝ)⁻¹)

/-- Positive central splitting. -/
def split : ℝ≥0ˣ →ₜ* MGL n K :=
  { (MGL.scalar (Fin n)).comp (splitScalar n K).toMonoidHom with
    continuous_toFun := MGL.continuous_scalar.comp (splitScalar n K).continuous }

variable {n K}

lemma split_commute (r) (g : MGL n K) : Commute (split n K r) g :=
  Matrix.GeneralLinearGroup.scalar_commute ..

lemma splitScalar_apply (r : ℝ≥0ˣ) :
    (splitScalar n K r : K) = realHom K ((r : ℝ) ^ (↑(absDegree K * n) : ℝ)⁻¹) := by
  rw [← coe_rpowHom]
  rfl

variable (n K) [NeZero n]

@[simp] lemma detNorm_split (r : ℝ≥0ˣ) : MGL.detNorm (split n K r) = (r : ℝ) := by
  change uvol (MGL.det (MGL.scalar (Fin n) (splitScalar n K r))) = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow,
    MGL.uvol_eq_modulus, coe_modulus, splitScalar_apply,
    (isometry_realHom K).norm_map_of_map_zero (map_zero _), Real.norm_of_nonneg,
    ← pow_mul, Real.rpow_inv_natCast_pow r.coe_nnreal_pos.le]
  · exact mul_ne_zero (absDegree_pos K).ne' (NeZero.ne n)
  · exact Real.rpow_nonneg r.coe_nnreal_pos.le _

/-- Product splitting. -/
def splitEquiv : ℝ≥0ˣ × detShell n K ≃ₜ* MGL n K where
  toFun x := split n K x.1 * x.2.val
  invFun g := (detPos n K g,
    ⟨(split n K (detPos n K g))⁻¹ * g, by
      change MGL.detNorm _ = 1
      rw [map_mul, ← map_inv, detNorm_split,
        Units.val_inv_eq_inv_val, NNReal.coe_inv]
      exact inv_mul_cancel₀ (MGL.detNorm_pos g).ne'⟩)
  left_inv := by
    rintro ⟨r,h⟩
    have he : detPos n K (split n K r * h.val) = r := by
      apply Units.ext
      apply NNReal.eq
      change MGL.detNorm _ = _
      rw [map_mul, detNorm_split, show MGL.detNorm h.val = 1 from h.property, mul_one]
    exact Prod.ext he (Subtype.ext (by dsimp; rw [he, inv_mul_cancel_left]))
  right_inv _ := mul_inv_cancel_left ..
  map_mul' x y := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul, mul_assoc,
      (split_commute _ x.2.val).left_comm, ← mul_assoc]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma splitEquiv_apply (x) : splitEquiv n K x = split n K x.1 * x.2.val := rfl

@[simp] lemma detNorm_splitEquiv (x) : MGL.detNorm (splitEquiv n K x) = (x.1 : ℝ) := by
  rw [splitEquiv_apply, map_mul, detNorm_split, show MGL.detNorm x.2.val = 1 from x.2.property,
    mul_one]

lemma detShell.unimodular : Unimodular (detShell n K) := by
  constructor
  intro g
  have h := modularCharacter_equiv (splitEquiv n K) (1, g)
  rw [Unimodular.mod_eq_one, modularCharacter_prod, Prod.fst, map_one, one_mul] at h
  exact h.symm

end OAI.NumberTheory.Langlands.ArchGL
end
end

/-!
## Integrating over determinant shells
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open _root_.MeasureTheory Measure Set Topology
open scoped NNReal

/-- A scalar dyadic interval. -/
private def band (a : ℝ) : Set ℝ≥0ˣ := (fun r => (r : ℝ)) ⁻¹' Ico a (2*a)

private lemma contR : Continuous (fun r : ℝ≥0ˣ => (r : ℝ)) :=
  NNReal.continuous_coe.comp Units.continuous_val

private lemma band_meas (a) : MeasurableSet (band a) :=
  measurableSet_Ico.preimage contR.measurable

private def mk (x : ℝ) (hx : 0 < x) : ℝ≥0ˣ :=
  Units.mk0 ⟨x,hx.le⟩ (pos_iff_ne_zero.mp hx)

private lemma band_vol (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] :
    0 < μ.real (band 1) := by
  refine ENNReal.toReal_pos ?_ ?_
  · have ht := (contR.tendsto (mk (3/2) (by norm_num))) (Ico_mem_nhds
      (show (1:ℝ) < 3/2 by norm_num) (show (3:ℝ)/2 < 2*1 by norm_num))
    exact (measure_pos_of_mem_nhds μ ht).ne'
  · have hc : IsCompact ((fun r : ℝ≥0ˣ => (r : ℝ)) ⁻¹' Icc 1 (2*1)) := by
      have he : IsEmbedding (fun r : ℝ≥0ˣ => (r : ℝ)) :=
        NNReal.isEmbedding_coe.comp Units.isEmbedding_val₀
      rw [he.isCompact_iff, image_preimage_eq_of_subset]
      · exact isCompact_Icc
      · intro x hx
        exact ⟨mk x (one_pos.trans_le hx.1), rfl⟩
    exact (measure_mono (preimage_mono Ico_subset_Icc_self) |>.trans_lt
      hc.measure_lt_top).ne

private lemma band_eq (μ : Measure ℝ≥0ˣ) [μ.IsHaarMeasure] {a : ℝ} (ha : 0 < a) :
    μ.real (band a) = μ.real (band 1) := by
  have he : (mk a ha * ·) ⁻¹' (band a) = band 1 := by
    ext r
    change (a ≤ a*r ∧ a*r < 2*a) ↔ (1 ≤ (r:ℝ) ∧ (r:ℝ) < 2*1)
    constructor <;> rintro ⟨h,g⟩ <;> constructor <;> nlinarith
  simp only [Measure.real, ← he, measure_preimage_mul]

private lemma haar_split {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H]
    (e : H ≃ₜ* G) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : G → ℝ, (∫ g, f g ∂μ) = c * ∫ x, f (e x) ∂ν := by
  let r := μ.haarScalarFactor (ν.map e)
  have h : μ = r • ν.map e := isMulLeftInvariant_eq_smul μ (ν.map e)
  have hr : r ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at h
    exact NeZero.ne μ h
  refine ⟨r, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr), fun f => ?_⟩
  conv_lhs => rw [h]
  rw [integral_smul_nnreal_measure]
  have hi : (∫ g, f g ∂ν.map e) = ∫ x, f (e x) ∂ν :=
    integral_map_equiv e.toHomeomorph.toMeasurableEquiv f
  rw [hi]
  rfl

/-- Integration of a real function invariant by positive scalar translations,
on any dyadic determinant-norm shell, is Haar integration on the kernel up to
a fixed positive constant. -/
lemma shell_integral {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsArch K] [NeZero n] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure (MGL n K)) [μ.IsHaarMeasure]
    (ν : Measure (detShell n K)) [ν.IsHaarMeasure] :
    ∃ d : ℝ, 0 < d ∧ ∀ f : MGL n K → ℝ, (∀ r g, f (split n K r * g) = f g) →
      ∀ a : ℝ, 0 < a →
      (∫ g in MGL.detNorm ⁻¹' Ico a (2*a), f g ∂μ) = d * ∫ x, f x.val ∂ν := by
  let v : Measure ℝ≥0ˣ := haar
  obtain ⟨c,hc,h⟩ := haar_split (splitEquiv n K) μ (v.prod ν)
  refine ⟨c * v.real (band 1), mul_pos hc (band_vol v), ?_⟩
  intro f hf a ha
  rw [← integral_indicator (measurableSet_Ico.preimage MGL.continuous_detNorm.measurable), h,
    mul_assoc, ← band_eq v ha]
  congr 1
  let u := (band a).indicator (fun _ => (1 : ℝ))
  have he : ∫ r, u r ∂v = v.real (band a) := by
    rw [integral_indicator (band_meas a), setIntegral_const, smul_eq_mul, mul_one]
  rw [← he, ← integral_prod_mul]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp [indicator, u, band, splitEquiv_apply, hf,
    show MGL.detNorm x.2.val = 1 from x.2.property]

end OAI.NumberTheory.Langlands.ArchGL
