module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic.Patch
public import OAI.NumberTheory.Langlands.Jordan
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import Mathlib.MeasureTheory.Group.Prod

/-!
# Symmetric patches

As in P5 `lem:offset-integral`, but allowing the same patch for the two
directions of contact. Proof refinement of `Patch`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace ArithmeticShtukas.Basic
open _root_.MeasureTheory Filter Topology Set

variable {F : Type} [Field F] [NumberField F] {n b : ℕ}
  {U₀ : Subgroup (MGL n (Adele F))} (B : Basic F n b U₀)

/-- A patch suited to the two directions. -/
structure SymmetricPatch (U : Set (Offset n F)) : Prop extends B.GoodPatch U where
  inv : (·⁻¹) ⁻¹' U = U

private lemma symmetric_jordan (μ : Measure (Offset n F)) [SFinite μ] [μ.IsMulLeftInvariant]
    {V} (hv : V ∈ 𝓝 (1 : Offset n F)) :
    ∃ Ω : Jordan μ, 1 ∈ (Ω : Set (Offset n F)) ∧ IsOpen (Ω : Set (Offset n F)) ∧
      (·⁻¹) ⁻¹' (Ω : Set (Offset n F)) = Ω ∧
      closure (Ω : Set (Offset n F)) ⊆ V := by
  obtain ⟨U, ho, hu, h⟩ := Jordan.exists_open μ hv
  have reg : RegularSet μ ((·⁻¹) ⁻¹' (U : Set (Offset n F))) :=
    ⟨(ho.preimage continuous_inv).measurableSet, measure_mono_null
      (continuous_inv.frontier_preimage_subset _)
      ((quasiMeasurePreserving_inv μ).preimage_null U.isJordan.null)⟩
  refine ⟨⟨_, U.isJordan.inter_reg reg⟩, ⟨hu, by simpa only [mem_preimage, inv_one]⟩,
    ho.inter (ho.preimage continuous_inv), ?_, (closure_mono inter_subset_left).trans h⟩
  ext x
  change (_ ∧ x⁻¹⁻¹ ∈ (U : Set (Offset n F))) ↔ _
  rw [inv_inv, and_comm]
  rfl

private lemma area_pos {Ω : Jordan (Offset.Haar n F U₀)} (ho : IsOpen (Ω : Set (Offset n F)))
    (h : 1 ∈ (Ω : Set (Offset n F))) : 0 < (Offset.Haar n F U₀).real Ω :=
  ENNReal.toReal_pos (ho.measure_pos _ ⟨_, h⟩).ne' Ω.finite

private lemma good_of_re {Ω : Jordan (Offset.Haar n F U₀)}
    (ho : IsOpen (Ω : Set (Offset n F))) (h : 1 ∈ (Ω : Set (Offset n F)))
    (hre : ∀ u ∈ (Ω : Set (Offset n F)), 3/4 ≤ (B.correlation u).re) : B.GoodPatch Ω := by
  refine ⟨h, ho, Ω.isJordan.compact, Ω.isJordan.null, ?_⟩
  let μ := Offset.Haar n F U₀
  have hi : IntegrableOn B.correlation Ω μ :=
    (B.continuous_correlation.continuousOn.integrableOn_compact Ω.isJordan.compact).mono_set
      subset_closure
  calc
    _ < μ.real Ω • (3/4 : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left (by norm_num) (area_pos ho h)
    _ = ∫ _ in (Ω : Set (Offset n F)), (3/4 : ℝ) ∂μ := (setIntegral_const _).symm
    _ ≤ ∫ u in (Ω : Set (Offset n F)), (B.correlation u).re ∂μ :=
      setIntegral_mono_on (integrableOn_const Ω.finite) hi.re ho.measurableSet hre
    _ = (B.coeff Ω).re := integral_re hi

lemma SymmetricPatch.area_pos {B : Basic F n b U₀} {Ω : Jordan (Offset.Haar n F U₀)}
    (h : B.SymmetricPatch Ω) : 0 < (Offset.Haar n F U₀).real Ω :=
  Basic.area_pos h.isOpen h.one_mem

lemma exists_symmetricPatch {V} (hv : V ∈ 𝓝 (1 : Offset n F)) :
    ∃ Ω : Jordan (Offset.Haar n F U₀), B.SymmetricPatch Ω ∧ closure (Ω : Set _) ⊆ V := by
  have h : 3/4 < (B.correlation 1).re := by rw [correlation_one]; norm_num
  obtain ⟨Ω, hΩ, ho, symm, sub⟩ := symmetric_jordan (Offset.Haar n F U₀)
    (inter_mem hv ((Complex.continuous_re.comp B.continuous_correlation).continuousAt
      (le_mem_nhds h)))
  exact ⟨Ω, ⟨B.good_of_re ho hΩ fun _ h => (sub (subset_closure h)).2, symm⟩,
    sub.trans inter_subset_left⟩

local notation "μ" => Offset.Haar n F U₀

lemma SymmetricPatch.integral_inv {B : Basic F n b U₀} {Ω : Jordan μ}
    (h : B.SymmetricPatch Ω) [(μ).IsMulRightInvariant] (f : Offset n F → ℂ) :
    (∫ u in (Ω : Set (Offset n F)), f u⁻¹ ∂μ) =
      ∫ u in (Ω : Set (Offset n F)), f u ∂μ := by
  let s := (Ω : Set (Offset n F))
  have hμ : MeasurePreserving (·⁻¹) μ μ := by
    refine ⟨measurable_inv, ?_⟩
    have : Measure.IsMulLeftInvariant (μ).inv := Measure.inv.instIsMulLeftInvariant
    let c : ENNReal := (μ).inv.haarScalarFactor μ
    have a : (μ).inv = c • μ := Measure.isMulLeftInvariant_eq_smul (μ).inv μ
    have v : (μ).inv s = μ s := (Measure.inv_apply _ _).trans (congrArg _ h.inv)
    have e : c = 1 := by
      apply (ENNReal.mul_left_inj (h.isOpen.measure_pos μ ⟨_,h.one_mem⟩).ne' Ω.finite).mp
      rw [a] at v
      rw [one_mul]
      exact v
    rw [e,one_smul] at a
    exact a
  simpa only [h.inv] using hμ.setIntegral_preimage_emb
    (MeasurableEquiv.inv _).measurableEmbedding f Ω

end ArithmeticShtukas.Basic

end OAI.NumberTheory.Langlands
