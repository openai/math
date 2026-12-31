module

public import OAI.NumberTheory.Langlands.LocalFieldMonogenicity
public import OAI.NumberTheory.Langlands.LocalDifferent
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.DedekindDomain.Different
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-!
# The different via derivative

For an integral generator, the different exponent is the valuation
of the derivative of its minimal polynomial at that element.
This follows directly by Mathlib's computation of the trace dual
for a simple extension.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Polynomial Algebra

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma integers.integral (x : integers L) : _root_.IsIntegral (integers K) x :=
  .of_finite _ _

lemma integers.coe_integral (x : integers L) : _root_.IsIntegral (integers K) (x : L) :=
  (integral K L x).map (IsScalarTower.toAlgHom (integers K) (integers L) L)

lemma integers.map_minpoly (x : integers L) :
    (minpoly (integers K) x).map (algebraMap (integers K) K) = minpoly K (x : L) :=
  (minpoly.isIntegrallyClosed_eq_field_fractions K L (integral K L x)).symm

namespace IntegralGen

variable {K L} {x : integers L}

omit [LocalFld K] [LocalFld L] in
lemma adjoin_integers (h : IntegralGen K x) {y : L} :
    y ∈ adjoin (integers K) {(x : L)} ↔ y ∈ integers L := by
  let f := IsScalarTower.toAlgHom (integers K) (integers L) L
  change y ∈ adjoin (integers K) {f x} ↔ _
  unfold IntegralGen at h
  rw [← Set.image_singleton, adjoin_image, h]
  constructor
  · rintro ⟨z, -, rfl⟩; exact z.prop
  · exact fun hy => ⟨⟨y, hy⟩, trivial, rfl⟩

omit [LocalFld K] [LocalFld L] in
lemma primitive (h : IntegralGen K x) : IntermediateField.adjoin K {(x : L)} = ⊤ := by
  let F := IntermediateField.adjoin K {(x : L)}
  have hl : adjoin (integers K) {(x : L)} ≤ F.toSubalgebra.restrictScalars (integers K) :=
    adjoin_le (show {(x : L)} ⊆ (F : Set L) from IntermediateField.subset_adjoin _ _)
  have H (y : L) (hy : y ∈ integers L) : y ∈ F := hl (h.adjoin_integers.mpr hy)
  apply top_unique
  intro y _
  rcases (integers L).mem_or_inv_mem y with hy | hy
  · exact H y hy
  · simpa only [inv_inv] using F.inv_mem (H _ hy)

lemma simple (h : IntegralGen K x) : adjoin K {(x : L)} = ⊤ := by
  have := LocalFld.finiteDimensional K L
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun y _ => IsAlgebraic.isAlgebraic y), h.primitive]
  rfl

lemma natDegree_minpoly (h : IntegralGen K x) :
    (minpoly K (x : L)).natDegree = Module.finrank K L := by
  have := LocalFld.finiteDimensional K L
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite _ _), h.primitive,
    IntermediateField.finrank_top']

lemma powerBasis_dim (h : IntegralGen K x) :
    h.powerBasis.dim = Module.finrank K L := by
  rw [← h.natDegree_minpoly, ← integers.map_minpoly,
    (minpoly.monic (integers.integral K L x)).natDegree_map,
    ← h.powerBasis.natDegree_minpoly, h.powerBasis_gen]

lemma poly_lt (h : IntegralGen K x) {y : L} (hy : y ∈ integers L) :
    ∃ P : L[X], P.natDegree < Module.finrank K L ∧ P.eval (x : L) = y ∧
      ∀ n, ∃ a ∈ integers K, algebraMap K L a = P.coeff n := by
  obtain ⟨Q, hd, he⟩ := h.powerBasis.exists_eq_aeval ⟨y, hy⟩
  rw [powerBasis_dim] at hd
  rw [powerBasis_gen] at he
  refine ⟨Q.map (algebraMap (integers K) L), lt_of_le_of_lt natDegree_map_le hd, ?_, ?_⟩
  · rw [eval_map_algebraMap]
    change aeval (algebraMap (integers L) L x) Q = _
    rw [aeval_algebraMap_apply, ← he]
    rfl
  · intro n
    rw [coeff_map]
    exact ⟨_, (Q.coeff n).prop, rfl⟩

open scoped Pointwise

lemma ord_derivative (h : IntegralGen K x) :
    ord L (aeval (x : L) (derivative (minpoly K (x : L)))) = diffExp K L := by
  have := LocalFld.finiteDimensional K L
  let d := aeval (x : L) (derivative (minpoly K (x : L)))
  let z := (uniformizer L : L) ^ (-(diffExp K L : ℤ))
  have ho : ord L z = (-(diffExp K L : ℤ) : ℤ) := (isUnif_uniformizer L).ord_zpow _
  let B := (adjoin (integers K) {(x : L)}).toSubmodule
  have H (y : L) : y ∈ d⁻¹ • B ↔ ‖y‖ ≤ ‖z‖ := by
    have e : (traceForm K L).dualSubmodule B = d⁻¹ • B :=
      traceForm_dualSubmodule_adjoin _ _ h.simple (integers.coe_integral K L x)
    have hmem (t : K) : t ∈ (1 : Submodule (integers K) K) ↔ t ∈ integers K := by
      constructor
      · rintro ⟨a, rfl⟩
        change (a : K) * 1 ∈ integers K
        rw [mul_one]
        exact a.prop
      · exact fun ht => ⟨⟨t, ht⟩, mul_one t⟩
    rw [← e, LinearMap.BilinForm.mem_dualSubmodule, ← ord_le_ord, ho, ← trace_dual_iff]
    simp_rw [hmem, show ∀ w, w ∈ B ↔ w ∈ integers L from fun _ => h.adjoin_integers]
    rfl
  have heq : ‖d⁻¹‖ = ‖z‖ := by
    apply le_antisymm
    · rw [← H, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨1, h.adjoin_integers.mpr (one_mem _), mul_one _⟩
    · obtain ⟨y, hy, e⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ((H z).mpr le_rfl)
      rw [← e, smul_eq_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (h.adjoin_integers.mp hy)
  have : ‖d‖ = ‖z⁻¹‖ := by rw [_root_.norm_inv, ← heq, _root_.norm_inv, inv_inv]
  have e := ord_eq_ord.mpr this
  unfold z at e
  rw [← zpow_neg, neg_neg, (isUnif_uniformizer L).ord_zpow, WithTop.coe_natCast] at e
  exact e

end IntegralGen
end OAI.NumberTheory.Langlands
