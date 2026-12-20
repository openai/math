module

public import OAI.Analysis.Nonarchimedean.Basic
public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Quotient
import OAI.Analysis.Nonarchimedean.Ultraproduct.AlgebraicClosure
import OAI.Analysis.Nonarchimedean.Ultraproduct.Completeness
import OAI.Analysis.Nonarchimedean.Ultraproduct.Map

/-!
# Realization and extension of valued fields

A real-valued valuation of a commutative ring descends to its quotient by the
support. The fraction field of this quotient carries a norm realizing the valuation.

A nontrivially normed ultrametric field embeds in a spherically complete
algebraically closed field whose value group contains every positive real number.
Take a metric ultrapower of the algebraic closure of the completion.
Cauchy's bound gives bounded sequences of polynomial roots, and convergence
along the ultrafilter turns density of the value group into surjectivity.
-/

public section

open Filter
open scoped NNReal

namespace OAI.Analysis.Nonarchimedean

universe u

/-! ## Realization of a real-valued valuation -/

theorem exists_normedField_of_valuation {R : Type u} [CommRing R] (v : Valuation R ℝ≥0) :
    ∃ (F : Type u) (_ : NormedField F) (_ : IsUltrametricDist F) (f : R →+* F),
      (∀ x, ‖f x‖ = v x) ∧ ∀ z : F, ∃ a b : R, z = f a / f b := by
  let Q := R ⧸ v.supp
  let w := v.onQuot le_rfl
  have h : nonZeroDivisors Q ≤ w.supp.primeCompl := by
    intro x hx
    change x ∉ w.supp
    rw [v.supp_quot_supp]
    exact nonZeroDivisors.ne_zero hx
  let F := FractionRing Q
  let t := w.extendToLocalization h F
  let A : AbsoluteValue F ℝ := {
    toFun x := t x
    map_mul' _ _ := by rw [map_mul]; rfl
    nonneg' _ := NNReal.coe_nonneg _
    eq_zero' _ := NNReal.coe_eq_zero.trans t.zero_iff
    add_le' x y := by
      exact_mod_cast (t.map_add x y).trans (max_le (by simp) (by simp)) }
  let := A.toNormedField
  refine ⟨F, inferInstance, ?_, (algebraMap Q F).comp (Ideal.Quotient.mk _), ?_, ?_⟩
  · exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_nnnorm t.map_add
  · intro x
    change (t (algebraMap Q F (Ideal.Quotient.mk _ x)) : ℝ) = _
    rw [w.extendToLocalization_apply_map_apply]
    rfl
  · intro z
    obtain ⟨⟨a⟩, ⟨b⟩, -, hz⟩ := IsFractionRing.div_surjective Q z
    exact ⟨a, b, hz.symm⟩

open UniformSpace

/-- Embedding into an algebraically closed spherically complete field with all radii. -/
theorem exists_sphericallyComplete_isAlgClosed (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] :
    ∃ (F : Type u) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : NormedAlgebra K F), SphericallyComplete F ∧ IsAlgClosed F ∧ AllRadii F := by
  obtain ⟨c, hc⟩ : ∃ c : K, 1 < ‖c‖ := NontriviallyNormedField.non_trivial
  let L := Completion K
  have hc' : 1 < ‖algebraMap K L c‖ := by rw [norm_algebraMap']; exact hc
  let : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with non_trivial := ⟨_, hc'⟩ }
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  let M := AlgebraicClosure L
  let := spectralNorm.nontriviallyNormedField L M
  let := spectralNorm.normedAlgebra L M
  have : IsUltrametricDist M := IsUltrametricDist.of_normedAlgebra L
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let F := Ultraproduct U (fun _ => M)
  let g : K →+*₁ F := (Ultraproduct.diagonal U M).comp
    ((ContractiveHom.algebraMap L M).comp (ContractiveHom.algebraMap K L))
  let : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with non_trivial := ⟨g c, by rwa [g.norm_map]⟩ }
  exact ⟨F, inferInstance, inferInstance, g.toNormedAlgebra,
    Ultraproduct.sphericallyComplete_of_tendsto _ (tendsto_id'.mpr hU),
    Ultraproduct.isAlgClosed, Ultraproduct.allRadii_of_isAlgClosed hU⟩

end OAI.Analysis.Nonarchimedean
