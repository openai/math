module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.Weight
public import OAI.NumberTheory.Langlands.ArchRS.Factor
import OAI.NumberTheory.Langlands.AddCharacter.MatFTAction
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
/-!
# Godement–Jacquet functional equation on principal series evaluations

Both the representation and its contragredient twist are induced
models (lower and upper triangular, respectively). After Iwasawa
decomposition we get an integral over the compact subgroup of
triangular integrals; the tests vary in a finite-dimensional
family. The triangular FE relates these integrals pointwise in
the compact sum.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]
local notation "ψ" => stdCharacter K
open Side

section
variable [VecFourier] {η : AddCharacter K}

lemma matFT_left (hη : η ≠ 1) {g : MGL n K} (hg : g ∈ maxK n K) (P : Test n K) :
    matFT η (left g P) = left (contragredient g) (matFT η P) := by
  ext y
  rw [left_apply, coe_matFT hη, coe_matFT hη]
  rw [funext (left_apply g P)]
  simpa [detNorm_of_mem_maxK hg] using η.fourierMat_mul_left P g⁻¹ y

lemma matFT_right (hη : η ≠ 1) {g : MGL n K} (hg : g ∈ maxK n K) (P : Test n K) :
    matFT η (right g P) = right (contragredient g) (matFT η P) := by
  ext y
  rw [right_apply, coe_matFT hη, coe_matFT hη]
  rw [funext (right_apply g P)]
  simpa [detNorm_of_mem_maxK hg] using η.fourierMat_mul_right P g y

end

variable {P : Test n K} {χ : Fin n → LocalChar K} {W : MGL n K → ℂ}

lemma IsZ.compact {a : LocalChar K} {I : Mer} {g : MGL n K}
    (h : IsZ (left g P) a W I) (hg : g ∈ maxK n K) :
    IsZ P a (fun x => W (g*x)) (Mer.const (a (det g⁻¹)) * I) := by
  filter_upwards [h] with s hs
  intro hi
  have hi' : Converges a W s := by simpa using hi.translate g⁻¹
  obtain ⟨hr, he⟩ := hs hi'
  refine ⟨(Mer.Reg s).mul_mem (Mer.const_mem_Reg ..) hr, ?_⟩
  rw [Mer.const_mul_apply, Z_translate, wt_compact _ _ ((maxK n K).inv_mem hg), he]

variable [Iwasawa n K] [TriAux K] [LocalTateAt K] [VecFourier]

/-- Evaluation at identity. -/
lemma eval_fe (h : Transforms lo χ W) (hc : Continuous W)
    (hp : P ∈ matGauss n n K) (a : LocalChar K) :
    ∃ I, IsZ P a W I ∧
      IsZ (matFT ψ P) a⁻¹ (W ∘ contragredient)
        (Mer.reflect 1 ((twistGamma χ a).val * I)) := by
  obtain ⟨C, iwa⟩ := Iwasawa.upper (n := n) (K := K)
  obtain ⟨d, Q, c, hQ, hcc, hr⟩ := right_expansion hp
  choose I hi hj using fun i => tri_fe (twist χ a) (hQ i)
  have eγ : (twistGamma χ a).val = triGamma (twist χ a) := by
    rw [twistGamma, map_prod]
    rfl
  let H (k : maxK n K) := W (contraK k).val * (a (det (contraK k).val) : ℂ)
  have hH : Continuous H :=
    (hc.mul (Units.continuous_val.comp
      (a.continuous.comp Matrix.GeneralLinearGroup.continuous_det))).comp
      (continuous_subtype_val.comp continuous_contraK)
  have hcc' := fun i => (hcc i).comp continuous_contraK
  refine ⟨_, iwa.lower.isZ h hH (fun _ => rfl) hcc' (fun _ => hr _) hi, ?_⟩
  rw [eγ, Finset.mul_sum, map_sum]
  have comm (z : ℂ) (i : Fin d) :
      Mer.reflect 1 (triGamma (twist χ a) * (Mer.const z * I i)) =
        Mer.const z * Mer.reflect 1 (triGamma (twist χ a) * I i) := by
    rw [mul_left_comm, map_mul, Mer.reflect_const]
  simp_rw [comm]
  apply iwa.isZ (Q := fun i => matFT ψ (Q i)) h.contra hH _ hcc'
  · intro k
    have := matFT_right TriAux.std (contraK k).prop P
    rw [hr, map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  · rwa [twist_inv]
  · intro k
    simp [H, contraK, det_contragredient, ContinuousMonoidHom.inv_apply]

/-- Evaluation at compact elements. -/
lemma compact_fe (h : Transforms lo χ W) (hc : Continuous W)
    (hp : P ∈ matGauss n n K) (a : LocalChar K) (k : maxK n K) :
    ∃ I, IsZ P a (fun x => W (k.val * x)) I ∧
      IsZ (matFT ψ P) a⁻¹ (fun x => W (k.val * contragredient x))
        (Mer.reflect 1 ((twistGamma χ a).val * I)) := by
  obtain ⟨I, hi, hj⟩ := eval_fe h hc (left_mem k.prop hp) a
  refine ⟨_, hi.compact k.prop, ?_⟩
  rw [matFT_left TriAux.std k.prop] at hj
  have hj' := hj.compact (contragredient_mem_maxK k.prop)
  simp only [Function.comp_apply, map_mul contragredient, contragredient_contragredient] at hj'
  rw [← map_inv, det_contragredient, ContinuousMonoidHom.inv_apply, map_inv a, inv_inv] at hj'
  rw [mul_left_comm, map_mul, Mer.reflect_const]
  exact hj'

end OAI.NumberTheory.Langlands.ArchRS.GJ
