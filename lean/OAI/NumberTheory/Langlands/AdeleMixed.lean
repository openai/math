module

public import OAI.NumberTheory.Langlands.AdeleDecomposition
public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Archimedean adeles and mixed embeddings
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open InfinitePlace Langlands.NumberField.InfinitePlace mixedEmbedding

namespace ArchAdele

open Langlands

variable (K)

/-- Identification with mixed space. -/
def mixed : ArchAdele K ≃A[ℝ] mixedSpace K := by
  classical
  let f (x : ArchAdele K) : mixedSpace K :=
    (fun v => realCompEquiv _ v.property (x v), fun v => complexCompEquiv _ v.property (x v))
  let g (y : mixedSpace K) : ArchAdele K := fun v =>
    if h : v.IsReal then
      (realCompEquiv _ h).symm (y.1 ⟨v, h⟩)
    else
      let h' := not_isReal_iff_isComplex.mp h
      (complexCompEquiv _ h').symm (y.2 ⟨v, h'⟩)
  exact
    { toFun := f, invFun := g
      left_inv := by intro x; ext v; dsimp [f, g]; split <;> simp
      right_inv := by
        intro x
        apply Prod.ext
        · funext v
          simp [f, g, v.property]
        · funext v
          simp [f, g, not_isReal_iff_isComplex.mpr v.property]
      map_mul' := by simp [f, Pi.mul_def]
      map_add' := by simp [f, Pi.add_def]
      commutes' := by intro x; apply Prod.ext <;> funext v <;> simp [f, AlgHomClass.commutes]
      continuous_toFun := by unfold f; fun_prop
      continuous_invFun := by
        refine continuous_pi fun v => ?_
        unfold g
        split <;> fun_prop }

@[simp] theorem mixed_fst (x : ArchAdele K) (v : {v : InfinitePlace K // v.IsReal}) :
    (mixed K x).1 v = realCompEquiv _ v.property (x v) := by rfl

@[simp] theorem mixed_snd (x : ArchAdele K) (v : {v : InfinitePlace K // v.IsComplex}) :
    (mixed K x).2 v = complexCompEquiv _ v.property (x v) := by rfl

theorem mixed_algebraMap (x : K) :
    mixed K (algebraMap K _ x) = mixedEmbedding K x := by
  apply Prod.ext <;> funext v
  · simp [realCompEquiv_algebraMap]
  · simp [complexCompEquiv_apply]

@[simp] theorem normAtPlace_mixed (x : ArchAdele K) (v : InfinitePlace K) :
    normAtPlace v (mixed K x) = ‖x v‖ := by
  rcases v.isReal_or_isComplex with h|h
  · rw [normAtPlace_apply_of_isReal h, mixed_fst]
    exact (v.isometry_realCompEquiv h).norm_map_of_map_zero (map_zero _) _
  · rw [normAtPlace_apply_of_isComplex h, mixed_snd]
    exact (v.isometry_complexCompEquiv h).norm_map_of_map_zero (map_zero _) _

open Classical

@[simp] theorem norm_mixed (x : ArchAdele K) : ‖mixed K x‖ = ‖x‖ := by
  rw [Pi.norm_def x, ← coe_nnnorm (mixed K x), nnnorm_eq_sup_normAtPlace]
  exact congrArg _ (Finset.sup_congr rfl (fun v _ => NNReal.eq (normAtPlace_mixed _ _ v)))

theorem isometry_mixed : Isometry (mixed K) :=
  isometry_iff_dist_eq.mpr (fun _ _ => by rw [dist_eq_norm, ← map_sub, norm_mixed, ← dist_eq_norm])

theorem exists_integer_sub_le :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ArchAdele K, ∃ a : 𝓞 K, ‖x - algebraMap K _ a‖ ≤ R := by
  obtain ⟨R, hR, h⟩ := (ZSpan.fundamentalDomain_isBounded (latticeBasis K)).exists_pos_norm_le
  refine ⟨R, hR, fun x => ?_⟩
  obtain ⟨a, ha⟩ := (mem_span_latticeBasis K).mp
    (ZSpan.floor (latticeBasis K) (mixed K x)).property
  change mixedEmbedding K (a : K) = _ at ha
  refine ⟨a, ?_⟩
  rw [← norm_mixed, map_sub, mixed_algebraMap, ha]
  exact h _ (ZSpan.fract_mem_fundamentalDomain _ _)

end ArchAdele

namespace ArchIdele

variable (K)

/-- Identification with the units of mixed space. -/
def mixed : ArchIdele K ≃ₜ* (mixedSpace K)ˣ :=
  ContinuousMulEquiv.piUnits.symm.trans
    { Units.mapEquiv (ArchAdele.mixed K).toAlgEquiv.toMulEquiv with
      continuous_toFun := Continuous.units_map _ (ArchAdele.mixed K).continuous
      continuous_invFun := Continuous.units_map _ (ArchAdele.mixed K).symm.continuous }

@[simp] theorem mixed_val (x : ArchIdele K) :
    (mixed K x).val = ArchAdele.mixed K (fun v => (x v).val) := by rfl

theorem mixed_principal (x : Kˣ) :
    (mixed K (Idele.archPart K (Idele.principal K x))).val = mixedEmbedding K x := by
  rw [mixed_val]
  simpa using! (ArchAdele.mixed_algebraMap K x)

end ArchIdele

end OAI.NumberTheory.Langlands
