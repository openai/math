module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Base change to a completion

For a place `v` of `K`, the field `L` tensored up to `v.Completion` is
the product of its completions above `v`.

Also includes weak approximation (`Place.denseRange_pi`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]

namespace Place

section WeakApproximation
open NumberField

private lemma abs_inf (v : IPlace K) :
    (Place.infinite v).abs = v.toInfinite.1 :=
  DFunLike.ext _ _ v.abs_eq

lemma isNontrivial_abs (v : Place K) : v.abs.IsNontrivial := by
  cases v with
  | finite v =>
    refine ⟨(v.p.val : K), Nat.cast_ne_zero.mpr v.p.property.ne_zero, ?_⟩
    exact ((v.abs_lt_one_iff_mem _).mpr v.p_mem).ne
  | infinite v =>
    rw [abs_inf]
    exact v.toInfinite.isNontrivial

private lemma not_isEquiv_abs (v : FPlace K) (w : IPlace K) :
    ¬ v.abs.IsEquiv w.abs := by
  intro e
  have h : v.abs (v.p.val : K) < 1 := (v.abs_lt_one_iff_mem _).mpr v.p_mem
  rw [e.lt_one_iff, w.abs_natCast] at h
  exact (not_lt_of_ge (by exact_mod_cast v.p.property.one_lt.le)) h

lemma isEquiv_abs_iff {v w : Place K} : v.abs.IsEquiv w.abs ↔ v = w := by
  refine ⟨?_, by rintro rfl; exact .rfl⟩
  cases v <;> cases w <;> intro h
  · rename_i v w
    apply congrArg finite
    apply FPlace.asIdeal_injective
    ext x
    rw [← v.abs_lt_one_iff_mem, ← w.abs_lt_one_iff_mem]
    exact h.lt_one_iff
  · exact (not_isEquiv_abs _ _ h).elim
  · exact (not_isEquiv_abs _ _ h.symm).elim
  · apply congrArg infinite
    rw [← IPlace.toInfinite_inj, InfinitePlace.eq_iff_isEquiv, ← abs_inf, ← abs_inf]
    exact h

/-- Weak approximation. -/
lemma denseRange_pi {I : Type*} [Finite I] (v : I → Place K) (hv : Function.Injective v) :
    DenseRange (fun x i => algebraMap K (v i).Completion x) := by
  have hd := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial_abs)
    (fun _ _ h e => h (hv (isEquiv_abs_iff.mp e)))
  let f (i) : WithAbs (v i).abs →+* (v i).Completion :=
    (algebraMap K _).comp (WithAbs.equiv _).toRingHom
  have hc (i) : Continuous (f i) :=
    (AddMonoidHomClass.isometry_of_norm (f i) (fun _ => rfl)).continuous
  have hf (i) : DenseRange (f i) := by
    refine Dense.mono ?_ (v i).dense
    rintro _ ⟨x,h⟩
    exact ⟨(WithAbs.equiv _).symm x,h⟩
  exact (DenseRange.piMap hf).comp hd
    (continuous_pi (fun i => (hc i).comp (continuous_apply i)))

end WeakApproximation

open scoped TensorProduct

variable {v : Place K}

namespace IsCompletionTower

variable {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)

/-- Canonical map to the completion at a single place above `v`. -/
def tensorMap : v.Completion ⊗[K] L →ₐ[v.Completion] w.Completion :=
  letI := w.baseAlg K
  have := w.baseAlg_tower K
  have := h.scalarTower
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom K L _)
    (fun _ _ => Commute.all ..)

lemma tensorMap_tmul (x : v.Completion) (y : L) :
    h.tensorMap (x ⊗ₜ[K] y) =
      algebraMap v.Completion _ x * algebraMap L _ y := by
  let := w.baseAlg K
  have := w.baseAlg_tower K
  have := h.scalarTower
  exact Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all ..) _ _

lemma tensorMap_surjective : Function.Surjective h.tensorMap := by
  intro z
  refine w.dense.induction_on (p := fun z => z ∈ Set.range h.tensorMap) z
    (h.tensorMap.toLinearMap.range.closed_of_finiteDimensional) ?_
  intro y
  exact ⟨1 ⊗ₜ[K] y, by rw [tensorMap_tmul, map_one, one_mul]⟩

end IsCompletionTower

variable {I : Type*} (w : I → Place L)
  [∀ i, NormedAlgebra v.Completion (w i).Completion]
  (h : ∀ i, v.IsCompletionTower (w i))
  (hinj : Function.Injective w)
  (hsur : ∀ w', w'.below K = v → w' ∈ Set.range w)

include hinj hsur in
lemma bijective_tensorMap :
    Function.Bijective (AlgHom.pi (fun i => (h i).tensorMap)) := by
  let e : I ≃ {w' : Place L // w'.below K = v} :=
    Equiv.ofBijective (fun i => ⟨w i,(h i).below⟩) ⟨
      fun _ _ h => hinj (congrArg Subtype.val h),
      by rintro ⟨w',hw'⟩; obtain ⟨i,rfl⟩ := hsur _ hw'; exact ⟨i,rfl⟩⟩
  let := Fintype.ofEquiv _ e.symm
  have hfd (i) := (h i).finiteDimensional
  let f := (AlgHom.pi (fun i => (h i).tensorMap)).toLinearMap
  have hs : Function.Surjective f := by
    intro z
    refine (denseRange_pi w hinj).induction_on (p := fun z => z ∈ f.range) z
      f.range.closed_of_finiteDimensional ?_
    intro y
    refine ⟨1 ⊗ₜ[K] y, funext fun i => ?_⟩
    exact ((h i).tensorMap_tmul _ _).trans (by rw [map_one, one_mul])
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_ (f := f)).mpr hs, hs⟩
  rw [Module.finrank_baseChange, Module.finrank_pi_fintype, ← v.sum_relDegree L]
  exact (Fintype.sum_equiv e _ _ (fun i => (h i).finrank)).symm

/-- Completion tensor decomposition. `w` enumerates the places over `v`. -/
def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ i, (w i).Completion :=
  AlgEquiv.ofBijective _ (bijective_tensorMap w h hinj hsur)

lemma tensorEquiv_apply (x) (i) :
    tensorEquiv w h hinj hsur x i = (h i).tensorMap x := rfl

lemma tensorEquiv_tmul (x : v.Completion) (y : L) (i : I) :
    tensorEquiv w h hinj hsur (x ⊗ₜ[K] y) i =
      algebraMap v.Completion _ x * algebraMap L _ y :=
  (h i).tensorMap_tmul x y

end Place

open scoped TensorProduct

namespace FPlace

lemma denseRange_pi {I : Type*} [Finite I] (v : I → FPlace K) (hv : Function.Injective v) :
    DenseRange (fun x i => algebraMap K (v i).Completion x) :=
  Place.denseRange_pi (fun i => .finite (v i)) (fun _ _ h => hv (Place.finite.inj h))

variable {v : FPlace K} {I : Type*} (w : I → FPlace L)
  [∀ i, NormedAlgebra v.Completion (w i).Completion]
  (h : ∀ i, v.IsCompletionTower (w i))
  (hinj : Function.Injective w)
  (hsur : ∀ w', w'.below K = v → w' ∈ Set.range w)

def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ i, (w i).Completion :=
  Place.tensorEquiv (v := .finite v) (fun i => .finite (w i)) h
    (fun _ _ e => hinj (Place.finite.inj e))
    (by
      intro z hz
      cases z with
      | finite z => obtain ⟨i,rfl⟩ := hsur z (Place.finite.inj hz); exact ⟨i,rfl⟩
      | _ => cases hz)

lemma tensorEquiv_apply (x) (i) :
    tensorEquiv w h hinj hsur x i = (h i).tensorMap x := rfl

lemma tensorEquiv_tmul (x : v.Completion) (y : L) (i : I) :
    tensorEquiv w h hinj hsur (x ⊗ₜ[K] y) i =
      algebraMap v.Completion _ x * algebraMap L _ y :=
  (h i).tensorMap_tmul x y

end FPlace

namespace IPlace

lemma denseRange_pi {I : Type*} [Finite I] (v : I → IPlace K) (hv : Function.Injective v) :
    DenseRange (fun x i => algebraMap K (v i).Completion x) :=
  Place.denseRange_pi (fun i => .infinite (v i)) (fun _ _ h => hv (Place.infinite.inj h))

variable {v : IPlace K} {I : Type*} (w : I → IPlace L)
  [∀ i, NormedAlgebra v.Completion (w i).Completion]
  (h : ∀ i, v.IsCompletionTower (w i))
  (hinj : Function.Injective w)
  (hsur : ∀ w', w'.below K = v → w' ∈ Set.range w)

def tensorEquiv : v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ i, (w i).Completion :=
  Place.tensorEquiv (v := .infinite v) (fun i => .infinite (w i)) h
    (fun _ _ e => hinj (Place.infinite.inj e))
    (by
      intro z hz
      cases z with
      | infinite z => obtain ⟨i,rfl⟩ := hsur z (Place.infinite.inj hz); exact ⟨i,rfl⟩
      | _ => cases hz)

lemma tensorEquiv_apply (x) (i) :
    tensorEquiv w h hinj hsur x i = (h i).tensorMap x := rfl

lemma tensorEquiv_tmul (x : v.Completion) (y : L) (i : I) :
    tensorEquiv w h hinj hsur (x ⊗ₜ[K] y) i =
      algebraMap v.Completion _ x * algebraMap L _ y :=
  (h i).tensorMap_tmul x y

end IPlace

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
