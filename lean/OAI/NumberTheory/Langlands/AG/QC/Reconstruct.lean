module

public import OAI.NumberTheory.Langlands.AG.QC.BoxTensor
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Reconstruction lemma

Suppose sections of `M` are determined by finitely many affine points.
Then sections commute with external tensoring by an arbitrary vector space:
natural families in `M(x) ⊗[k] V` are evaluations of tensors in
`M.Sec ⊗[k] V`, by expanding in a basis.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open scoped ModuleCat.Algebra TensorProduct
open TensorProduct (equivFinsuppOfBasisRight)

namespace QC

variable {k : Type} [Field k] {X : Space k} {M : QC X}
  {V : Type*} [AddCommGroup V] [Module k V]

private lemma coeff_map {I U W : Type*} [DecidableEq I]
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (b : Module.Basis I k V) (f : U →ₗ[k] W) (t : U ⊗[k] V) (i : I) :
    equivFinsuppOfBasisRight b (TensorProduct.map f LinearMap.id t) i =
      f (equivFinsuppOfBasisRight b t i) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp [ha, hb]
  | tmul => simp

public lemma evalTensor_ext {s t : M.Sec ⊗[k] V}
    (h : ∀ A (x : X A),
      TensorProduct.map (M.evalBase x) LinearMap.id s =
      TensorProduct.map (M.evalBase x) LinearMap.id t) : s = t := by
  classical
  let b := Module.Free.chooseBasis k V
  apply (equivFinsuppOfBasisRight b).injective
  refine Finsupp.ext fun i => Sec.ext fun A x => ?_
  change M.evalBase x (equivFinsuppOfBasisRight b s i) =
    M.evalBase x (equivFinsuppOfBasisRight b t i)
  rw [← coeff_map, ← coeff_map, h A x]

public lemma FiniteDetection.exists_evalTensor (h : M.FiniteDetection)
    (t : ∀ {A} (x : X A), M.obj x ⊗[k] V)
    (ht : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y),
      TensorProduct.map (M.mapBase φ e) LinearMap.id (t x) = t y) :
    ∃ s : M.Sec ⊗[k] V, ∀ A (x : X A),
      TensorProduct.map (M.evalBase x) LinearMap.id s = t x := by
  classical
  let I := Module.Free.ChooseBasisIndex k V
  let b : Module.Basis I k V := Module.Free.chooseBasis k V
  let u : I → M.Sec := fun i => {
    eval x := equivFinsuppOfBasisRight b (t x) i
    naturality := by
      intro A B x y φ e
      change M.mapBase φ e (equivFinsuppOfBasisRight b (t x) i) = _
      rw [← coeff_map, ht φ e]
  }
  have hu : (Function.support u).Finite := by
    obtain ⟨ι, _, R, p, hp⟩ := h
    let S (j : ι) : Finset I := (equivFinsuppOfBasisRight b (t (p j))).support
    refine (Set.finite_iUnion (fun j => (S j).finite_toSet)).subset ?_
    intro i hi
    by_contra h'
    apply hi
    refine hp (u i) fun j => ?_
    have : i ∉ S j := fun hm => h' (Set.mem_iUnion.mpr ⟨j, hm⟩)
    exact Finsupp.notMem_support_iff.mp this
  let v : I →₀ M.Sec := ⟨hu.toFinset, u, fun _ => hu.mem_toFinset⟩
  refine ⟨(equivFinsuppOfBasisRight b).symm v, fun A x => ?_⟩
  apply (equivFinsuppOfBasisRight b).injective
  refine Finsupp.ext fun i => ?_
  rw [coeff_map, LinearEquiv.apply_symm_apply]
  rfl

public lemma evalTensor_ext' {s t : V ⊗[k] M.Sec}
    (h : ∀ A (x : X A),
      TensorProduct.map LinearMap.id (M.evalBase x) s =
      TensorProduct.map LinearMap.id (M.evalBase x) t) : s = t := by
  apply (TensorProduct.comm k _ _).injective
  apply evalTensor_ext
  intro A x
  rw [TensorProduct.map_comm, TensorProduct.map_comm, h A x]

public lemma FiniteDetection.exists_evalTensor' (h : M.FiniteDetection)
    (t : ∀ {A} (x : X A), V ⊗[k] M.obj x)
    (ht : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y),
      TensorProduct.map LinearMap.id (M.mapBase φ e) (t x) = t y) :
    ∃ s : V ⊗[k] M.Sec, ∀ A (x : X A),
      TensorProduct.map LinearMap.id (M.evalBase x) s = t x := by
  obtain ⟨s, hs⟩ := h.exists_evalTensor (fun x => TensorProduct.comm _ _ _ (t x)) (by
    intro A B x y φ e
    rw [TensorProduct.map_comm, ht φ e])
  exact ⟨TensorProduct.comm _ _ _ s, fun A x => by rw [TensorProduct.map_comm, hs]; simp⟩

variable {Y : Space k} {N : QC Y}

public lemma evalTensor₂_ext {s t : M.Sec ⊗[k] N.Sec}
    (h : ∀ A B (x : X A) (y : Y B),
      TensorProduct.map (M.evalBase x) (N.evalBase y) s =
      TensorProduct.map (M.evalBase x) (N.evalBase y) t) : s = t := by
  apply evalTensor_ext
  intro A x
  apply evalTensor_ext'
  intro B y
  rw [TensorProduct.map_map, TensorProduct.map_map]
  exact h A B x y

private lemma mapBase_id (M : QC X) {A} (x : X A) :
    M.mapBase (𝟙 A) (X.map_id x) = LinearMap.id := LinearMap.ext (M.map_id x)

public lemma FiniteDetection.exists_evalTensor₂
    (hm : M.FiniteDetection) (hn : N.FiniteDetection)
    (t : ∀ {A B} (x : X A) (y : Y B), M.obj x ⊗[k] N.obj y)
    (ht : ∀ {A A' B B'} {x : X A} {x' : X A'} {y : Y B} {y' : Y B'}
      (φ : A ⟶ A') (ψ : B ⟶ B') (e : X.map φ x = x') (d : Y.map ψ y = y'),
      TensorProduct.map (M.mapBase φ e) (N.mapBase ψ d) (t x y) = t x' y') :
    ∃ s : M.Sec ⊗[k] N.Sec, ∀ A B (x : X A) (y : Y B),
      TensorProduct.map (M.evalBase x) (N.evalBase y) s = t x y := by
  choose u hu using fun B (y : Y B) =>
    hm.exists_evalTensor (fun x => t x y) (fun φ e => by
      rw [← mapBase_id N y, ht φ _ e])
  obtain ⟨s, hs⟩ := hn.exists_evalTensor' (fun y => u _ y) (by
    intro B B' y y' ψ d
    apply evalTensor_ext
    intro A x
    rw [hu, ← ht (𝟙 A) ψ (X.map_id x) d, mapBase_id,
      ← hu B y A x, TensorProduct.map_map, TensorProduct.map_map]
    rfl)
  refine ⟨s, fun A B x y => ?_⟩
  rw [← hu B y A x, ← hs B y, TensorProduct.map_map]
  rfl

end QC
end OAI.NumberTheory.Langlands.AG
