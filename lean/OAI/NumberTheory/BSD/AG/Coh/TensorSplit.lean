module

public import OAI.NumberTheory.BSD.AG.Coh.BC
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Splitting and tensor tools

Convenient lemma suite to reason about additive functors of retracts of
finite sums. Also base change criteria for tensor products. These are
for Künneth and cohomology and base change.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG
open Function

variable {R S M M' ι : Type*} {N N' : ι → Type*}
  [CommRing R] [CommRing S] [Fintype ι]
  [AddCommGroup M] [AddCommGroup M']
  [∀ i, AddCommGroup (N i)] [∀ i, AddCommGroup (N' i)]
  [Module R M] [Module S M']
  [∀ i, Module R (N i)] [∀ i, Module S (N' i)]

def SumSplit (p : ∀ i, M →ₗ[R] N i) (q : ∀ i, N i →ₗ[R] M) : Prop :=
  ∑ i, (q i).comp (p i) = LinearMap.id

namespace SumSplit

variable {p : ∀ i, M →ₗ[R] N i} {q : ∀ i, N i →ₗ[R] M}
  {p' : ∀ i, M' →ₗ[S] N' i} {q' : ∀ i, N' i →ₗ[S] M'}

theorem sum (h : SumSplit p q) (x : M) : ∑ i, q i (p i x) = x := by
  simpa using LinearMap.congr_fun h x

theorem split (h : SumSplit p q) :
    ∃ r : (∀ i, N i) →ₗ[R] M, r.comp (LinearMap.pi p) = LinearMap.id := by
  refine ⟨∑ i, (q i).comp (LinearMap.proj i), LinearMap.ext fun x ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.sum_apply]
  exact h.sum x

theorem finite (h : SumSplit p q) (hf : ∀ i, Module.Finite R (N i)) :
    Module.Finite R M :=
  let ⟨r,hr⟩ := h.split
  .of_surjective r (fun x ↦ ⟨_,LinearMap.congr_fun hr x⟩)

theorem projective (h : SumSplit p q) (hf : ∀ i, Module.Projective R (N i)) :
    Module.Projective R M :=
  let ⟨_,hr⟩ := h.split
  have : Module.Projective R (∀ i, N i) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype ..)
  .of_split _ _ hr

theorem ext (h : SumSplit p q) {x y : M} (e : ∀ i, p i x = p i y) : x = y := by
  rw [← h.sum x, ← h.sum y]
  simp only [e]

theorem subsingleton (h : SumSplit p q) (hs : ∀ i, Subsingleton (N i)) :
    Subsingleton M :=
  ⟨fun _ _ ↦ h.ext (fun i ↦ (hs i).elim _ _)⟩

theorem bijective {σ : R →+* S} (h : SumSplit p q) (h' : SumSplit p' q')
    (f : M →ₛₗ[σ] M') (g : ∀ i, N i →ₛₗ[σ] N' i)
    (hp : ∀ i x, g i (p i x) = p' i (f x)) (hq : ∀ i x, f (q i x) = q' i (g i x))
    (hg : ∀ i, Bijective (g i)) : Bijective f := by
  constructor
  · exact fun x y e ↦ h.ext (fun i ↦ (hg i).1 (by rw [hp,hp,e]))
  · intro y
    choose x hx using fun i ↦ (hg i).2 (p' i y)
    exact ⟨∑ i, q i (x i), by simp only [map_sum,hq,hx,h'.sum]⟩

theorem lTensor (h : SumSplit p q) (T : Type*) [AddCommGroup T] [Module R T] :
    SumSplit (fun i ↦ (p i).lTensor T) (fun i ↦ (q i).lTensor T) := by
  simp only [SumSplit, ← LinearMap.lTensor_comp]
  have e := congrArg (LinearMap.lTensorHom T) h
  rw [map_sum] at e
  exact e.trans (LinearMap.lTensor_id _ _)

theorem baseChange (h : SumSplit p q) (T : Type*) [CommRing T] [Algebra R T] :
    SumSplit (fun i ↦ (p i).baseChange T) (fun i ↦ (q i).baseChange T) := by
  simp only [SumSplit, ← LinearMap.baseChange_comp]
  have e := congrArg (LinearMap.baseChangeHom R T M M) h
  rw [map_sum] at e
  exact e.trans (LinearMap.baseChange_id ..)

theorem restrictScalars (h : SumSplit p q) (T : Type*) [CommRing T]
    [Algebra T R] [Module T M] [∀ i, Module T (N i)]
    [IsScalarTower T R M] [∀ i, IsScalarTower T R (N i)] :
    SumSplit (fun i ↦ (p i).restrictScalars T) (fun i ↦ (q i).restrictScalars T) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  exact h.sum x

theorem bc {σ : R →+* S} (h : SumSplit p q) (h' : SumSplit p' q')
    (f : M →ₛₗ[σ] M') (g : ∀ i, N i →ₛₗ[σ] N' i)
    (hp : ∀ i x, g i (p i x) = p' i (f x)) (hq : ∀ i x, f (q i x) = q' i (g i x))
    (hg : ∀ i, BC (g i)) : BC f := by
  let := σ.toAlgebra
  apply (BC.iff_inflate (a := f)).mpr
  exact (h.baseChange S).bijective h' _ (fun i ↦ BC.inflate (g i))
    (fun i ↦ LinearMap.congr_fun (BC.inflate_natural _ _ (hp i)).symm)
    (fun i ↦ LinearMap.congr_fun (BC.inflate_natural _ _ (hq i)).symm)
    (fun i ↦ (hg i).bijective_inflate)

theorem pi_bijective (h : SumSplit p q)
    (diag : ∀ i x, p i (q i x) = x) (off : ∀ i j, i ≠ j → ∀ x, p i (q j x) = 0) :
    Bijective (LinearMap.pi p) := by
  refine ⟨fun _ _ e ↦ h.ext (congrFun e), fun y ↦ ⟨∑ i, q i (y i), funext fun i ↦ ?_⟩⟩
  rw [LinearMap.pi_apply, map_sum, Fintype.sum_eq_single i, diag]
  intro j hj
  exact off _ _ hj.symm _

end SumSplit
end OAI.NumberTheory.BSD.AG

namespace OAI.NumberTheory.BSD.AG.BC
open TensorProduct Function

variable {R S M N P M' N' P' : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module R M] [Module R N] [Module R P]
  [Module S M'] [Module S N'] [Module S P']

theorem tensor_product {σ : R →+* S} {a : M →ₛₗ[σ] M'} {b : N →ₛₗ[σ] N'} {c : P →ₛₗ[σ] P'}
    (ha : BC a) (hb : BC b)
    (e : M ⊗[R] N ≃ₗ[R] P) (e' : M' ⊗[S] N' ≃ₗ[S] P')
    (h : ∀ x y, c (e (x ⊗ₜ[R] y)) = e' (a x ⊗ₜ[S] b y)) : BC c := by
  let := σ.toAlgebra
  apply ((BC.equiv e).comp_iff c).mp
  let u := AlgebraTensorModule.distribBaseChange R S M N ≪≫ₗ
    TensorProduct.congr ha.isoTensor hb.isoTensor ≪≫ₗ e'
  refine (iff_inflate (a := _)).mpr ?_
  have hu : BC.inflate (c.comp e.toLinearMap) = u.toLinearMap := by
    apply (BC.bc_tensor (M ⊗[R] N) (algebraMap R S)).hom_ext
    intro x
    induction x with
    | add _ _ hi hj => rw [map_add, map_add, map_add, hi, hj]
    | tmul x y =>
      change BC.inflate _ (1 ⊗ₜ[R] (x ⊗ₜ[R] y)) = u (1 ⊗ₜ[R] (x ⊗ₜ[R] y))
      simp [u,h]
  rw [hu]
  exact u.bijective

/-- A tensor map with a scalar factor. -/
theorem bijective_tensor [Algebra R S] {a : M →ₛₗ[algebraMap R S] M'} (ha : BC a)
    (e : S ≃ₗ[R] N) (v : P ≃+ M') (f : M ⊗[R] N →ₗ[R] P)
    (h : ∀ x y, v (f (x ⊗ₜ[R] e y)) = y • a x) :
    Bijective f := by
  let u := TensorProduct.comm R S M ≪≫ₗ TensorProduct.congr (.refl R M) e
  have eq : (v ∘ f) ∘ u = ha.isoTensor := by
    funext x
    induction x with
    | add _ _ hi hj =>
      simp only [comp_apply,map_add] at *
      rw [hi, hj]
    | tmul s m => simp [u,h]
  rw [← v.bijective.of_comp_iff', ← u.bijective.of_comp_iff, eq]
  exact ha.isoTensor.bijective

end OAI.NumberTheory.BSD.AG.BC
