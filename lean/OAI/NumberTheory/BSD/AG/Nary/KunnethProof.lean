module
public import OAI.NumberTheory.BSD.AG.Nary.Kunneth
public import OAI.NumberTheory.BSD.AG.Coh.GammaKunneth
import OAI.NumberTheory.BSD.AG.Nary.QCS
import OAI.NumberTheory.BSD.AG.VB.Dual
import OAI.NumberTheory.BSD.AG.Space.Cart
import OAI.NumberTheory.BSD.AG.Nary.ProductInduction
import OAI.NumberTheory.BSD.AG.Nary.Coherence

/-!
# Künneth for finite products

For sections of vector bundles, induct splitting off one factor,
using IsProd Künneth each time, and comparing tensor products via a
permutation of coordinates. Then deduce the Hom-space case using
internal Hom, and the line case.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG

open scoped TensorProduct

section Pi

open PiTensorProduct

variable (A : Type) [CommRing A] {I : Type} (M : I → Type*)
variable [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

private theorem splitPi (i : I) :
    ∃ e : PiTensorProduct A M ≃ₗ[A]
        M i ⊗[A] PiTensorProduct A (fun j : {j // j ≠ i} => M j),
      ∀ t : ∀ j, M j, e (tprod A t) = t i ⊗ₜ[A] tprod A (fun j : {j // j ≠ i} => t j) := by
  classical
  let eq := Equiv.sumCompl (fun j => j = i)
  let N := fun k => M (eq.symm.symm k)
  let sing := subsingletonEquiv (R := A) (s := fun j => N (.inl j)) ⟨i,rfl⟩
  let e := (reindex A M eq.symm).trans ((tmulEquivDep A N).symm.trans
    (TensorProduct.congr sing (.refl ..)))
  refine ⟨e, fun t => ?_⟩
  change e (tprod A t) = t (eq.symm.symm (.inl ⟨i, rfl⟩)) ⊗ₜ[A]
    tprod A (fun j => t (eq.symm.symm (.inr j)))
  dsimp only [e]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, reindex_tprod,
    tmulEquivDep_symm_apply, TensorProduct.congr_tmul]
  dsimp only [sing]
  rw [subsingletonEquiv_apply_tprod]
  rfl

end Pi

section

open PiTensorProduct
open VB (prodTensor)

variable {K : Type} [Field K]
variable {P Q : Space} [Over K P] [Over K Q]

variable {I : Type} [Fintype I] {X : I → Space} [∀ i, Over K (X i)]

private theorem stepAux [GammaKunneth] {Y : Space} [Over K Y] [QCS Y] [QCS Q]
    (a : Hom P Y) (b : Hom P Q)
    (ab : IsProd K a b)
    (q : ∀ i, Hom Q (X i)) (hq : VBKunneth K q)
    (p : ∀ i, Hom P (X i)) (hp : p = fun i => (q i).comp b)
    (U : VB Y) (E : ∀ i, VB (X i)) :
    ∃ e : U.Γ ⊗[K] PiTensorProduct K (fun i => (E i).Γ) ≃ₗ[K]
        ((U.pull a).tensor (prodTensor (fun i => (E i).pull (p i)))).Γ,
      ∀ (s : U.Γ) (t : ∀ i, (E i).Γ) (j k),
        (e (s ⊗ₜ[K] tprod K t)).val (j,k) =
          a.val (s.val j) * ∏ i, (p i).val ((t i).val (k i)) := by
  subst p
  let V := prodTensor (fun i => (E i).pull (q i))
  obtain ⟨e, he⟩ := GammaKunneth.vb K ab.left ab.right ab.cart U V
  let e' := (TensorProduct.congr (.refl K U.Γ) (hq.equiv E)).trans e
  refine ⟨e', fun s t j k => ?_⟩
  change (e' (s ⊗ₜ[K] tprod K t)).val (j,k) = _
  dsimp only [e']
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    he, hq.equiv_tprod, map_prod]
  rfl

private theorem permute {U V : VB P} (f : VB.FramePerm U V) :
    ∃ e : V.Γ ≃ₗ[K] U.Γ, ∀ s i, (e s).val i = s.val (f.e i) :=
  ⟨f.iso.Γ.symm.restrictScalars K, f.inv_Γ⟩

private theorem step [GammaKunneth] [∀ i, QCS (X i)] [QCS Q]
    (p : ∀ i, Hom P (X i)) (i : I) [DecidableEq I]
    (q : ∀ j : {j // j ≠ i}, Hom Q (X j))
    (b : Hom P Q) (ab : IsProd K (p i) b) (hq : VBKunneth K q)
    (hp : ∀ j, (q j).comp b = p j) :
    VBKunneth K p := by
  intro E
  let U := fun j => (E j).pull (p j)
  obtain ⟨e₁, h₁⟩ := splitPi K (fun j => (E j).Γ) i
  obtain ⟨e₂, h₂⟩ := stepAux _ b ab q hq (fun j => p j)
    (funext fun j => (hp j).symm) (E i) (fun j => E j)
  obtain ⟨e₃, h₃⟩ := permute (K := K) (VB.prodTensorSplitPerm i U)
  refine ⟨(e₁.trans e₂).trans e₃, fun s k => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₁, h₃]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  exact h₂ (s i) (fun j => s j) (k i) (fun j => k j)

private theorem base_bijective (h : (base K P).IsIso) :
    Function.Bijective (algebraMap K (O P)) :=
  h.bijective_reg.comp (Spec.equiv K).bijective

private theorem emptyVB [IsEmpty I] (p : ∀ i, Hom P (X i)) (e : IsPi K p) :
    VBKunneth K p := by
  intro E
  let V := fun i => (E i).pull (p i)
  let e₁ := isEmptyEquiv (R := K) (s := fun i => (E i).Γ) I
  let e₂ := LinearEquiv.ofBijective (Algebra.linearMap K (O P)) (base_bijective e.empty)
  have h₂ : e₂ 1 = 1 := map_one (algebraMap K (O P))
  let e₃ := (((VB.trivΓEquiv P Unit).trans
    (LinearEquiv.funUnique ..)).restrictScalars K).symm
  have h₃ : (e₃ 1).val () = 1 := rfl
  obtain ⟨e₄, h₄⟩ := permute (K := K) (VB.prodTensorEmptyPerm V)
  refine ⟨((e₁.trans e₂).trans e₃).trans e₄, fun s j => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    show e₁ (tprod K s) = 1 from isEmptyEquiv_apply_tprod .., h₂, h₄,
    Fintype.prod_empty]
  exact h₃

private theorem sectionsKunneth [GammaKunneth]
    [∀ i, QCS (X i)] {p : ∀ i, Hom P (X i)} (e : IsPi K p) :
    VBKunneth K p := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing P I with
  | h n ih =>
    classical
    cases isEmpty_or_nonempty I with
    | inl hem => exact emptyVB p e
    | inr hne =>
      obtain ⟨i⟩ := hne
      let Y := fun j : {j // j ≠ i} => X j
      have tail := RelPi.isPi K Y
      have := tail.qcs
      obtain ⟨b, ab, hp⟩ := e.split i tail
      exact step p i (RelPi.proj K Y) b ab
        (ih _ ((IsPi.card_tail_lt i).trans_eq hn) tail rfl) hp

private theorem linesKunneth {p : ∀ i, Hom P (X i)} (h : VBKunneth K p) :
    LineKunneth K p := by
  have lineΓ {Y : Space} [Over K Y] (L : Line Y) :
      ∃ e : L.Γ ≃ₗ[K] L.vb.Γ, ∀ s, (e s).val () = s.val :=
    ⟨L.ΓEquiv.symm.restrictScalars K, fun _ => rfl⟩
  intro L
  let M := fun i => (L i).pull (p i)
  let V := fun i => (L i).vb
  choose f hf using fun i => lineΓ (L i)
  obtain ⟨g, hg⟩ := lineΓ (∑ i, M i)
  let perm : VB.FramePerm (∑ i, M i).vb (prodTensor (fun i => (V i).pull (p i))) :=
    (VB.prodTensorLinePerm M).symm
  obtain ⟨e, he⟩ := permute (K := K) perm
  refine ⟨(((PiTensorProduct.congr f).trans (h.equiv V)).trans e).trans g.symm,
    fun s => ?_⟩
  rw [← hg, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, PiTensorProduct.congr_tprod, he,
    h.equiv_tprod]
  exact Finset.prod_congr rfl fun i _ => congrArg (p i).val (hf i (s i))

private def homPerm (U V : I → VB P) :
    VB.FramePerm ((prodTensor U).hom (prodTensor V))
      (prodTensor (fun i => (U i).hom (V i))) where
  e :=
    { toFun := fun j i => ⟨j.1 i, j.2 i⟩
      invFun := fun j => ⟨fun i => (j i).1, fun i => (j i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  frame p x y := by
    change _ = ((prodTensor V).frame p).val x.1 y.1 *
      (((prodTensor U).frame p)⁻¹).val y.2 x.2
    simp only [VB.prodTensor_frame, VB.prodTensor_inv_frame, Tensor.mat_apply]
    exact Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun i => ((V i).frame p).val (x.1 i) (y.1 i))
      (g := fun i => (((U i).frame p)⁻¹).val (y.2 i) (x.2 i))

private theorem homsKunneth {p : ∀ i, Hom P (X i)} (hp : ∀ i, (p i).IsOver K)
    (h : VBKunneth K p) :
    HomKunneth K p := by
  have homΓ {Y : Space} [Over K Y] (U V : VB Y) :
      ∃ e : (U ⟶ᵥ V) ≃ₗ[K] (U.hom V).Γ, ∀ f i j, (e f).val (i,j) = f.mat i j :=
    ⟨(U.homEquiv V).restrictScalars K, fun _ _ _ => rfl⟩
  refine ⟨hp, ?_⟩
  intro U V
  let W := fun i => (U i).hom (V i)
  let U' := fun i => (U i).pull (p i)
  let V' := fun i => (V i).pull (p i)
  choose f hf using fun i => homΓ (U i) (V i)
  obtain ⟨g, hg⟩ := homΓ (prodTensor U') (prodTensor V')
  let perm : VB.FramePerm ((prodTensor U').hom (prodTensor V'))
      (prodTensor (fun i => (W i).pull (p i))) :=
    homPerm U' V'
  obtain ⟨e, he⟩ := permute (K := K) perm
  refine ⟨(((PiTensorProduct.congr f).trans (h.equiv W)).trans e).trans g.symm,
    fun m => ?_⟩
  apply VB.Hom.mat_injective
  refine Matrix.ext fun j k => ?_
  rw [← hg, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod, he,
    h.equiv_tprod, VB.Hom.prodTensor_mat, Tensor.mat_apply]
  exact Finset.prod_congr rfl fun i _ => congrArg (p i).val (hf i (m i) (j i) (k i))

end

public theorem finiteKunneth [GammaKunneth] : FiniteKunneth where
  formula e :=
    have h := sectionsKunneth e
    ⟨h, homsKunneth e.over h, linesKunneth h⟩

end OAI.NumberTheory.BSD.AG
