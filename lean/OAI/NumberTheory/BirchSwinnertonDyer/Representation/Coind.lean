module

public import OAI.NumberTheory.BirchSwinnertonDyer.RepBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Mackey
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Equivalences for coinduction

Here we give explicit versions (in the unbundled language) of transitivity,
restriction to a square, conjugation of the homomorphism, reciprocity and
the projection formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped RepNotation TensorProduct

namespace Representation
open _root_.Representation

variable {R G H K V W : Type*} [Group G] [Group H] [Group K]
    [AddCommMonoid V] [AddCommMonoid W]

section

variable [Semiring R] [Module R V] [Module R W]
    (φ : H →* G) (ψ : G →* K) {ρ : Representation R H V} {τ : Representation R H W}

@[simp] lemma coind_apply_apply (g : G) (x : coindV φ ρ) (t : G) :
    (coind φ ρ g x).1 t = x.1 (t * g) := rfl

def Equiv.coindEquiv (e : ρ ≃ᵣ τ) : coind φ ρ ≃ᵣ coind φ τ where
  toIntertwiningMap := coindMap φ e.toIntertwiningMap
  invFun := coindMap φ e.symm.toIntertwiningMap
  left_inv _ := Subtype.ext <| funext fun _ => e.symm_apply_apply _
  right_inv _ := Subtype.ext <| funext fun _ => e.apply_symm_apply _

@[simp] lemma Equiv.coindEquiv_apply (e : ρ ≃ᵣ τ) (x : coindV φ ρ) (t : G) :
    (e.coindEquiv φ x).1 t = e (x.1 t) := rfl

variable (ρ)

/-- Transitivity of coinduction. -/
def coindTrans :
    coind ψ (coind φ ρ) ≃ᵣ coind (ψ.comp φ) ρ where
  toFun x := ⟨fun t => (x.1 t).1 1, fun h t => by
    dsimp only [MonoidHom.comp_apply]
    rw [x.2, coind_apply_apply, one_mul]
    simpa only [mul_one] using (x.1 t).2 h 1⟩
  invFun y :=
    ⟨fun t => ⟨fun g => y.1 (ψ g * t), fun h g => by
      dsimp only
      rw [map_mul, mul_assoc]
      exact y.2 _ _⟩, fun g t => by
      ext u
      change y.1 _ = y.1 (ψ (u * g) * t)
      rw [map_mul, mul_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext t g
    change (x.1 (ψ g * t)).1 1 = _
    rw [x.2, coind_apply_apply, one_mul]
  right_inv y := by
    ext t
    change y.1 (ψ 1 * t) = _
    simp
  isIntertwining' _ := rfl

@[simp] lemma coindTrans_apply (x) (t) :
    (coindTrans φ ψ ρ x).1 t = (x.1 t).1 1 := rfl

@[simp] lemma coindTrans_symm_apply (y) (t) (g) :
    (((coindTrans φ ψ ρ).symm y).1 t).1 g = y.1 (ψ g * t) := rfl

/-- Coinduction along the identity. -/
def coindId : coind (.id H) ρ ≃ᵣ ρ where
  toFun x := x.1 1
  invFun v := ⟨fun h => ρ h v, fun h g => by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext <| funext fun g => by simpa using (x.2 g 1).symm
  right_inv v := by simp
  isIntertwining' g := LinearMap.ext fun x => by
    change x.1 (1 * g) = ρ g (x.1 1)
    simpa using x.2 g 1

@[simp] lemma coindId_apply (x) : coindId ρ x = x.1 1 := rfl

/-- Changing the homomorphism by conjugacy. -/
def coindConj (φ' : H →* G) (t : G) (ht : ∀ h, φ h * t = t * φ' h) :
    coind φ ρ ≃ᵣ coind φ' ρ where
  toFun x := ⟨fun g => x.1 (t * g), fun h g => by
    dsimp only
    rw [← mul_assoc, ← ht, mul_assoc, x.2]⟩
  invFun x := ⟨fun g => x.1 (t⁻¹ * g), fun h g => by
    dsimp only
    rw [← x.2]
    apply congrArg x.1
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← ht, mul_assoc, mul_inv_cancel_left]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := Subtype.ext <| funext fun g => congrArg x.1 (mul_inv_cancel_left _ _)
  right_inv x := Subtype.ext <| funext fun g => congrArg x.1 (inv_mul_cancel_left _ _)
  isIntertwining' g := LinearMap.ext fun x =>
    Subtype.ext <| funext fun u => congrArg x.1 (mul_assoc _ _ _)

@[simp] lemma coindConj_apply (φ' : H →* G) (t : G) (ht) (x) (g) :
    (coindConj φ ρ φ' t ht x).1 g = x.1 (t * g) := rfl

variable {E : Type*} [Group E]
    (a : E →* H) (b : K →* G) (φ' : E →* K)
    (comm : ∀ x, φ (a x) = b (φ' x))
    (sur : Function.Surjective b) (inj : Function.Injective φ)
    (ran : φ.range.comap b ≤ φ'.range)

include comm sur inj ran

lemma square_mackey :
    BSD.Common.IsMackey φ b (fun _ : Unit => a) (fun _ => φ') (fun _ => 1) where
  comm _ x := by simpa using comm x
  cover g := by
    obtain ⟨x, rfl⟩ := sur g
    exact ⟨1, (), x, by simp⟩
  disjoint _ _ _ _ _ := rfl
  lift h _ x hx := by
    have he : φ h = b x := by simpa using hx
    obtain ⟨y, rfl⟩ := ran (show x ∈ φ.range.comap b from ⟨h, he⟩)
    exact ⟨y, inj ((comm y).trans he.symm), rfl⟩

/-- Inflating a coinduction to a group mapping onto G. The image
condition says we have the full preimage of H upstairs. -/
def coindSquare :
    (coind φ ρ).pull b ≃ᵣ coind φ' (ρ.pull a) :=
  let s := square_mackey φ a b φ' comm sur inj ran
  .ofLinearEquiv ((s.equiv ρ).trans (.funUnique Unit _ _))
    (fun x f => s.equiv_comm ρ x f ())

@[simp] lemma coindSquare_apply (f) (x) :
    (coindSquare φ ρ a b φ' comm sur inj ran f).1 x = f.1 (b x) := by
  change f.1 (1 * b x) = _
  rw [one_mul]

end

variable [CommSemiring R] [Module R V] [Module R W]
    (φ : H →* G) (ρ : Representation R H V) (τ : Representation R G W)

/-- Frobenius reciprocity for coinduction. -/
def coindReciprocity :
    (τ →ᵣ coind φ ρ) ≃ₗ[R] (τ.pull φ →ᵣ ρ) where
  toFun f :=
    .ofLinearMap (LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ f.toLinearMap)
      (fun h w => by
        change (f (τ (φ h) w)).1 1 = ρ h ((f w).1 1)
        rw [f.comm, coind_apply_apply, ← (f w).2, one_mul, mul_one])
  invFun f :=
    .ofLinearMap ((LinearMap.pi fun g => f.toLinearMap ∘ₗ τ g).codRestrict _ (fun w h g => by
      change f (τ (φ h * g) w) = _
      rw [map_mul]
      exact f.comm h (τ g w)))
      (fun g w => Subtype.ext <| funext fun t => by
        change f (τ t (τ g w)) = f (τ (t * g) w)
        rw [map_mul]; rfl)
  left_inv f := DFunLike.ext _ _ fun w => Subtype.ext <| funext fun g => by
    change (f (τ g w)).1 1 = _
    rw [f.comm, coind_apply_apply, one_mul]
  right_inv f := DFunLike.ext _ _ fun w => by
    change f (τ 1 w) = f w
    rw [map_one]; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coindReciprocity_apply (f) (w) :
    coindReciprocity φ ρ τ f w = (f w).1 1 := rfl

@[simp] lemma coindReciprocity_symm_apply (f) (w) (g) :
    ((coindReciprocity φ ρ τ).symm f w).1 g = f (τ g w) := rfl

variable [φ.range.FiniteIndex] (inj : Function.Injective φ)
include inj

lemma exists_coind_projection :
    ∃ e : τ.tprod (coind φ ρ) ≃ᵣ coind φ ((τ.pull φ).tprod ρ),
      ∀ w x g, (e (w ⊗ₜ x)).1 g = τ g w ⊗ₜ x.1 g := by
  classical
  let I := G ⧸ φ.range
  let := Fintype.ofFinite I
  let t (i : I) := i.out⁻¹
  have ht : BSD.Common.IsTransversal φ t := .standard φ
  let m (i : I) := LinearMap.GeneralLinearGroup.toLinearEquiv (τ.asGroupHom (t i))
  let e : W ⊗[R] (coindV φ ρ) ≃ₗ[R] coindV φ ((τ.pull φ).tprod ρ) :=
    _root_.TensorProduct.congr (.refl _ _) (ht.equiv ρ inj) ≪≫ₗ
      _root_.TensorProduct.piRight R R W (fun _ : I => V) ≪≫ₗ
      LinearEquiv.piCongrRight (fun i => _root_.TensorProduct.congr (m i) (.refl _ _)) ≪≫ₗ
      (ht.equiv _ inj).symm
  have he (w : W) (x : coindV φ ρ) (g : G) :
      (e (w ⊗ₜ x)).1 g = τ g w ⊗ₜ x.1 g := by
    obtain ⟨h,i,rfl⟩ := ht.cover g
    dsimp only [e, LinearEquiv.trans_apply]
    rw [ht.equiv_symm_apply]
    change (τ (φ h) (τ (t i) w)) ⊗ₜ (ρ h (x.1 (t i))) = _
    rw [map_mul, x.2]; rfl
  refine ⟨.ofLinearEquiv e ?_, he⟩
  intro g y
  induction y with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul w x =>
    ext u
    change (e (τ g w ⊗ₜ coind φ ρ g x)).1 u = (e (w ⊗ₜ x)).1 (u * g)
    rw [he, he, map_mul]; rfl

/-- Projection formula for an injection of finite index. -/
def coindProjection :
    τ.tprod (coind φ ρ) ≃ᵣ coind φ ((τ.pull φ).tprod ρ) :=
  (exists_coind_projection φ ρ τ inj).choose

@[simp] lemma coindProjection_tmul (w : W) (x : coindV φ ρ) (g : G) :
    (coindProjection φ ρ τ inj (w ⊗ₜ x)).1 g = τ g w ⊗ₜ x.1 g :=
  (exists_coind_projection φ ρ τ inj).choose_spec w x g

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
