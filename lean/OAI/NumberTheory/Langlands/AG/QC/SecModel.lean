module

public import OAI.NumberTheory.Langlands.AG.QC.Spec
import Mathlib.Algebra.Module.Shrink

/-!
# Models of section modules

For X over Spec A and M : QC X, M.Sec has a natural A-module structure.
A `SecModel` is this module shrunk to `Type`, or an equivalent module
(useful for applications to pushforward).
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}


variable {B C : CommAlgCat.{0} k}

/-- Small model of the module of sections over an affine base. -/
structure SecModel (f : X ⟶ Spec A) (M : QC X) where
  /-- The module -/
  P : ModuleCat.{0} A
  /-- Bijection to sections -/
  sec : P ≃+ M.Sec
  /-- Evaluation is semilinear -/
  smul (a : A) (p : P) ⦃B⦄ (x : X B) :
    (sec (a • p)).eval x = (show A ⟶ B from f.app x).hom a • (sec p).eval x

/-- Multiplication by a scalar. -/
def Sec.scale (f : X ⟶ Spec A) (a : A) (s : M.Sec) : M.Sec where
  eval {B} x := (show A ⟶ B from f.app x).hom a • s.eval x
  naturality := by
    intro B C x y φ e
    subst y
    rw [M.map_smul', s.naturality, f.naturality]
    rfl

@[simp] lemma Sec.eval_scale (f : X ⟶ Spec A) (a : A) (s : M.Sec) (x : X B) :
    (scale f a s).eval x = (show A ⟶ B from f.app x).hom a • s.eval x := rfl

/-- Module structure on sections (use locally; depends on structure map). -/
@[instance_reducible]
def Sec.module (f : X ⟶ Spec A) (M : QC X) : Module A M.Sec :=
  letI : SMul A M.Sec := ⟨scale f⟩
  have h (a : A) (s : M.Sec) : a • s = scale f a s := rfl
  {
    one_smul := by intros; ext; simp [h]
    mul_smul := by intros; ext; simp [h, mul_smul]
    smul_zero := by intros; ext; simp [h]
    smul_add := by intros; ext; simp [h]
    add_smul := by intros; ext; simp [h, add_smul]
    zero_smul := by intros; ext; simp [h]
  }

namespace SecModel

variable {f : X ⟶ Spec A}

lemma nonempty (f : X ⟶ Spec A) (M : QC X) [Small.{0} M.Sec] :
    Nonempty (SecModel f M) := by
  let := Sec.module f M
  let e := Shrink.linearEquiv.{0} A M.Sec
  exact ⟨⟨ModuleCat.of A _, e.toAddEquiv,
    fun a p _ x => congrArg (·.eval x) (e.map_smul a p)⟩⟩

variable (S : SecModel f M)

/-- Evaluation as a semilinear map -/
def eval (x : X B) : S.P →ₛₗ[(show A ⟶ B from f.app x).hom.toRingHom] M.obj x where
  toFun p := (S.sec p).eval x
  map_add' _ _ := by simp
  map_smul' _ _ := S.smul _ _ _

lemma ext {p q : S.P} (h : ∀ ⦃B⦄ (x : X B), S.eval x p = S.eval x q) :
    p = q := S.sec.injective (Sec.ext @h)

@[simp] lemma eval_of_sec (x : X B) (s : M.Sec) :
    S.eval x (S.sec.symm s) = s.eval x :=
  congrArg (·.eval x) (S.sec.apply_symm_apply s)

@[simp] lemma sec_eval (x : X B) (p : S.P) :
    (S.sec p).eval x = S.eval x p := rfl

@[simp] lemma map_eval {x : X B} {y : X C} (φ : B ⟶ C) (h : X.map φ x = y) (p : S.P) :
    M.map φ h (S.eval x p) = S.eval y p :=
  (S.sec p).naturality φ h

/-- Map into a section model from sections. -/
def mkMap {V : Type} [AddCommGroup V] [Module B V] (σ : B →+* A)
    (u : V → M.Sec)
    (add : ∀ v w, u (v+w) = u v + u w)
    (smul : ∀ b v, u (b • v) = Sec.scale f (σ b) (u v)) :
    V →ₛₗ[σ] S.P where
  toFun v := S.sec.symm (u v)
  map_add' _ _ := by simp [add]
  map_smul' b v := S.ext fun _ x => by
    rw [smul, eval_of_sec, LinearMap.map_smulₛₗ, eval_of_sec]
    rfl

/-- Change model along an isomorphism -/
def via (e : M ≅ N) : SecModel f N where
  P := S.P
  sec := S.sec.trans {
    toFun := Sec.map e.hom
    invFun := Sec.map e.inv
    map_add' _ _ := by ext; simp
    left_inv _ := by ext; simp
    right_inv _ := by ext; simp
  }
  smul a p _ x := by
    change e.hom.app x (S.eval x (a • p)) = _
    rw [LinearMap.map_smulₛₗ, e.hom.app_smul]
    rfl

lemma eval_via (e : M ≅ N) (x : X B) (p : S.P) :
    (S.via e).eval x p = e.hom.app x (S.eval x p) := rfl

variable {g : Y ⟶ Spec B} {a : Y ⟶ X} {φ : A ⟶ B}

/-- Pullback on section models, semilinear over the map of base rings. -/
def restrict (T : SecModel g ((pull a).obj M)) (w : a ≫ f = g ≫ Spec.map φ) :
    S.P →ₛₗ[φ.hom.toRingHom] T.P :=
  T.mkMap _ (fun p => (S.sec p).pull a)
    (by intros; ext; simp; rfl)
    (by
      intro c p
      refine Sec.ext fun C y => ?_
      have e : f.app (a.app y) = φ ≫ g.app y := congrArg (·.app y) w
      rw [Sec.eval_pull, S.smul, Sec.eval_scale, Sec.eval_pull, e]
      rfl)

lemma eval_restrict (T : SecModel g ((pull a).obj M)) (w : a ≫ f = g ≫ Spec.map φ)
    (y : Y C) (p : S.P) :
    T.eval y (S.restrict T w p) = S.eval (a.app y) p :=
  T.eval_of_sec y ((S.sec p).pull a)

end SecModel
end OAI.NumberTheory.Langlands.AG.QC
