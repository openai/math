module

public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.ChangeMap

/-!
# QC modules on an affine

Evaluation at the universal point, an equivalence. The module
corresponding to `P : ModuleCat A` is `tilde P`.
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
variable {M N : QC (Spec A)}

/-- Extension from the universal point. -/
def specMap (M : QC (Spec A)) (x : A ⟶ B) :
    M.obj (𝟙 A) →ₛₗ[x.hom.toRingHom] M.obj x :=
  M.mapL x rfl

lemma specMap_isBC (M : QC (Spec A)) (x : A ⟶ B) : IsBC (M.specMap x) :=
  M.isBC _ _

@[simp] lemma specMap_id (m : M.obj (𝟙 A)) : M.specMap (𝟙 A) m = m :=
  M.map_id _ _

@[simp] lemma map_specMap {x : A ⟶ B} {y : A ⟶ C} (φ : B ⟶ C)
    (e : (Spec A).map φ x = y) (m : M.obj (𝟙 A)) :
    M.map φ e (M.specMap x m) = M.specMap y m := by
  subst y
  exact M.map_map _ _ _ _ _

@[simp] lemma Hom.app_specMap (f : M ⟶ N) (x : A ⟶ B) (m : M.obj (𝟙 A)) :
    f.app x (M.specMap x m) = N.specMap x (f.app (𝟙 A) m) :=
  f.naturality _ _ _

/-- Section from its value at the universal point -/
def specSec (m : M.obj (𝟙 A)) : M.Sec :=
  ⟨fun x => M.specMap x m, fun φ e => map_specMap φ e _⟩

@[simp] lemma specSec_eval (m : M.obj (𝟙 A)) (x : A ⟶ B) :
    (specSec m).eval x = M.specMap x m := rfl

lemma specMap_eval (s : M.Sec) (x : A ⟶ B) :
    M.specMap x (s.eval (𝟙 A)) = s.eval x :=
  s.naturality _ _

lemma spec_sec_ext {s t : M.Sec} (h : s.eval (𝟙 A) = t.eval (𝟙 A)) : s = t :=
  Sec.ext fun _ x => by erw [← specMap_eval, h, specMap_eval]

@[simp] lemma specSec_inverse (s : M.Sec) : specSec (s.eval (𝟙 A)) = s :=
  spec_sec_ext (specMap_id _)

lemma spec_hom_ext {f g : M ⟶ N}
    (h : ∀ m, f.app (𝟙 A) m = g.app (𝟙 A) m) : f = g := by
  refine hom_ext fun _ x m => ?_
  induction m using (M.specMap_isBC x).inductionOn with
  | mem => erw [f.app_specMap x, g.app_specMap x, h]
  | add _ _ h h' => simp [h, h']
  | smul _ _ h => simp [h]

section

variable {X : Space k} (a : X ⟶ Spec A) {L : QC X}
variable (u : ∀ {B} (x : X B),
  M.obj (𝟙 A) →ₛₗ[(show A ⟶ B from a.app x).hom.toRingHom] L.obj x)
variable (hu : ∀ {B C} {x : X B} {y} (φ : B ⟶ C)
  (e : X.map φ x = y) m, L.map φ e (u x m) = u y m)

include hu

/-- Define a map from an object pulled back from an affine. -/
def fromSpec : (pull a).obj M ⟶ L :=
  Hom.mk' (fun x => (M.specMap_isBC _).lift (u x)) (by
    intro B C x y φ e n
    have e' : (Spec A).map φ (a.app x) = a.app y := by rw [← a.naturality, e]
    change (M.specMap_isBC _).lift (u y) (M.map φ e' n) =
      L.map φ e ((M.specMap_isBC _).lift (u x) n)
    change (M.obj (a.app x) : Type) at n
    induction n using (M.specMap_isBC _).inductionOn with
    | mem => erw [map_specMap _ e', IsBC.lift_apply, IsBC.lift_apply, hu]
    | add _ _ h h' => simp only [map_add', map_add]; erw [h, h']
    | smul _ _ h => simp only [map_smul', map_smul]; erw [h])

lemma fromSpec_app (x : X B) (m : M.obj (𝟙 A)) :
    (fromSpec a u hu).app x (M.specMap (a.app x) m) = u x m :=
  (M.specMap_isBC _).lift_apply _ _

end

/-- Define a map by its value at the universal point. -/
def specHom (f : M.obj (𝟙 A) →ₗ[A] N.obj (𝟙 A)) : M ⟶ N :=
  fromSpec (M := M) (L := N) (𝟙 _) (fun x => (N.specMap x).comp f)
    (fun φ e m => map_specMap φ e (f m))

lemma specHom_specMap (f : M.obj (𝟙 A) →ₗ[A] N.obj (𝟙 A))
    (x : A ⟶ B) (m : M.obj (𝟙 A)) :
    (specHom f).app x (M.specMap x m) = N.specMap x (f m) :=
  (M.specMap_isBC x).lift_apply ((N.specMap x).comp f) m

@[simp] lemma specHom_app (f : M.obj (𝟙 A) →ₗ[A] N.obj (𝟙 A))
    (m : M.obj (𝟙 A)) : (specHom f).app (𝟙 A) m = f m := by
  simpa only [specMap_id] using specHom_specMap f (𝟙 A) m

variable (A) in
/-- Evaluation at the universal point -/
abbrev specEv : QC (Spec A) ⥤ ModuleCat.{0} A :=
  ev (𝟙 A : (Spec A) A)

instance : (specEv A).Faithful where
  map_injective h := spec_hom_ext (fun m => congrArg (fun f => f.hom m) h)

instance : (specEv A).Full where
  map_surjective f :=
    ⟨specHom f.hom, ModuleCat.hom_ext (LinearMap.ext (specHom_app _))⟩

namespace Tilde

variable (P : ModuleCat.{0} A)

def obj (x : A ⟶ B) : ModuleCat.{0} B :=
  .of B (Change x.hom.toRingHom P)

def inc (x : A ⟶ B) : P →ₛₗ[x.hom.toRingHom] obj P x :=
  toChange _ _

lemma inc_isBC (x : A ⟶ B) : IsBC (inc P x) := isBC_toChange _ _

variable {x : A ⟶ B} {y : A ⟶ C}

lemma comm {φ : B ⟶ C} (e : (Spec A).map φ x = y) :
    φ.hom.toRingHom.comp x.hom.toRingHom =
      y.hom.toRingHom.comp (RingHom.id _) :=
  congrArg (·.hom.toRingHom) (show x ≫ φ = y from e)

def map (φ : B ⟶ C) (e : (Spec A).map φ x = y) :
    obj P x →ₛₗ[φ.hom.toRingHom] obj P y :=
  Change.map (comm e) LinearMap.id

lemma map_inc (φ : B ⟶ C) (e : (Spec A).map φ x = y) (m : P) :
    map P φ e (inc P x m) = inc P y m :=
  Change.map_toChange (comm e) LinearMap.id m

lemma map_isBC (φ : B ⟶ C) (e : (Spec A).map φ x = y) :
    IsBC (map P φ e) :=
  IsBC.id.change (comm e)

end Tilde

/-- The quasi-coherent module associated to an A-module. -/
def tilde (P : ModuleCat.{0} A) : QC (Spec A) :=
  mk' (Tilde.obj P) (Tilde.map P)
    (fun {_} x m => by
      exact DFunLike.congr_fun
        (show Tilde.map P (𝟙 _) ((Spec A).map_id x) = (LinearMap.id : _ →ₗ[_] _) by
          exact (Tilde.inc_isBC P x).ext (fun _ => Tilde.map_inc ..)) m)
    (by
      intro B C D x y z φ ψ h h' m
      have : RingHomCompTriple φ.hom.toRingHom ψ.hom.toRingHom
          (φ ≫ ψ).hom.toRingHom := ⟨rfl⟩
      change ((Tilde.map P ψ h').comp (Tilde.map P φ h)) m = _
      refine DFunLike.congr_fun ((Tilde.inc_isBC P x).ext fun n => ?_) m
      erw [LinearMap.comp_apply, Tilde.map_inc, Tilde.map_inc, Tilde.map_inc])
    (Tilde.map_isBC P)

/-- Canonical map to a fiber -/
def toTilde (P : ModuleCat.{0} A) (x : A ⟶ B) :
    P →ₛₗ[x.hom.toRingHom] (tilde P).obj x :=
  Tilde.inc P x

lemma toTilde_isBC (P : ModuleCat.{0} A) (x : A ⟶ B) :
    IsBC (toTilde P x) :=
  Tilde.inc_isBC ..

@[simp] lemma map_toTilde {P : ModuleCat.{0} A} {x : A ⟶ B} {y : A ⟶ C}
    (φ : B ⟶ C) (h : (Spec A).map φ x = y) (m : P) :
    (tilde P).map φ h (toTilde P x m) = toTilde P y m :=
  Tilde.map_inc P φ h m

/-- Round-trip from modules -/
def equivTilde (P : ModuleCat.{0} A) : P ≃ₗ[A] (tilde P).obj (𝟙 A) :=
  LinearEquiv.ofBijective (show _ →ₗ[A] _ from toTilde P (𝟙 A))
    (IsBC.bijective_iff.mp (toTilde_isBC P (𝟙 A)))

lemma equivTilde_apply (P : ModuleCat.{0} A) (m : P) :
    equivTilde P m = toTilde P (𝟙 A) m := rfl

@[simp] lemma specMap_equivTilde (P : ModuleCat.{0} A) (x : A ⟶ B) (m : P) :
    (tilde P).specMap x (equivTilde P m) = toTilde P x m :=
  map_toTilde x (x := 𝟙 A) rfl m

instance : (specEv A).IsEquivalence where
  essSurj := ⟨fun P => ⟨tilde P, ⟨(equivTilde P).symm.toModuleIso⟩⟩⟩

end OAI.NumberTheory.Langlands.AG.QC
