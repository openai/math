module

public import OAI.NumberTheory.Langlands.AG.QC.Linear
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Algebra.Category.ModuleCat.Colimits
import OAI.Algebra.Langlands.Res
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Colimits of QC modules

Small colimits exist and are pointwise. Thus preserved by pullback and by
evaluation. This is because base change of modules preserves colimits;
we use its universal property via semilinear maps.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.QC.Colimits

open Algebra.Langlands

variable {A B : Type} [CommRing A] [CommRing B]
variable {J : Type} [SmallCategory J] {F : J ⥤ ModuleCat.{0} A} {c : Cocone F}
variable {σ : A →+* B} {P : Type} [AddCommGroup P] [Module B P]

lemma ext (h : IsColimit c) {f g : c.pt →ₛₗ[σ] P}
    (e : ∀ j m, f (c.ι.app j m) = g (c.ι.app j m)) :
    f = g := by
  have H : ModuleCat.ofHom (Res.lift f) = ModuleCat.ofHom (Res.lift g) :=
    h.hom_ext fun j => ModuleCat.hom_ext (LinearMap.ext (e j))
  exact LinearMap.ext fun m => congrArg (fun a => a.hom m) H

lemma desc (h : IsColimit c) (f : ∀ j, F.obj j →ₛₗ[σ] P)
    (w : ∀ ⦃i j⦄ (a : i ⟶ j) m, f j (F.map a m) = f i m) :
    ∃ g : c.pt →ₛₗ[σ] P, ∀ j m, g (c.ι.app j m) = f j m := by
  let s : Cocone F := {
    pt := ModuleCat.of A (Res σ P)
    ι := {
      app := fun j => ModuleCat.ofHom (Res.lift (f j))
      naturality := fun _ _ a => ModuleCat.hom_ext (LinearMap.ext (w a))
    } }
  exact ⟨Res.val.comp (h.desc s).hom, fun j m =>
    congrArg (fun a => a.hom m) (h.fac s j)⟩

lemma bc (h : IsColimit c) {G : J ⥤ ModuleCat.{0} B} {d : Cocone G} (k : IsColimit d)
    (f : ∀ j, F.obj j →ₛₗ[σ] G.obj j) (hf : ∀ j, IsBC (f j))
    (w : ∀ ⦃i j⦄ (a : i ⟶ j) m, G.map a (f i m) = f j (F.map a m))
    {g : c.pt →ₛₗ[σ] d.pt} (e : ∀ j m, g (c.ι.app j m) = d.ι.app j (f j m)) :
    IsBC g := by
  intro P _ _ u
  let s j := (hf j).lift (u.comp (c.ι.app j).hom)
  have hs j m : s j (f j m) = u (c.ι.app j m) := (hf j).lift_apply _ _
  have nw {i j} (a : i ⟶ j) : (s j).comp (G.map a).hom = s i := by
    refine (hf i).ext fun m => ?_
    change s j (G.map a (f i m)) = _
    rw [w, hs, hs]
    exact congrArg (fun b => u (b.hom m)) (c.w a)
  obtain ⟨v, hv⟩ := desc k s (fun _ _ a => LinearMap.congr_fun (nw a))
  have eq : v.comp g = u :=
    ext h fun j m => by rw [LinearMap.comp_apply, e, hv, hs]
  refine ⟨v, LinearMap.congr_fun eq, fun v' hv' => ext k fun j m => ?_⟩
  rw [hv]
  have eq' : v'.comp (d.ι.app j).hom = s j :=
    (hf j).ext fun n => by
      change v' (d.ι.app j (f j n)) = _
      rw [← e, hv', hs]
  exact LinearMap.congr_fun eq' m

end OAI.NumberTheory.Langlands.AG.QC.Colimits

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}
variable {J : Type} [SmallCategory J] {F : J ⥤ QC X}

namespace Colimits

lemma exists_desc {c : Cocone F}
    (h : ∀ ⦃A⦄ (x : X A), IsColimit ((ev x).mapCocone c)) (s : Cocone F) :
    ∃! f : c.pt ⟶ s.pt, ∀ j, c.ι.app j ≫ f = s.ι.app j := by
  let g {A} (x : X A) : c.pt.obj x →ₗ[A] s.pt.obj x :=
    ((h x).desc ((ev x).mapCocone s)).hom
  have eq {A} (x : X A) j m : g x ((c.ι.app j).app x m) = (s.ι.app j).app x m :=
    congrArg (fun a => a.hom m) ((h x).fac ((ev x).mapCocone s) j)
  have nat {A B} {x : X A} {y} (φ : A ⟶ B) (e : X.map φ x = y) :
      (g y).comp (c.pt.mapL φ e) = (s.pt.mapL φ e).comp (g x) :=
    ext (h x) fun j m => by
      change g y (c.pt.map φ e ((c.ι.app j).app x m)) =
        s.pt.map φ e (g x ((c.ι.app j).app x m))
      erw [← Hom.naturality, eq, eq, Hom.naturality]
      rfl
  refine ⟨Hom.mk' g (fun φ e => LinearMap.congr_fun (nat φ e)),
    fun j => hom_ext fun _ x => eq x j, fun f hf => hom_ext fun _ x => ?_⟩
  have E : f.appL x = g x := ext (h x) fun j m =>
    (congrArg (fun a => a.app x m) (hf j)).trans (eq x j m).symm
  exact LinearMap.congr_fun E

variable (c : ∀ ⦃A⦄ (x : X A), Cocone (F ⋙ ev x))
variable (h : ∀ ⦃A⦄ (x : X A), IsColimit (c x))

include h in
lemma exists_map {x : X A} {y : X B} (φ : A ⟶ B) (e : X.map φ x = y) :
    ∃ g : (c x).pt →ₛₗ[φ.hom.toRingHom] (c y).pt,
      ∀ j m, g ((c x).ι.app j m) = (c y).ι.app j ((F.obj j).map φ e m) :=
  let f (j) : ((F ⋙ ev x).obj j) →ₛₗ[φ.hom.toRingHom] (c y).pt :=
    ((c y).ι.app j).hom.comp ((F.obj j).mapL φ e)
  desc (P := (c y).pt) (σ := φ.hom.toRingHom) (h x) f
    fun i j a m => by
      change (c y).ι.app j ((F.obj j).map φ e ((F.map a).app x m)) = _
      erw [← Hom.naturality]
      exact congrArg (fun b => b.hom ((F.obj i).map φ e m)) ((c y).w a)

set_option backward.isDefEq.respectTransparency.types false in
include h in
lemma exists_cocone_aux : ∃ d : Cocone F, ∀ ⦃A⦄ (x : X A), (ev x).mapCocone d = c x := by
  choose g w using fun (A B) (x : X A) (y : X B) => @exists_map _ _ _ A B _ _ _ c @h x y
  have id {A} (x : X A) : g A A x x (𝟙 _) (X.map_id _) = LinearMap.id :=
    ext (h x) fun _ _ => by rw [w, map_id]; rfl
  have comp {A B C} {x : X A} {y : X B} {z : X C}
      (φ : A ⟶ B) (ψ : B ⟶ C) e e' m :
      g B C y z ψ e' (g A B x y φ e m) =
        g A C x z (φ ≫ ψ) (by rw [X.map_comp, e, e']) m := by
    let : RingHomCompTriple φ.hom.toRingHom ψ.hom.toRingHom
        (φ ≫ ψ).hom.toRingHom := ⟨rfl⟩
    have ee : X.map (φ ≫ ψ) x = z := by rw [X.map_comp, e, e']
    have eq : g A C x z _ ee = (g B C y z ψ e').comp (g A B x y φ e) :=
      ext (h x) fun _ _ => by rw [LinearMap.comp_apply, w, w, w, map_map]
    exact LinearMap.congr_fun eq.symm m
  let M := QC.mk' (fun x => (c x).pt) (@g)
    (fun x => LinearMap.congr_fun (id x)) @comp
    (fun {_ _ x y} φ e => bc (h x) (h y) (fun j => (F.obj j).mapL φ e)
      (fun j => (F.obj j).isBC φ e) (fun _ _ a => (F.map a).naturality φ e)
      (w _ _ x y φ e))
  let d : Cocone F := {
    pt := M
    ι := {
      app := fun j => Hom.mk' (fun x => ((c x).ι.app j).hom)
        (fun φ e m => (w _ _ _ _ φ e j m).symm)
      naturality := fun _ _ a => hom_ext fun _ x m =>
        congrArg (fun b => b.hom m) ((c x).w a)
    }
  }
  exact ⟨d, fun _ _ => rfl⟩

end Colimits

lemma exists_pointwise_colimit (F : J ⥤ QC X) :
    ∃ c : Cocone F, ∀ ⦃A⦄ (x : X A), Nonempty (IsColimit ((ev x).mapCocone c)) := by
  obtain ⟨c, h⟩ := Colimits.exists_cocone_aux (F := F)
    (fun _ x => colimit.cocone _) (fun _ _ => colimit.isColimit _)
  exact ⟨c, fun _ x => by rw [h]; exact ⟨colimit.isColimit _⟩⟩

public section

/-- A pointwise colimit is a colimit. -/
def colimitOfEv {c : Cocone F}
    (h : ∀ ⦃A⦄ (x : X A), IsColimit ((ev x).mapCocone c)) : IsColimit c where
  desc s := (Colimits.exists_desc h s).choose
  fac s := (Colimits.exists_desc h s).choose_spec.1
  uniq s := (Colimits.exists_desc h s).choose_spec.2

instance : HasColimitsOfSize.{0, 0} (QC X) :=
  ⟨fun _ _ => ⟨fun F =>
    let ⟨c, h⟩ := exists_pointwise_colimit F
    ⟨⟨c, colimitOfEv (fun _ x => (h x).some)⟩⟩⟩⟩

instance (x : X A) : PreservesColimitsOfSize.{0, 0} (ev x) :=
  ⟨fun {_} _ => ⟨fun {F} =>
    let ⟨_, h⟩ := exists_pointwise_colimit F
    preservesColimit_of_preserves_colimit_cocone
      (colimitOfEv (fun _ y => (h y).some)) (h x).some⟩⟩

instance (f : X ⟶ Y) : PreservesColimitsOfSize.{0, 0} (pull f) :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun h =>
    ⟨colimitOfEv fun _ x => isColimitOfPreserves (ev (f.app x)) h⟩⟩⟩⟩

instance : HasFiniteColimits (QC X) := ⟨fun _ _ _ => inferInstance⟩
instance (x : X A) : PreservesFiniteColimits (ev x) := ⟨fun _ _ _ => inferInstance⟩
instance (f : X ⟶ Y) : PreservesFiniteColimits (pull f) := ⟨fun _ _ _ => inferInstance⟩

instance : HasFiniteBiproducts (QC X) := .of_hasFiniteCoproducts

end
end OAI.NumberTheory.Langlands.AG.QC
