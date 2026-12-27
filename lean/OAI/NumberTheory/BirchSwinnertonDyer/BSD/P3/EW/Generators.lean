module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Additive cocontinuous functors on abelian groups

For an additive cocontinuous functor on small abelian groups to an additive category,
maps from F(M) are given by additive families of maps from F(ℤ).
In particular natural transformations are determined at ℤ.
-/

namespace BSD.P3.EW
open Preadditive

abbrev Z : ModuleCat ℤ := .of ℤ ℤ

variable {C : Type*} [Category C] [Preadditive C] {M N : ModuleCat.{0} ℤ}

def ofAdd (f : M →+ N) : M ⟶ N := ModuleCat.ofHom
  { __ := f
    map_smul' := fun n x => by
      convert! AddMonoidHom.map_zsmul f n x <;> ext <;> apply int_smul_eq_zsmul }

def homAdd : (M →+ N) ≃+ (M ⟶ N) where
  toFun := ofAdd
  invFun f := f.hom.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def elt : M ≃+ (Z ⟶ M) := (zmultiplesAddHom _).trans (@homAdd Z M)

@[simp] lemma symm_elt (f : Z ⟶ M) : elt.symm f = f (1 : ℤ) := rfl

@[simp] lemma elt_one (x : M) : (elt x) (1 : ℤ) = x := elt.symm_apply_apply x

lemma elt_comp (x : M) (f : M ⟶ N) : elt x ≫ f = elt (f x) := by
  apply elt.symm.injective
  rw [elt.symm_apply_apply]
  exact congrArg f (elt_one x)

@[simp] lemma elt_unity : elt (M := Z) (1 : ℤ) = 𝟙 _ := by
  apply elt.symm.injective
  rw [elt.symm_apply_apply]; rfl

def gen (F : ModuleCat.{0} ℤ ⥤ C) [F.Additive] :
    M →+ (F.obj Z ⟶ F.obj M) :=
  AddMonoidHom.mk' (fun x => F.map (elt x)) (by intro x y; rw [map_add, F.map_add])

@[reassoc] lemma gen_map (F : ModuleCat.{0} ℤ ⥤ C) [F.Additive] (x : M) (f : M ⟶ N) :
    gen F x ≫ F.map f = gen F (f x) := by
  change F.map _ ≫ _ = F.map _
  rw [← F.map_comp, elt_comp]

@[simp] lemma gen_one (F : ModuleCat.{0} ℤ ⥤ C) [F.Additive] :
    gen (M := Z) F (1 : ℤ) = 𝟙 _ := by
  change F.map (elt _) = _
  rw [elt_unity, F.map_id]

private abbrev incl {I : Type} (i : I) := Sigma.ι (fun _ => Z) i
private abbrev Free (I : Type) := ∐ (fun _ : I => Z)

private def relL (M : ModuleCat.{0} ℤ) : Free (M × M) ⟶ Free M :=
  Sigma.desc fun p => incl (p.1 + p.2)
private def relR (M : ModuleCat.{0} ℤ) : Free (M × M) ⟶ Free M :=
  Sigma.desc fun p => incl p.1 + incl p.2
private def ε (M : ModuleCat.{0} ℤ) : Free M ⟶ M := Sigma.desc elt

private lemma coeq (M : ModuleCat.{0} ℤ) : relL M ≫ ε M = relR M ≫ ε M :=
  Sigma.hom_ext _ _ (fun p => by
    rw [relL, relR, ε, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, add_comp]
    unfold incl; rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc, map_add])

private def presentation (M : ModuleCat.{0} ℤ) :
    IsColimit (Cofork.ofπ _ (coeq M)) := by
  refine Cofork.IsColimit.mk' _ fun s => ?_
  let f : M → s.pt := fun x => elt.symm (incl x ≫ s.π)
  let g : M ⟶ s.pt := ofAdd (AddMonoidHom.mk' f (by
    intro x y
    dsimp only [f]
    rw [← map_add, ← add_comp]
    congr 1
    have h := congrArg (Sigma.ι (fun _ => Z) (x,y) ≫ ·) s.condition
    let hl : Sigma.ι _ (x,y) ≫ relL M = incl (x+y) := _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ _
    let hr : Sigma.ι _ (x,y) ≫ relR M = incl x + incl y := _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ _
    rw [← hr, ← hl, Category.assoc, Category.assoc]; exact h))
  refine ⟨g, Sigma.hom_ext _ _ (fun x => ?_), ?_⟩
  · change Sigma.ι _ x ≫ ε M ≫ g = _
    rw [ε, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, elt_comp]
    exact elt.apply_symm_apply _
  · change ∀ {h : M ⟶ s.pt}, ε M ≫ h = s.π → h = g
    intro h hh
    ext x
    change h x = elt.symm (Sigma.ι (fun _ => Z) x ≫ s.π)
    rw [← hh, ε, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, elt_comp, elt.symm_apply_apply]

variable (F : ModuleCat.{0} ℤ ⥤ C)
variable [PreservesColimitsOfSize.{0,0} F]

private def free_map (I : Type) :
    IsColimit (Cofan.mk (F.obj (Free I)) (fun i => F.map (incl i))) :=
  isColimitCofanMkObjOfIsColimit F _ _ (coproductIsCoproduct _)

variable [F.Additive] {A : C}

omit [PreservesColimitsOfSize.{0,0} F] in
@[reassoc] private lemma gen_ε (x : M) :
    F.map (incl x) ≫ F.map (ε M) = gen F x := by
  unfold incl ε; rw [← F.map_comp, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]; rfl

/-- To test equality post-F, test on generators. -/
lemma ext (a b : F.obj M ⟶ A)
    (h : ∀ x : M, gen F x ≫ a = gen F x ≫ b) : a = b := by
  apply Cofork.IsColimit.hom_ext (isColimitCoforkMapOfIsColimit F _ (presentation M))
  apply Cofan.IsColimit.hom_ext (free_map F M)
  intro x
  change F.map (incl x) ≫ F.map (ε M) ≫ a = F.map (incl x) ≫ F.map (ε M) ≫ b
  rw [gen_ε_assoc, gen_ε_assoc]
  exact h _

lemma exists_desc (f : M →+ (F.obj Z ⟶ A)) :
    ∃ a : F.obj M ⟶ A, ∀ x : M, gen F x ≫ a = f x := by
  let a : F.obj (Free M) ⟶ A := (free_map F M).desc (Cofan.mk _ f)
  have ha (x : M) : F.map (incl x) ≫ a = f x :=
    (free_map F M).fac (Cofan.mk _ f) ⟨x⟩
  have h : F.map (relL M) ≫ a = F.map (relR M) ≫ a := by
    apply Cofan.IsColimit.hom_ext (free_map F (M × M))
    rintro ⟨x,y⟩
    change F.map (incl (x,y)) ≫ F.map (relL M) ≫ a =
      F.map (incl (x,y)) ≫ F.map (relR M) ≫ a
    rw [← F.map_comp_assoc, ← F.map_comp_assoc]
    have hl : incl (x,y) ≫ relL M = incl (x+y) := _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ _
    have hr : incl (x,y) ≫ relR M = incl x + incl y := _root_.CategoryTheory.Limits.Sigma.ι_comp_desc _ _
    rw [hl, hr, F.map_add, add_comp, ha, ha, ha, map_add]
  obtain ⟨b, hb⟩ := Cofork.IsColimit.desc'
    (isColimitCoforkMapOfIsColimit F _ (presentation M)) a h
  change F.map (ε M) ≫ b = a at hb
  exact ⟨b, fun x => by rw [← gen_ε_assoc, hb, ha]⟩

/-- Eilenberg-Watts in universal property form. -/
def homEquiv : (F.obj M ⟶ A) ≃+ (M →+ (F.obj Z ⟶ A)) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk'
      (fun a => AddMonoidHom.mk' (fun x => gen F x ≫ a)
        (by intro x y; rw [map_add, add_comp]))
      (by intro a b; ext x; exact comp_add _ _ _ (gen F x) a b))
    ⟨fun a b h => ext F a b (fun x => DFunLike.congr_fun h x),
      fun f => let ⟨a, ha⟩ := exists_desc F f; ⟨a, DFunLike.ext _ _ ha⟩⟩

lemma homEquiv_apply (a : F.obj M ⟶ A) (x : M) : homEquiv F a x = gen F x ≫ a := rfl

/-- Descend an additive family. -/
def desc (f : M →+ (F.obj Z ⟶ A)) : F.obj M ⟶ A := (homEquiv F).symm f

@[reassoc (attr := simp)]
lemma gen_desc (f : M →+ (F.obj Z ⟶ A)) (x : M) : gen F x ≫ desc F f = f x :=
  DFunLike.congr_fun ((homEquiv F).apply_symm_apply f) x

variable (G : ModuleCat.{0} ℤ ⥤ C) [G.Additive]

omit [G.Additive] in
lemma nt_ext (f g : F ⟶ G) (h : f.app Z = g.app Z) : f = g := by
  refine NatTrans.ext (funext (fun M => ext F _ _ (fun x => ?_)))
  change F.map (elt x) ≫ f.app M = F.map (elt x) ≫ g.app M
  rw [f.naturality, g.naturality, h]

lemma nt_surj (a : F.obj Z ⟶ G.obj Z) : ∃ f : F ⟶ G, f.app Z = a := by
  let t (M : ModuleCat.{0} ℤ) : F.obj M ⟶ G.obj M :=
    desc F (AddMonoidHom.mk' (fun x => a ≫ gen G x) (by intro x y; rw [map_add, comp_add]))
  have ht {M : ModuleCat.{0} ℤ} (x : M) : gen F x ≫ t M = a ≫ gen G x := by
    unfold t; rw [gen_desc]; rfl
  refine ⟨⟨t, fun M N f => ext F _ _ (fun x => ?_)⟩, ?_⟩
  · rw [gen_map_assoc, ht, ← Category.assoc (gen F _), ht, Category.assoc, gen_map]
  · have h := ht (M := Z) (1 : ℤ)
    rw [gen_one, gen_one, Category.id_comp, Category.comp_id] at h; exact h

/-- Natural transformations amount simply to their component at ℤ. -/
def ntEquiv : (F ⟶ G) ≃+ (F.obj Z ⟶ G.obj Z) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun f : F ⟶ G => f.app Z) (by intros; rfl))
    ⟨fun a b h => nt_ext F G a b h, nt_surj F G⟩

@[simp] lemma ntEquiv_apply (f : F ⟶ G) : ntEquiv F G f = f.app Z := rfl

/-- Produce a natural transformation with specified component at ℤ. -/
def lift (f : F.obj Z ⟶ G.obj Z) : F ⟶ G := (ntEquiv F G).symm f

@[simp] lemma lift_app (f : F.obj Z ⟶ G.obj Z) : (lift F G f).app Z = f :=
  (ntEquiv F G).apply_symm_apply f

def liftIso [PreservesColimitsOfSize.{0,0} G] (e : F.obj Z ≅ G.obj Z) : F ≅ G where
  hom := lift F G e.hom
  inv := lift G F e.inv
  hom_inv_id := nt_ext F F _ _ (by simp)
  inv_hom_id := nt_ext G G _ _ (by simp)

def liftEnd : End (F.obj Z) →+* End F where
  __ := (ntEquiv F F).symm.toAddMonoidHom
  map_one' := nt_ext F F _ _ (lift_app F F _)
  map_mul' f g := nt_ext F F _ _ (by
    change (lift F F _).app _ = (lift F F g).app Z ≫ (lift F F f).app Z
    rw [lift_app, lift_app, lift_app]; rfl)

@[simp] lemma liftEnd_app (f : End (F.obj Z)) : (liftEnd F f).app Z = f := lift_app F F f

end BSD.P3.EW

end OAI.NumberTheory.BirchSwinnertonDyer
