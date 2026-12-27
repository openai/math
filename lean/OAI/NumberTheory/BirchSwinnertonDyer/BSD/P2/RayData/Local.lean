module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Sections determine a chart sheaf
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

namespace RayData
variable {I T : Type*} [Finite I]
variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable (r : RayData I W T)
variable {F G : T ⥤ C} {X Y : Sh I T C} {d d' : T} {c e : Chart I}

def rise (d : T) (c : Chart I) (w : Cut W) : d ⟶ (r.path d c).obj w :=
  homOfLE <| le_add_of_nonneg_right (map_nonneg (r.bump c) w.2)

variable {r}

theorem IsWeak.iso_rise
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {r : RayData I W T} {X : Sh I T C}
    (h : r.IsWeak X) (d c w) :
    IsIso ((X.map (r.rise d c w)).app c) := by
  let s : AddSubmonoid T := {
    carrier := {t | 0 ≤ t ∧ ∀ d (f : d ⟶ d + t), IsIso ((X.map f).app c)}
    zero_mem' := by
      refine ⟨le_rfl,fun d => ?_⟩
      rw [add_zero]
      intro f
      rw [show f = 𝟙 d from Subsingleton.elim .., X.map_id]
      infer_instance
    add_mem' := by
      rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
      refine ⟨add_nonneg hx hy,fun d => ?_⟩
      rw [← add_assoc]
      intro f
      let u : d ⟶ d + x := homOfLE (le_add_of_nonneg_right hx)
      let v : d + x ⟶ d + x + y := homOfLE (le_add_of_nonneg_right hy)
      rw [show f = u ≫ v from Subsingleton.elim .., X.map_comp, NatTrans.comp_app]
      have := fx d u
      have := fy _ v
      infer_instance }
  have : r.bump c w ∈ s := by
    let := Fintype.ofFinite I
    rw [r.bump_eq]
    exact s.sum_mem (fun i _ => s.sum_mem (fun b hb =>
      ⟨map_nonneg _ w.2,fun d _ => h.invert d c i b ((c i).mem_toFinset b |>.mp hb) w⟩))
  exact this.2 d _

variable (r)
variable [HasColimitsOfShape (Cut W) C]

def locMap (a : F ⟶ G) : r.loc F ⟶ r.loc G := r.localization.map a

def locι (F : T ⥤ C) (d c w) :
    F.obj ((r.path d c).obj w) ⟶ ((r.loc F).obj d).obj c :=
  colimit.ι (r.path d c ⋙ F) w

variable {r}

lemma loc_ext
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {r : RayData I W T} {F : T ⥤ C} {d : T} {c : Chart I}
    [HasColimitsOfShape (Cut W) C]
    {A : C} {f g : ((r.loc F).obj d).obj c ⟶ A}
    (h : ∀ w, r.locι F d c w ≫ f = r.locι F d c w ≫ g) : f = g :=
  colimit.hom_ext h


variable (r)

def riseMap (f : d ⟶ d') (c : Chart I) (w) : (r.path d c).obj w ⟶ (r.path d' c).obj w :=
  ((r.paths.map f).app c).app w

def riseChart (f : c ⟶ e) (d : T) (w) : (r.path d c).obj w ⟶ (r.path d e).obj w :=
  ((r.paths.obj d).map f).app w
@[reassoc]
lemma locι_map
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    (r : RayData I W T) {F : T ⥤ C} {d d' : T}
    [HasColimitsOfShape (Cut W) C]
    (f : d ⟶ d') (c : Chart I) (w) :
    r.locι F d c w ≫ ((r.loc F).map f).app c =
    F.map (r.riseMap f c w) ≫ r.locι F d' c w :=
  ι_colimMap (Functor.whiskerRight ((r.paths.map f).app c) F) _

@[reassoc]
lemma locι_chart
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    (r : RayData I W T) {F : T ⥤ C} {c e : Chart I}
    [HasColimitsOfShape (Cut W) C]
    (f : c ⟶ e) (d : T) (w) :
    r.locι F d c w ≫ ((r.loc F).obj d).map f =
    F.map (r.riseChart f d w) ≫ r.locι F d e w :=
  ι_colimMap (Functor.whiskerRight ((r.paths.obj d).map f) F) _

@[reassoc]
lemma locι_locMap
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    (r : RayData I W T) {F G : T ⥤ C}
    [HasColimitsOfShape (Cut W) C]
    (a : F ⟶ G) (d c w) :
    r.locι F d c w ≫ ((r.locMap a).app d).app c =
    a.app _ ≫ r.locι G d c w :=
  ι_colimMap (Functor.whiskerLeft (r.path d c) a) _

@[reassoc]
lemma map_locι
    {I T : Type*} [Finite I]
    {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    (r : RayData I W T) {F : T ⥤ C} {d : T} {c : Chart I}
    [HasColimitsOfShape (Cut W) C]
    {w v} (f : w ⟶ v) :
    F.map ((r.path d c).map f) ≫ r.locι F d c v = r.locι F d c w :=
  colimit.w (r.path d c ⋙ F) f

def raw (F : T ⥤ C) (d c) : F.obj d ⟶ ((r.loc F).obj d).obj c :=
  F.map (r.rise d c 0) ≫ r.locι F d c 0

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma rise_locι (d c w) : F.map (r.rise d c w) ≫ r.locι F d c w = r.raw F d c := by
  rw [raw, ← map_locι r (homOfLE (show (0 : Cut W) ≤ w from w.2)), ← F.map_comp_assoc]
  rfl


set_option backward.isDefEq.respectTransparency false

@[reassoc]
lemma raw_map (f : d ⟶ d') (c : Chart I) :
    r.raw F d c ≫ ((r.loc F).map f).app c = F.map f ≫ r.raw F d' c := by
  rw [raw, raw, Category.assoc, locι_map, ← F.map_comp_assoc, ← F.map_comp_assoc]
  rfl

@[reassoc]
lemma raw_chart (f : c ⟶ e) (d : T) :
    r.raw F d c ≫ ((r.loc F).obj d).map f = r.raw F d e := by
  rw [raw, raw, Category.assoc, locι_chart, ← F.map_comp_assoc]
  rfl

@[reassoc]
lemma raw_locMap (a : F ⟶ G) (d c) :
    r.raw F d c ≫ ((r.locMap a).app d).app c = a.app d ≫ r.raw G d c := by
  rw [raw, raw, Category.assoc, locι_locMap, a.naturality_assoc]

def unit (F : T ⥤ C) : F ⟶ Γ (r.loc F) where
  app d := limit.lift _ { pt := F.obj d, π := {
    app := r.raw F d
    naturality := fun _ _ f => by
      exact (Category.id_comp (r.raw F d _)).trans (r.raw_chart f d).symm } }
  naturality _ _ f := by
    apply limit.hom_ext
    intro c
    dsimp [Γ, sections]
    erw [Category.assoc, Category.assoc, limit.lift_π, limMap_π ((r.loc F).map f), limit.lift_π_assoc]
    exact (r.raw_map _ _).symm

@[reassoc]
lemma unit_π (d c) : (r.unit F).app d ≫ Γπ _ d c = r.raw F d c :=
  limit.lift_π _ _

@[reassoc]
lemma locι_rise (d c w) :
    r.locι F d c w ≫ ((r.loc F).map (r.rise d c w)).app c = r.raw F _ c := by
  rw [locι_map, ← r.rise_locι _ c w]
  rfl

variable {r}

namespace IsWeak

variable (h : r.IsWeak X)
include h

def riseIso (d c w) : (X.obj d).obj c ≅ (X.obj ((r.path d c).obj w)).obj c :=
  @asIso _ _ _ _ _ (h.iso_rise d c w)

omit h [HasColimitsOfShape (Cut W) C] in
theorem riseIso_hom [HasColimitsOfShape (Cut W) C] (h : r.IsWeak X)
    (d c w) :
    (h.riseIso d c w).hom = (X.map (r.rise d c w)).app c := rfl

def cone (d c) : Cocone (r.path d c ⋙ Γ X) where
  pt := (X.obj d).obj c
  ι := {
    app := fun w => Γπ X _ c ≫ (h.riseIso d c w).inv
    naturality := by
      intro w v f
      erw [Functor.const_obj_map, Category.comp_id, Functor.comp_map, Γ_map_π_assoc]
      congr 1
      rw [← cancel_epi (h.riseIso d c w).hom, Iso.hom_inv_id, riseIso_hom,
        ← Category.assoc, ← NatTrans.comp_app, ← X.map_comp]
      exact (h.riseIso d c v).hom_inv_id }

def toChart (d c) :
    ((r.loc (Γ X)).obj d).obj c ⟶ (X.obj d).obj c :=
  colimit.desc _ (h.cone d c)


@[reassoc]
lemma ι_toChart (d c w) :
    r.locι (Γ X) d c w ≫ h.toChart d c =
      Γπ X _ c ≫ (h.riseIso d c w).inv :=
  colimit.ι_desc _ _

@[reassoc]
lemma raw_toChart (d c) : r.raw (Γ X) d c ≫ h.toChart d c = Γπ X d c := by
  rw [raw, Category.assoc, ι_toChart, Γ_map_π_assoc, ← riseIso_hom h,
    Iso.hom_inv_id, Category.comp_id]

lemma toChart_nat (f : d ⟶ d') (c : Chart I) :
    ((r.loc (Γ X)).map f).app c ≫ h.toChart d' c =
    h.toChart d c ≫ (X.map f).app c := by
  apply loc_ext
  intro w
  rw [locι_map_assoc, ι_toChart, ι_toChart_assoc, Γ_map_π_assoc]
  congr 1
  rw [← cancel_epi (h.riseIso d c w).hom, Iso.hom_inv_id_assoc, riseIso_hom,
    ← Category.assoc, ← NatTrans.comp_app, ← X.map_comp]
  rw [show r.rise d c w ≫ r.riseMap f c w = f ≫ r.rise d' c w from Subsingleton.elim ..,
    X.map_comp, NatTrans.comp_app, ← riseIso_hom h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

lemma toChart_chart (f : c ⟶ e) (d : T) :
    ((r.loc (Γ X)).obj d).map f ≫ h.toChart d e =
    h.toChart d c ≫ (X.obj d).map f := by
  apply loc_ext
  intro w
  rw [locι_chart_assoc, ι_toChart, ι_toChart_assoc, Γ_map_π_assoc,
    ← Γπ_map _ f, Category.assoc]
  congr 1
  rw [← cancel_epi (h.riseIso d c w).hom, Iso.hom_inv_id_assoc, riseIso_hom,
    ← NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← X.map_comp]
  rw [show r.rise d c w ≫ r.riseChart f d w = r.rise d e w from Subsingleton.elim ..,
    ← riseIso_hom h, Iso.hom_inv_id, Category.comp_id]

def counit : r.loc (Γ X) ⟶ X where
  app d := { app := h.toChart d, naturality := fun _ _ f => h.toChart_chart f d }
  naturality _ _ f := NatTrans.ext (funext (h.toChart_nat f))


@[reassoc]
lemma left_triangle :
    r.unit (Γ X) ≫ Γmap h.counit = 𝟙 _ := by
  apply NatTrans.ext
  funext d
  rw [NatTrans.comp_app, NatTrans.id_app]
  apply Γ_hom_ext
  intro c
  rw [Category.assoc, Γmap_app_π, unit_π_assoc, Category.id_comp]
  exact h.raw_toChart d c

@[reassoc]
lemma counit_nat (k : r.IsWeak Y) (a : X ⟶ Y) :
    r.locMap (Γmap a) ≫ k.counit = h.counit ≫ a := by
  ext d c
  change _ ≫ k.toChart d c = h.toChart d c ≫ (a.app d).app c
  apply loc_ext
  intro w
  rw [locι_locMap_assoc, ι_toChart, ι_toChart_assoc, Γmap_app_π_assoc]
  congr 1
  rw [← cancel_epi (h.riseIso d c w).hom, Iso.hom_inv_id_assoc, riseIso_hom,
    ← NatTrans.comp_app_assoc, a.naturality, NatTrans.comp_app, Category.assoc,
    ← riseIso_hom k, Iso.hom_inv_id, Category.comp_id]

end IsWeak

variable (r)

@[reassoc]
lemma unit_nat (a : F ⟶ G) : r.unit F ≫ Γmap (r.locMap a) = a ≫ r.unit G := by
  ext d
  rw [NatTrans.comp_app, NatTrans.comp_app]
  apply Γ_hom_ext
  intro c
  rw [Category.assoc, Category.assoc, Γmap_app_π, unit_π_assoc, unit_π, raw_locMap]


variable [HasExactColimitsOfShape (Cut W) C]

private def locCone (d c) (X : Sh I T C) : Cone (r.path d c ⋙ X).flip where
  pt := r.path d c ⋙ Γ X
  π := {
    app := fun e => {
      app := fun w => Γπ _ _ _
      naturality := fun _ _ f => Γ_map_π _ _ }
    naturality := by
      intro _ _ f
      rw [Functor.const_obj_map]
      ext w
      change 𝟙 _ ≫ Γπ X _ _ = Γπ X _ _ ≫ _
      exact (Category.id_comp (Γπ X _ _)).trans (Γπ_map _ f).symm }

private def locConeLimit (d c) (X : Sh I T C) :
    IsLimit (colim.mapCone (r.locCone d c X)) :=
  isLimitOfPreserves _ (evaluationJointlyReflectsLimits _ (fun w =>
    limit.isLimit (X.obj ((r.path d c).obj w))))

variable {r}

namespace IsWeak

variable (h : r.IsWeak X)
include h

private def atChart (d c) : Cocone ((r.path d c ⋙ X).flip.obj c) where
  pt := (X.obj d).obj c
  ι := {
    app := fun w => (h.riseIso d c w).inv
    naturality := by
      intro w v f
      change (X.map _).app c ≫ _ = _ ≫ 𝟙 _
      rw [Category.comp_id, ← cancel_epi (h.riseIso d c w).hom, Iso.hom_inv_id,
        riseIso_hom, ← Category.assoc, ← NatTrans.comp_app, ← X.map_comp]
      exact (h.riseIso d c v).hom_inv_id }


omit h [HasExactColimitsOfShape (Cut W) C] in
private lemma desc_iso [HasExactColimitsOfShape (Cut W) C] (h : r.IsWeak X)
    (d c) : IsIso (colimit.desc _ (h.atChart d c)) := by
  let L := (r.path d c ⋙ X).flip.obj c
  refine ⟨(h.riseIso d c 0).hom ≫ colimit.ι L 0, ?_, ?_⟩
  · apply colimit.hom_ext
    intro w
    rw [colimit.ι_desc_assoc, Category.comp_id]
    let a : 0 ⟶ w := homOfLE w.prop
    rw [← colimit.w L a]
    change (h.riseIso d c w).inv ≫ (h.riseIso d c 0).hom ≫
      (X.map ((r.path d c).map a)).app c ≫ _ = _
    rw [← cancel_epi (h.riseIso d c w).hom, Iso.hom_inv_id_assoc,
      riseIso_hom, ← NatTrans.comp_app_assoc, ← X.map_comp, riseIso_hom]
    rfl
  · rw [Category.assoc, colimit.ι_desc]
    exact (h.riseIso d c 0).hom_inv_id

end IsWeak

namespace IsSheaf

variable (h : r.IsSheaf X)
include h

lemma iso_toChart (d c) : IsIso (h.toIsWeak.toChart d c) := by
  have hi := (h.localizes d c).isIso (r.locConeLimit d c X)
  have hj := h.toIsWeak.desc_iso d c
  have : h.toIsWeak.toChart d c =
      colim.map ((r.locCone d c X).π.app c) ≫ colimit.desc _ (h.toIsWeak.atChart d c) := by
    apply loc_ext
    intro w
    rw [IsWeak.ι_toChart]
    erw [colimit.ι_map_assoc, colimit.ι_desc]
    rfl
  rw [this]
  have hi' : IsIso (colim.map ((r.locCone d c X).π.app c)) := hi
  exact IsIso.comp_isIso

lemma iso_counit : IsIso h.toIsWeak.counit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun d =>
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun c => h.iso_toChart d c))

def recon : r.loc (Γ X) ≅ X :=
  @asIso _ _ _ _ _ h.iso_counit

lemma recon_hom : h.recon.hom = h.toIsWeak.counit := rfl

@[reassoc]
lemma recon_nat (k : r.IsSheaf Y) (a : X ⟶ Y) :
    r.locMap (Γmap a) ≫ k.recon.hom = h.recon.hom ≫ a :=
  h.toIsWeak.counit_nat _ a

@[reassoc]
lemma unit_recon : r.unit (Γ X) ≫ Γmap h.recon.hom = 𝟙 _ :=
  h.toIsWeak.left_triangle

lemma unit_eq : r.unit (Γ X) = Γmap h.recon.inv := by
  rw [← cancel_mono (Γmap h.recon.hom), unit_recon, ← Γmap_comp, Iso.inv_hom_id, Γmap_id]

lemma Γmap_injective (k : r.IsWeak Y) : Function.Injective (Γmap (X := X) (Y := Y)) := by
  intro a b e
  rw [← cancel_epi h.recon.hom, recon_hom,
    ← h.toIsWeak.counit_nat k a, ← h.toIsWeak.counit_nat k b, e]

def liftWeak (k : r.IsWeak Y) (a : Γ X ⟶ Γ Y) : X ⟶ Y :=
  h.recon.inv ≫ r.locMap a ≫ k.counit

@[simp] lemma Γmap_liftWeak (k : r.IsWeak Y) (a : Γ X ⟶ Γ Y) :
    Γmap (h.liftWeak k a) = a := by
  simp [liftWeak, ← unit_eq, unit_nat_assoc, k.left_triangle]


lemma Γmap_bijective (k : r.IsWeak Y) : Function.Bijective (Γmap (X := X) (Y := Y)) :=
  ⟨h.Γmap_injective k,fun a => ⟨_,h.Γmap_liftWeak k a⟩⟩

def lift (k : r.IsSheaf Y) (a : Γ X ⟶ Γ Y) : X ⟶ Y :=
  h.liftWeak k.toIsWeak a

@[simp] lemma Γmap_lift (k : r.IsSheaf Y) (a : Γ X ⟶ Γ Y) :
    Γmap (h.lift k a) = a := h.Γmap_liftWeak _ _

lemma ext (k : r.IsSheaf Y) {a b : X ⟶ Y} (e : Γmap a = Γmap b) : a = b :=
  h.Γmap_injective k.toIsWeak e

def liftIso (k : r.IsSheaf Y) (a : Γ X ≅ Γ Y) : X ≅ Y where
  hom := h.lift k a.hom
  inv := k.lift h a.inv
  hom_inv_id := h.ext h (by simp)
  inv_hom_id := k.ext k (by simp)

end IsSheaf
end RayData
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
