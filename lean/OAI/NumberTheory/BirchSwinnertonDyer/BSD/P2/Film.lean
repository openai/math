module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local

/-!
# Comparisons over an exact coefficient change

A film identifies a chart sheaf on a second set of degrees, pulled back
to the first, with a chart sheaf on those degrees; we allow an exact
coefficient change out of the second. Builds isomorphisms comparing
all folios. Glued uniquely from comparisons of uncut sections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2
open SharedCat

variable {I T U C D : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [Category* C] [Abelian C] [Category* D] [Abelian D]

def Folio.image (τ : TMap T U) (x : Folio T) : Folio U :=
  ⟨x.ps.map τ.cut, τ x.d⟩

lemma Folio.mono_image (τ : TMap T U) : Monotone (image τ) := by
  refine fun x y h => ⟨τ.monotone h.1, fun p hp => ?_⟩
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  obtain ⟨q,hq,e⟩ := h.2 p hp'
  refine ⟨τ.cut q, List.mem_map_of_mem hq, ?_⟩
  convert τ.monotone e using 1 <;> rw [τ.sub] <;> rfl

structure Film (τ : TMap T U) (F : C ⥤ D) (X : Sh I U C) (Y : Sh I T D) where
  iso : (Sh.push F).obj (τ.functor ⋙ X) ≅ Y

namespace Film
open Folio

variable {τ : TMap T U} {F G : C ⥤ D}
  {X : Sh I U C} {Y Z : Sh I T D} (P : Film τ F X Y) (Q : Film τ G X Z)

abbrev slide (I : Type*) (F : C ⥤ D) : (Chart I ⥤ C) ⥤ (Chart I ⥤ D) :=
  (Functor.whiskeringRight _ _ _).obj F

section
variable [PreservesFiniteColimits F]

instance : PreservesFiniteColimits (slide I F) := by
  constructor
  intro J _ _
  infer_instance

set_option backward.isDefEq.respectTransparency false

def slotIso (ps : List (Cut T)) :
    (τ.functor ⋙ QSlot X (ps.map τ.cut)) ⋙ slide I F ≅ QSlot Y ps :=
  Functor.isoWhiskerRight (QSlot.reindex X ps τ).symm _ ≪≫
  (asIso (QSlot.comparison (τ.functor ⋙ X) ps (slide I F))).symm ≪≫
  QSlot.mapIso ps P.iso

def pageIso (x : Folio T) :
    (slide I F).obj ((x.image τ).page X) ≅ x.page Y :=
  (P.slotIso x.ps).app x.d

@[reassoc]
lemma drop (x : Folio T) :
    (slide I F).map ((x.image τ).drop X) ≫ (P.pageIso x).hom =
    P.iso.hom.app x.d ≫ x.drop Y := by
  unfold pageIso slotIso
  simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom,Functor.whiskerRight_app, Iso.symm_hom, asIso_inv]
  erw [← Functor.map_comp_assoc,QSlot.π_reindex_inv_app,QSlot.π_inv_comparison_app_assoc]
  exact QSlot.π_map_app ..

variable {x y : Folio T}

private lemma fwd_aux (h : Sends X (x.image τ) (y.image τ)) (e : x.d ≤ y.d) :
    x.drop Y ≫ (P.pageIso x).inv ≫ (slide I F).map h.fwd ≫ (P.pageIso y).hom =
      Y.map (homOfLE e) ≫ y.drop Y := by
  rw [← cancel_epi (P.iso.hom.app x.d), ← P.iso.hom.naturality_assoc,
    ← P.drop y, ← P.drop_assoc x, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, h.fac,
    Functor.map_comp, Category.assoc]
  rfl

include P in
lemma sends (h : Sends X (x.image τ) (y.image τ)) (e : x.d ≤ y.d) :
    Sends Y x y :=
  ⟨_,_, P.fwd_aux h e⟩

@[reassoc]
lemma fwd (h : Sends X (x.image τ) (y.image τ)) (k : Sends Y x y) :
    (slide I F).map h.fwd ≫ (P.pageIso y).hom =
      (P.pageIso x).hom ≫ k.fwd :=
  by rw [k.fwd_eq _ (P.fwd_aux h k.le), Iso.hom_inv_id_assoc]

end

/-- Commutativity with a change of coefficients (condition on charts). -/
structure Comm (a : F ⟶ G) (b : Y ⟶ Z) : Prop where
  w (d) :
    ((Functor.whiskeringRight (Chart I) C D).map a).app (X.obj (τ d)) ≫ Q.iso.hom.app d =
    P.iso.hom.app d ≫ b.app d

section

set_option backward.isDefEq.respectTransparency false

variable [PreservesFiniteColimits F] [PreservesFiniteColimits G]

@[reassoc]
lemma Comm.page {P : Film τ F X Y} {Q : Film τ G X Z}
    {a : F ⟶ G} {b : Y ⟶ Z} (H : P.Comm Q a b) (x : Folio T) :
    ((Functor.whiskeringRight (Chart I) C D).map a).app ((x.image τ).page X) ≫
        (Q.pageIso x).hom =
      (P.pageIso x).hom ≫ x.pageMap b := by
  rw [← cancel_epi ((slide I F).map ((x.image τ).drop X)),
      P.drop_assoc, NatTrans.naturality_assoc, Q.drop, QSlot.π_map_app]
  erw [← Category.assoc, H.w x.d, Category.assoc]

variable [Finite I] [PreservesFiniteLimits F]

def val (x : Folio T) :
    F.obj ((x.image τ).val X) ≅ x.val Y :=
  Sh.secPush F _ ≪≫ (sections ..).mapIso (P.pageIso x)

@[reassoc]
lemma res {x y : Folio T} (h : Sends X (x.image τ) (y.image τ)) (k : Sends Y x y) :
    F.map h.res ≫ (P.val y).hom = (P.val x).hom ≫ k.res := by
  simp only [Sends.res, val,Iso.trans_hom, Functor.mapIso_hom, Sh.secPush_naturality_assoc,
    Category.assoc, ← Functor.map_comp]
  erw [P.fwd h k]

end

variable [Finite I] [PreservesFiniteLimits F] [PreservesFiniteLimits G]

set_option backward.isDefEq.respectTransparency false

@[reassoc]
lemma push (a : F ⟶ G) (R : Chart I ⥤ C) :
    a.app ((sections ..).obj R) ≫ (Sh.secPush G R).hom =
    (Sh.secPush F R).hom ≫ (sections ..).map (((Functor.whiskeringRight _ _ _).map a).app R) := by
  change a.app (limit R) ≫ (preservesLimitIso G R).hom =
    (preservesLimitIso F R).hom ≫ limMap (Functor.whiskerLeft R a)
  apply limit.hom_ext
  intro c
  rw [Category.assoc, preservesLimitIso_hom_π, Category.assoc, limMap_π,
     preservesLimitIso_hom_π_assoc]
  exact (a.naturality _).symm

@[reassoc]
lemma Comm.val [PreservesFiniteColimits F] [PreservesFiniteColimits G]
    {P : Film τ F X Y} {Q : Film τ G X Z}
    {a : F ⟶ G} {b : Y ⟶ Z} (H : P.Comm Q a b) (x : Folio T) :
    a.app ((x.image τ).val X) ≫ (Q.val x).hom = (P.val x).hom ≫ x.map b := by
  change a.app ((sections ..).obj _) ≫ _ = _ ≫ (sections ..).map (x.pageMap b)
  simp only [Film.val,Iso.trans_hom, Functor.mapIso_hom, push_assoc,
    Category.assoc, ← Functor.map_comp, H.page]

def plain : (τ.functor ⋙ Γ X) ⋙ F ≅ Γ Y :=
  Sh.Γpush F (τ.functor ⋙ X) ≪≫ Γiso P.iso

omit [Finite I] [PreservesFiniteLimits F] in
lemma pageIso_nil [PreservesFiniteColimits F] (d : T) :
    (P.pageIso ⟨[],d⟩).hom = P.iso.hom.app d := by
  have h := P.drop ⟨[],d⟩
  change (slide I F).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _ at h
  erw [(slide I F).map_id, Category.id_comp, Category.comp_id] at h
  exact h

lemma val_nil [PreservesFiniteColimits F] (d : T) :
    (P.val ⟨[],d⟩).hom = P.plain.hom.app d := by
  simp only [val,Iso.trans_hom,Functor.mapIso_hom,P.pageIso_nil]
  rfl

/-- Assemble a change of coefficient push on charts. -/
abbrev strip (a : F ⟶ G) (J : Sh I T C) :
    (Sh.push F).obj J ⟶ (Sh.push G).obj J :=
  Functor.whiskerLeft J ((Functor.whiskeringRight (Chart I) C D).map a)

variable {W : Type} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
  [HasColimitsOfShape (Cut W) D] [HasExactColimitsOfShape (Cut W) D] {r : RayData I W T}

def develop (h : r.IsSheaf ((Sh.push F).obj (τ.functor ⋙ X))) (k : r.IsSheaf Y)
    (i : (τ.functor ⋙ Γ X) ⋙ F ≅ Γ Y) : Film τ F X Y :=
  ⟨h.liftIso k ((Sh.Γpush F _).symm ≪≫ i)⟩

lemma plain_develop (h : r.IsSheaf ((Sh.push F).obj (τ.functor ⋙ X))) (k : r.IsSheaf Y)
    (i : (τ.functor ⋙ Γ X) ⋙ F ≅ Γ Y) : (develop h k i).plain = i := by
  apply Iso.ext
  simp [develop,plain,RayData.IsSheaf.liftIso]

lemma comm_of_plain (hy : r.IsSheaf Y) (hz : r.IsSheaf Z) (a : F ⟶ G) (b : Y ⟶ Z)
    (H : ∀ d : T, a.app ((Γ X).obj (τ d)) ≫ Q.plain.hom.app d =
      P.plain.hom.app d ≫ (Γmap b).app d) :
    P.Comm Q a b := by
  have hx := hy.of_iso P.iso.symm
  suffices e : strip a (τ.functor ⋙ X) ≫ Q.iso.hom = P.iso.hom ≫ b from
    ⟨fun d => NatTrans.congr_app e d⟩
  apply hx.ext hz
  apply NatTrans.ext
  funext d
  rw [Γmap_comp,Γmap_comp,NatTrans.comp_app,NatTrans.comp_app]
  have h := H d
  change a.app ((sections ..).obj (X.obj (τ d))) ≫ (Sh.secPush G _).hom ≫
    (Γmap Q.iso.hom).app d =
    ((Sh.secPush F _).hom ≫ (Γmap P.iso.hom).app d) ≫ (Γmap b).app d at h
  erw [push_assoc, Category.assoc, cancel_epi] at h
  exact h

end Film

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
