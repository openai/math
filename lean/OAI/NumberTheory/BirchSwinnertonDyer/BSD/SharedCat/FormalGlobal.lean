module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Global.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Interchange

/-!
# Formal operations commute with global Čech totalization

This is Fubini after the evaluation isomorphism. We also record
compatibility with projection to a chart and compatibility with
restriction. Likewise for formal operations on objects, via passage
to single complexes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex Functor
open ComplexShape (up)

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {I : Type*} [Preorder I] [Finite I] (F : Formal I T)
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  {A : Type*} [LinearOrder A] [Finite A]
  [HasFiniteBiproducts (Chart A ⥤ C)]
  (R : ChDiagram T (Chart A ⥤ C))


namespace Formal

namespace Over

/-- Source projections. -/
def lπ (t n q c i) :
    (((globalTotal T A).obj (F.act.obj R)).obj t).X n ⟶
      ((R.obj (t + F.weight i)).X q).obj c :=
  Global.π _ t n (n - (cech A).deg c) c ≫ (F.π R t _ q i).app c

/-- Target projections. -/
def rπ (t n q c i) :
    ((F.act.obj ((globalTotal T A).obj R)).obj t).X n ⟶
      ((R.obj (t + F.weight i)).X q).obj c :=
  F.π _ t n (n - F.cell.deg i) i ≫ Global.π R _ _ q c

omit [HasFiniteBiproducts (Chart A ⥤ C)] in
lemma rπ_ext (t) {n} {B : C}
    {a b : B ⟶ ((F.act.obj ((globalTotal T A).obj R)).obj t).X n}
    (h : ∀ q c i, n - F.cell.deg i - (cech A).deg c = q →
      a ≫ rπ F R t n q c i = b ≫ rπ F R t n q c i) :
    a = b := by
  apply π_ext; rintro _ i rfl
  apply Global.π_ext; intro q c hc
  rw [Category.assoc,Category.assoc]
  exact h q c i hc

@[reassoc]
lemma map_lπ {s t} (f : s ⟶ t) (n q c i) :
    (((globalTotal T A).obj (F.act.obj R)).map f).f n ≫ lπ F R t n q c i =
      lπ F R s n q c i ≫ ((R.map (homOfLE (add_le_add_left f.le _))).f q).app c := by
  rw [lπ,Global.map_π_assoc,← NatTrans.comp_app,map_π,NatTrans.comp_app,lπ,Category.assoc]

omit [HasFiniteBiproducts (Chart A ⥤ C)] in
@[reassoc]
lemma map_rπ {s t} (f : s ⟶ t) (n q c i) :
    ((F.act.obj ((globalTotal T A).obj R)).map f).f n ≫ rπ F R t n q c i =
      rπ F R s n q c i ≫ ((R.map (homOfLE (add_le_add_left f.le _))).f q).app c := by
  rw [rπ,map_π_assoc,Global.map_π,rπ,Category.assoc]

section
variable {R} {S : ChDiagram T (Chart A ⥤ C)}

@[reassoc]
lemma app_lπ (a : R ⟶ S) (t n q c i) :
    (((globalTotal T A).map (F.act.map a)).app t).f n ≫ lπ F S t n q c i =
      lπ F R t n q c i ≫ ((a.app (t + F.weight i)).f q).app c := by
  rw [lπ,Global.app_π_assoc,← NatTrans.comp_app,act_map_π,NatTrans.comp_app,lπ,Category.assoc]

omit [HasFiniteBiproducts (Chart A ⥤ C)] in
@[reassoc]
lemma app_rπ (a : R ⟶ S) (t n q c i) :
    ((F.act.map ((globalTotal T A).map a)).app t).f n ≫ rπ F S t n q c i =
      rπ F R t n q c i ≫ ((a.app (t + F.weight i)).f q).app c := by
  rw [rπ,act_map_π_assoc,Global.app_π,rπ,Category.assoc]

end

abbrev cells (t : T) : Chart A ⥤ ChDiagram I C :=
  (((F.corners.obj R).obj t) ⋙ complexOfFunctorsToFunctorToComplex).flip

def pointwise (t) :
    ((F.act.obj R).obj t).asFunctor ≅ F.cell.byTotal (cells F R t) :=
  NatIso.ofComponents (fun c => (F.actBase ((evaluation _ _).obj c) R).app t) (by
    intro c d f
    exact NatTrans.congr_app (F.actBase_natTrans _ ((evaluation _ _).map f) R) t)

def iso (t) :
    ((globalTotal T A).obj (F.act.obj R)).obj t ≅
      (F.act.obj ((globalTotal T A).obj R)).obj t :=
  (cech A).totalFunctor.mapIso (pointwise F R t) ≪≫
    ((cech A).flipTotal F.cell (cells F R t) :)

abbrev sign (c : Chart A) (i : I) : ℤ :=
  ((cech A).prodSign F.cell ⟨c,i⟩ : ℤ)

@[reassoc]
lemma iso_π (t n q c i) :
    (iso F R t).hom.f n ≫ rπ F R t n q c i =
      sign F c i • lπ F R t n q c i := by
  change _ ≫ F.cell.iterTotalπ (cech A) (cells F R t).flip n q i c = _
  erw [iso,Iso.trans_hom,comp_f,Category.assoc]
  conv_lhs =>
    rhs
    erw [Cell.flipTotal_iterTotalπ]
  erw [Preadditive.comp_zsmul, Cell.iterTotalπ,
    Cell.totalMap_totalπ_assoc (cech A) (pointwise F R t).hom]
  exact congrArg (fun x => sign F c i • (Global.π (F.act.obj R) t n _ c ≫ x))
    (F.actBase_π ((evaluation _ _).obj c) R t _ q i)

end Over

open Over

/-- Fubini isomorphism. -/
def over :
    (globalTotal T A).obj (F.act.obj R) ≅ F.act.obj ((globalTotal T A).obj R) :=
  NatIso.ofComponents (iso F R) (by
    intro s t f
    ext n
    rw [comp_f,comp_f]
    apply rπ_ext; intro q c i _
    rw [Category.assoc,Category.assoc,iso_π,Preadditive.comp_zsmul,
      map_lπ,map_rπ,iso_π_assoc,Preadditive.zsmul_comp])

@[reassoc]
lemma over_π (t n q c i) :
    ((F.over R).hom.app t).f n ≫ rπ F R t n q c i =
      sign F c i • lπ F R t n q c i :=
  iso_π ..

variable {R} in
@[reassoc]
lemma over_naturality {S : ChDiagram T (Chart A ⥤ C)} (a : R ⟶ S) :
    (globalTotal T A).map (F.act.map a) ≫ (F.over S).hom =
      (F.over R).hom ≫ F.act.map ((globalTotal T A).map a) := by
  ext t n
  rw [NatTrans.comp_app,NatTrans.comp_app,comp_f,comp_f]
  apply rπ_ext; intro q c i _
  rw [Category.assoc,Category.assoc,over_π,Preadditive.comp_zsmul,
    app_lπ,app_rπ,over_π_assoc,Preadditive.zsmul_comp]

def overNat :
    F.act ⋙ globalTotal T A (C := C) ≅ globalTotal T A ⋙ F.act :=
  NatIso.ofComponents (fun R => F.over R) (fun a => F.over_naturality a)

variable {F} in
@[reassoc]
lemma Point.incl_over (p : F.Point) :
    (globalTotal T A).map (p.incl R) ≫ (F.over R).hom =
      p.incl ((globalTotal T A).obj R) := by
  ext t n
  rw [NatTrans.comp_app,comp_f]
  apply rπ_ext; rintro _ c i rfl
  rw [Category.assoc,over_π,Preadditive.comp_zsmul,lπ,Global.app_π_assoc,
    ← NatTrans.comp_app,rπ]
  obtain rfl | h := eq_or_ne i p.base
  · have : sign F c p.base = 1 := by simp [sign,Cell.prodSign,p.deg]
    rw [p.deg,sub_zero,this,one_smul,incl_π,incl_π_assoc,Global.map_π]
  · rw [incl_π_ne _ _ _ _ _ h,incl_π_ne_assoc _ _ _ _ _ h]
    erw [NatTrans.app_zero, comp_zero, smul_zero, zero_comp]

@[reassoc]
lemma over_project (c) :
    (F.over R).hom ≫ F.act.map (Global.project R c) =
      Global.project (F.act.obj R) c ≫
        (F.actBase ((evaluation _ _).obj c) R).hom := by
  ext t n
  rw [NatTrans.comp_app,NatTrans.comp_app,comp_f,comp_f]
  apply π_ext; rintro _ i rfl
  rw [Category.assoc,Category.assoc,act_map_π,actBase_π,Global.project_f,Global.project_f]
  have hd : (cech A).deg c.vertex = 0 := Chart.deg_zero.mpr c.vertex_vertex
  have hs : sign F c.vertex i = 1 := by rw [sign,Cell.prodSign]; simp only; rw [hd]; simp
  conv_lhs =>
    rhs; erw [← Category.assoc]
  erw [over_π_assoc F R t n (n-F.cell.deg i) c.vertex i, hs,one_smul,lπ,hd,sub_zero]
  erw [Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) ((F.π R t n _ i).naturality _).symm

variable (X : T ⥤ Chart A ⥤ C)

def overObj :
    (globalTotal T A).obj (F.cochain.obj X) ≅ F.act.obj ((globalComplex T A).obj X) :=
  (globalTotal T A).mapIso (F.actSingle₀ X).symm ≪≫
    F.over _ ≪≫ F.act.mapIso (Global.single₀ X)

@[reassoc]
lemma overObj_hom :
    (F.overObj X).hom =
      (globalTotal T A).map (F.actSingle₀ X).inv ≫
      (F.over _).hom ≫ F.act.map (Global.single₀ X).hom := rfl

@[reassoc]
lemma single₀_overObj :
    (globalTotal T A).map (F.actSingle₀ X).hom ≫ (F.overObj X).hom =
      (F.over _).hom ≫ F.act.map (Global.single₀ X).hom := by
  rw [overObj_hom,← Functor.map_comp_assoc,Iso.hom_inv_id,(globalTotal T A).map_id,Category.id_comp]

variable {F} in
@[reassoc]
lemma Point.inclObj_overObj (p : F.Point) :
    (globalTotal T A).map (p.inclObj X) ≫ (F.overObj X).hom =
      (Global.single₀ X).hom ≫ p.incl _ := by
  rw [inclObj,Functor.map_comp,Category.assoc,single₀_overObj,
    incl_over_assoc,incl_naturality]

variable {X} in
@[reassoc]
lemma overObj_naturality {Y : T ⥤ Chart A ⥤ C} (a : X ⟶ Y) :
    (globalTotal T A).map (F.cochain.map a) ≫ (F.overObj Y).hom =
      (F.overObj X).hom ≫ F.act.map ((globalComplex T A).map a) := by
  rw [← cancel_epi ((globalTotal T A).map (F.actSingle₀ X).hom),
    ← Functor.map_comp_assoc,← actSingle₀_naturality,Functor.map_comp,
    Category.assoc,single₀_overObj,over_naturality_assoc,single₀_overObj_assoc,
    ← F.act.map_comp,← F.act.map_comp,Global.single₀_naturality]

def overObjNat :
    F.cochain ⋙ globalTotal T A (C := C) ≅ globalComplex T A ⋙ F.act :=
  NatIso.ofComponents (fun X => F.overObj X) (fun a => F.overObj_naturality a)

end Formal
namespace Slot

variable (ps : List (Cut T)) (X : T ⥤ Chart A ⥤ C)

/-- Global complex on a slot. -/
def over (ps : List (Cut T)) (R : ChDiagram T (Chart A ⥤ C)) :
    (globalTotal T A).obj ((slot ps).obj R) ≅ (slot ps).obj ((globalTotal T A).obj R) :=
  (slotFormal ps).over R

def overObj :
    (globalTotal T A).obj ((slotObj ps).obj X) ≅ (slot ps).obj ((globalComplex T A).obj X) :=
  (slotFormal ps).overObj X

@[reassoc]
lemma res_over (R : ChDiagram T (Chart A ⥤ C)) :
    (globalTotal T A).map (res ps R) ≫ (over ps R).hom =
      res ps ((globalTotal T A).obj R) :=
  (point ps).incl_over R

@[reassoc]
lemma resObj_overObj :
    (globalTotal T A).map (resObj ps X) ≫ (overObj ps X).hom =
      (Global.single₀ X).hom ≫ res ps _ :=
  (point ps).inclObj_overObj X

@[reassoc]
lemma over_project (R : ChDiagram T (Chart A ⥤ C)) (c) :
    (over ps R).hom ≫ (slot ps).map (Global.project R c) =
      Global.project ((slot ps).obj R) c ≫
        (base ((evaluation _ _).obj c) ps R).hom :=
  (slotFormal ps).over_project R c

@[reassoc]
lemma single₀_overObj :
    (globalTotal T A).map (single₀ ps X).hom ≫ (overObj ps X).hom =
      (over ps _).hom ≫ (slot ps).map (Global.single₀ X).hom :=
  (slotFormal ps).single₀_overObj X

@[reassoc]
lemma over_naturality {R S : ChDiagram T (Chart A ⥤ C)} (a : R ⟶ S) :
    (globalTotal T A).map ((slot ps).map a) ≫ (over ps S).hom =
      (over ps R).hom ≫ (slot ps).map ((globalTotal T A).map a) :=
  (slotFormal ps).over_naturality a

@[reassoc]
lemma overObj_naturality {X Y : T ⥤ Chart A ⥤ C} (a : X ⟶ Y) :
    (globalTotal T A).map ((slotObj ps).map a) ≫ (overObj ps Y).hom =
      (overObj ps X).hom ≫ (slot ps).map ((globalComplex T A).map a) :=
  (slotFormal ps).overObj_naturality a

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
