module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalTotal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TotalSingle

/-!
# Single complexes for formal operations

The action on single complexes is given by `Formal.cochain`.
We provide projections and restriction maps for that operation.
Also shift isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex Functor
open ComplexShape (up)

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {I : Type*} [Preorder I] [Finite I] (F : Formal I T)
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]


namespace Formal

section
variable (X : T ⥤ C)

/-- Projection on terms of `cochain`. Zero off degree. -/
def πObj (t n i) : ((F.cochain.obj X).obj t).X n ⟶ X.obj (t + F.weight i) :=
  F.cell.π ((F.corners.obj X).obj t) n i

lemma πObj_zero (t) {n i} (h : F.cell.deg i ≠ n) : F.πObj X t n i = 0 :=
  F.cell.π_zero _ h

lemma πObj_ext (t) {n} {A : C} {a b : A ⟶ ((F.cochain.obj X).obj t).X n}
    (h : ∀ i, F.cell.deg i = n → a ≫ F.πObj X t n i = b ≫ F.πObj X t n i) : a = b :=
  F.cell.π_ext _ h

@[reassoc]
lemma map_πObj {s t} (f : s ⟶ t) (n i) :
    ((F.cochain.obj X).map f).f n ≫ F.πObj X t n i =
      F.πObj X s n i ≫ X.map (homOfLE (add_le_add_left f.le (F.weight i))) :=
  F.cell.cochainMap_π ((F.corners.obj X).map f) n i

variable {X} in
@[reassoc]
lemma cochain_map_πObj {Y : T ⥤ C} (a : X ⟶ Y) (t n i) :
    ((F.cochain.map a).app t).f n ≫ F.πObj Y t n i =
      F.πObj X t n i ≫ a.app (t + F.weight i) :=
  F.cell.cochainMap_π ((F.corners.map a).app t) n i

def actSingle₀ : F.act.obj (X ⋙ single C (up ℤ) 0) ≅ F.cochain.obj X :=
  NatIso.ofComponents (fun t => F.cell.totalSingle₀ ((F.corners.obj X).obj t))
    (fun f => F.cell.totalSingle₀_naturality ((F.corners.obj X).map f))

@[reassoc]
lemma actSingle₀_πObj (t n i) :
    ((F.actSingle₀ X).hom.app t).f n ≫ F.πObj X t n i =
      F.π (X ⋙ single C _ 0) t n 0 i ≫
        (singleObjXSelf (up ℤ) 0 (X.obj (t + F.weight i))).hom :=
  F.cell.totalSingle₀_π ((F.corners.obj X).obj t) n i

variable {X} in
@[reassoc]
lemma actSingle₀_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    F.act.map (whiskerRight a (single C (up ℤ) 0)) ≫ (F.actSingle₀ Y).hom =
    (F.actSingle₀ X).hom ≫ F.cochain.map a := by
  ext t : 2
  exact F.cell.totalSingle₀_naturality ((F.corners.map a).app t)

def single₀Act :
    (whiskeringRight T _ _).obj (single C (up ℤ) 0) ⋙ F.act ≅ F.cochain :=
  NatIso.ofComponents (fun X => F.actSingle₀ X) (fun a => F.actSingle₀_naturality a)

def actSingle (k : ℤ) :
    F.act.obj (X ⋙ single C (up ℤ) k) ≅ F.cochain.obj X ⋙ shiftFunctor _ (-k) :=
  NatIso.ofComponents (fun t => F.cell.totalSingle ((F.corners.obj X).obj t) k)
    (fun f => F.cell.totalSingle_naturality ((F.corners.obj X).map f) k)

variable {X} in
@[reassoc]
lemma actSingle_naturality {Y : T ⥤ C} (a : X ⟶ Y) (k : ℤ) :
    F.act.map (whiskerRight a (single C (up ℤ) k)) ≫ (F.actSingle Y k).hom =
    (F.actSingle X k).hom ≫ whiskerRight (F.cochain.map a) _ := by
  ext t : 2
  exact F.cell.totalSingle_naturality ((F.corners.map a).app t) k

namespace Point
variable {F} (p : F.Point)

def inclObj : X ⋙ single C (up ℤ) 0 ⟶ F.cochain.obj X :=
  p.incl _ ≫ (F.actSingle₀ X).hom

variable {X} in
@[reassoc]
lemma inclObj_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    whiskerRight a (single C _ 0) ≫ p.inclObj Y = p.inclObj X ≫ F.cochain.map a := by
  rw [inclObj, p.incl_naturality_assoc, actSingle₀_naturality,
    ← Category.assoc, inclObj]

/-- Restriction into degree zero term of object complex. -/
def incl₀ (t) : X.obj t ⟶ ((F.cochain.obj X).obj t).X 0 :=
  (singleObjXSelf (up ℤ) 0 _).inv ≫ ((p.inclObj X).app t).f 0

@[reassoc]
lemma incl₀_πObj (t) :
    p.incl₀ X t ≫ F.πObj X t 0 p.base = X.map (eqToHom (p.eq t)) := by
  erw [incl₀, inclObj, NatTrans.comp_app, comp_f, Category.assoc, Category.assoc,
    actSingle₀_πObj, p.incl_π_assoc]
  erw [Functor.comp_map, single_map_f_self, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

@[reassoc]
lemma incl₀_πObj_ne (t) {i} (h : i ≠ p.base) :
    p.incl₀ X t ≫ F.πObj X t 0 i = 0 := by
  erw [incl₀, inclObj, NatTrans.comp_app, comp_f, Category.assoc, Category.assoc,
    actSingle₀_πObj, p.incl_π_ne_assoc _ _ _ _ h, zero_comp, comp_zero]

@[reassoc]
lemma map_incl₀ {s t} (f : s ⟶ t) :
    X.map f ≫ p.incl₀ X t = p.incl₀ X s ≫ ((F.cochain.obj X).map f).f 0 := by
  symm
  erw [incl₀, incl₀, Category.assoc, ← comp_f, ← (p.inclObj X).naturality, comp_f,
    Functor.comp_map, single_map_f_self, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

variable {X} in
@[reassoc]
lemma app_incl₀ {Y : T ⥤ C} (a : X ⟶ Y) (t) :
    a.app t ≫ p.incl₀ Y t = p.incl₀ X t ≫ ((F.cochain.map a).app t).f 0 := by
  symm
  erw [incl₀, incl₀, Category.assoc, ← comp_f, ← NatTrans.comp_app, ← inclObj_naturality,
    NatTrans.comp_app, comp_f, whiskerRight_app, single_map_f_self,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc]
lemma incl₀_d (t k) : p.incl₀ X t ≫ ((F.cochain.obj X).obj t).d 0 k = 0 := by
  erw [incl₀, Category.assoc, Hom.comm, single_obj_d (up ℤ) 0 (X.obj t), zero_comp, comp_zero]

instance [Subsingleton I] : IsIso (p.inclObj X) := by unfold inclObj; infer_instance

lemma isIso_incl₀ (t) (h : ∀ i, F.cell.deg i = 0 → i = p.base) : IsIso (p.incl₀ X t) := by
  let e := X.mapIso (eqToIso (p.eq t))
  have h' : p.incl₀ X t ≫ F.πObj X t 0 p.base = e.hom := incl₀_πObj ..
  refine ⟨F.πObj X t 0 p.base ≫ e.inv, by rw [← Category.assoc, h', Iso.hom_inv_id], ?_⟩
  apply πObj_ext; intro i hi
  rw [h i hi, Category.id_comp, Category.assoc, h', Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Point
end

section
variable (R : ChDiagram T C) (k : ℤ)

def shiftAct : F.act.obj R ⋙ shiftFunctor _ k ≅ F.act.obj (R ⋙ shiftFunctor _ k) :=
  NatIso.ofComponents (fun t => F.cell.totalShift ((F.corners.obj R).obj t) k)
    (fun f => F.cell.totalShift_naturality ((F.corners.obj R).map f) k)

variable {R} in
@[reassoc]
lemma shiftAct_naturality {S : ChDiagram T C} (a : R ⟶ S) :
    whiskerRight (F.act.map a) _ ≫ (F.shiftAct S k).hom =
      (F.shiftAct R k).hom ≫ F.act.map (whiskerRight a _) := by
  ext t : 2
  exact F.cell.totalShift_naturality ((F.corners.map a).app t) k

@[reassoc]
lemma shiftAct_π (t n q i) :
    ((F.shiftAct R k).hom.app t).f n ≫ F.π _ t n q i =
      ((F.cell.deg i * k).negOnePow : ℤ) • F.π R t (n+k) (q+k) i :=
  F.cell.totalShift_totalπ ((F.corners.obj R).obj t) k n q i

variable {F} in
@[reassoc]
lemma Point.shiftAct_incl (p : F.Point) :
    whiskerRight (p.incl R) _ ≫ (F.shiftAct R k).hom =
      p.incl (R ⋙ shiftFunctor _ k) := by
  ext t n
  apply π_ext; rintro _ i rfl
  rw [NatTrans.comp_app, comp_f, Category.assoc, shiftAct_π]
  obtain rfl | h := eq_or_ne i p.base
  · rw [p.deg, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul,
      sub_zero, p.incl_π]
    exact p.incl_π R t (n+k)
  · rw [p.incl_π_ne _ _ _ _ h]
    change ((p.incl R).app t).f (n+k) ≫
      (((F.cell.deg i*k).negOnePow : ℤ) • F.π R t (n+k) (n-F.cell.deg i+k) i) = 0
    rw [Preadditive.comp_zsmul, p.incl_π_ne _ _ _ _ h, smul_zero]

def shiftActNat :
    F.act ⋙ (whiskeringRight T _ _).obj (shiftFunctor (CochainComplex C ℤ) k) ≅
      (whiskeringRight T _ _).obj (shiftFunctor _ k) ⋙ F.act :=
  NatIso.ofComponents (fun R => F.shiftAct R k) (fun a => F.shiftAct_naturality k a)
end
end Formal

namespace Slot
variable (ps : List (Cut T)) (X : T ⥤ C)

def single₀ : (slot ps).obj (X ⋙ single C (up ℤ) 0) ≅ (slotObj ps).obj X :=
  (slotFormal ps).actSingle₀ X

variable {X} in
@[reassoc]
lemma single₀_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    (slot ps).map (whiskerRight a (single C (up ℤ) 0)) ≫ (single₀ ps Y).hom =
      (single₀ ps X).hom ≫ (slotObj ps).map a :=
  (slotFormal ps).actSingle₀_naturality a

def slotSingle (k : ℤ) :
    (slot ps).obj (X ⋙ single C (up ℤ) k) ≅ (slotObj ps).obj X ⋙ shiftFunctor _ (-k) :=
  (slotFormal ps).actSingle X k

/-- Restriction for slot on object diagrams. -/
def resObj : X ⋙ single C (up ℤ) 0 ⟶ (slotObj ps).obj X :=
  (point ps).inclObj X

variable {X} in
@[reassoc]
lemma resObj_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    whiskerRight a (single C _ 0) ≫ resObj ps Y = resObj ps X ≫ (slotObj ps).map a :=
  (point ps).inclObj_naturality a

@[reassoc]
lemma res_single₀ :
    res ps _ ≫ (single₀ ps X).hom = resObj ps X := rfl

def res₀ (t) : X.obj t ⟶ (((slotObj ps).obj X).obj t).X 0 :=
  (point ps).incl₀ X t

lemma res₀_eq (t) :
    res₀ ps X t =
      (singleObjXSelf (up ℤ) 0 _).inv ≫ ((resObj ps X).app t).f 0 := rfl

instance (t) : IsIso (res₀ ps X t) :=
  (point ps).isIso_incl₀ X t (fun i => (degree_zero ps i).mp)

@[reassoc]
lemma map_res₀ {s t} (f : s ⟶ t) :
    X.map f ≫ res₀ ps X t = res₀ ps X s ≫ (((slotObj ps).obj X).map f).f 0 :=
  (point ps).map_incl₀ X f

variable {X} in
@[reassoc]
lemma app_res₀ {Y : T ⥤ C} (a : X ⟶ Y) (t) :
    a.app t ≫ res₀ ps Y t = res₀ ps X t ≫ (((slotObj ps).map a).app t).f 0 :=
  (point ps).app_incl₀ a t

@[reassoc]
lemma res₀_d (t k) : res₀ ps X t ≫ (((slotObj ps).obj X).obj t).d 0 k = 0 :=
  (point ps).incl₀_d X t k

instance : IsIso (resObj [] X) := by
  rw [← res_single₀]
  infer_instance

def shift (R : ChDiagram T C) (k : ℤ) :
    (slot ps).obj R ⋙ shiftFunctor _ k ≅ (slot ps).obj (R ⋙ shiftFunctor _ k) :=
  (slotFormal ps).shiftAct R k

@[reassoc]
lemma res_shift (R : ChDiagram T C) (k : ℤ) :
    whiskerRight (res ps R) _ ≫ (shift ps R k).hom = res ps (R ⋙ shiftFunctor _ k) :=
  (point ps).shiftAct_incl R k

@[reassoc]
lemma shift_naturality {R S : ChDiagram T C} (a : R ⟶ S) (k : ℤ) :
    whiskerRight ((slot ps).map a) _ ≫ (shift ps S k).hom =
      (shift ps R k).hom ≫ (slot ps).map (whiskerRight a _) :=
  (slotFormal ps).shiftAct_naturality k a

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
