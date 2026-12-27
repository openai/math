module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalSingle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TMap

/-!
# Affine reindexing of formal operations

Pulling a diagram back along an affine map of twists transports a formal
operation along its linear part. In particular for slots we apply the
linear part to the list of cuts. Translation is a special case.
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
  {I : Type*} [Preorder I] (F : Formal I T)
  {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  (f : TMap T U)
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

namespace Formal

def push : Formal I U where
  cell := F.cell
  weight i := f.lin (F.weight i)
  mono := f.lin.monotone'.comp F.mono

variable {F} in
def Point.push (p : F.Point) : (F.push f).Point where
  base := p.base
  weight := (congrArg f.lin p.weight).trans (map_zero f.lin)
  deg := p.deg
  inc := p.inc

lemma push_eq (t i) : f.functor.obj (t + F.weight i) = f.functor.obj t + (F.push f).weight i := f.add ..

variable (R : ChDiagram U C)

def pullCorners (t) : (F.corners.obj (f.functor ⋙ R)).obj t ≅
    ((F.push f).corners.obj R).obj (f.functor.obj t) :=
  NatIso.ofComponents (fun i => R.mapIso (eqToIso (F.push_eq f t i))) (by
    intro i j g
    change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
    rw [← R.map_comp, ← R.map_comp]; congr 1)

variable [Finite I]

def pull :
    F.act.obj (f.functor ⋙ R) ≅ f.functor ⋙ (F.push f).act.obj R :=
  NatIso.ofComponents (fun t => (F.cell.totalFunctor.mapIso (F.pullCorners f R t) :)) (by
    intro s t g
    have h :
        (F.corners.obj (f.functor ⋙ R)).map g ≫ (F.pullCorners f R t).hom =
        (F.pullCorners f R s).hom ≫ ((F.push f).corners.obj R).map (f.functor.map g) := by
      ext i : 2
      change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
      rw [← R.map_comp, ← R.map_comp]; congr 1
    have := congrArg (F.cell.totalFunctor.map) h
    rw [Functor.map_comp,Functor.map_comp] at this
    exact this)

@[reassoc]
lemma pull_π (t n q i) :
    ((F.pull f R).hom.app t).f n ≫ (F.push f).π R (f.functor.obj t) n q i =
      F.π (f.functor ⋙ R) t n q i ≫ (R.map (eqToHom (F.push_eq f t i))).f q :=
  F.cell.totalMap_totalπ (F.pullCorners f R t).hom n q i

variable {R} in
@[reassoc]
lemma pull_naturality {S : ChDiagram U C} (a : R ⟶ S) :
    F.act.map (whiskerLeft f.functor a) ≫ (F.pull f S).hom =
      (F.pull f R).hom ≫ whiskerLeft f.functor ((F.push f).act.map a) := by
  ext t : 2
  have h :
      (F.corners.map (whiskerLeft f.functor a)).app t ≫ (F.pullCorners f S t).hom =
      (F.pullCorners f R t).hom ≫ ((F.push f).corners.map a).app (f.functor.obj t) := by
    ext i : 2
    exact (a.naturality _).symm
  have := congrArg (F.cell.totalFunctor.map) h
  rw [Functor.map_comp,Functor.map_comp] at this
  exact this

variable {F} in
@[reassoc]
lemma Point.incl_pull (p : F.Point) :
    p.incl _ ≫ (F.pull f R).hom = whiskerLeft f.functor ((p.push f).incl R) := by
  ext t n
  rw [NatTrans.comp_app,comp_f,whiskerLeft_app]
  apply (F.push f).π_ext R (f.functor.obj t)
  rintro _ i rfl
  erw [Category.assoc,pull_π]
  obtain rfl | h := eq_or_ne i p.base
  · have : (F.push f).cell.deg p.base = 0 := p.deg
    erw [this, sub_zero, incl_π_assoc, (p.push f).incl_π, ← comp_f, Functor.comp_map,
      ← R.map_comp]
    congr 2
  · erw [incl_π_ne_assoc _ _ _ _ _ h, zero_comp, (p.push f).incl_π_ne _ _ _ _ h]

def pullNat :
    (whiskeringLeft T U _).obj f.functor ⋙ F.act (C := C) ≅
      (F.push f).act ⋙ (whiskeringLeft T U _).obj f.functor :=
  NatIso.ofComponents (fun R => F.pull f R) (fun a => F.pull_naturality f a)

/-- Commutation with translation. -/
def translate (u : T) (R : ChDiagram T C) :
    F.act.obj ((TMap.translate u).functor ⋙ R) ≅
      (TMap.translate u).functor ⋙ F.act.obj R :=
  F.pull (TMap.translate u) R

variable {F} in
@[reassoc]
lemma Point.incl_translate (p : F.Point) (u : T) (R : ChDiagram T C) :
    p.incl _ ≫ (F.translate u R).hom = whiskerLeft _ (p.incl R) :=
  p.incl_pull (TMap.translate u) R

@[reassoc]
lemma translate_naturality (u : T) {R S : ChDiagram T C} (a : R ⟶ S) :
    F.act.map (whiskerLeft _ a) ≫ (F.translate u S).hom =
      (F.translate u R).hom ≫ whiskerLeft _ (F.act.map a) :=
  F.pull_naturality (TMap.translate u) a

omit [Finite I] in
lemma translate_eq (u t i) :
    (TMap.translate u).functor.obj (t + F.weight i) =
      (TMap.translate u).functor.obj t + F.weight i :=
  F.push_eq (TMap.translate u) t i

@[reassoc]
lemma translate_π (u : T) (R : ChDiagram T C) (t n q i) :
    ((F.translate u R).hom.app t).f n ≫ F.π R ((TMap.translate u).functor.obj t) n q i =
      F.π ((TMap.translate u).functor ⋙ R) t n q i ≫
        (R.map (eqToHom (F.translate_eq u t i))).f q :=
  F.pull_π (TMap.translate u) R t n q i

@[reassoc]
lemma translate_map {u v : T}
    (g : (TMap.translate u).functor ⟶ (TMap.translate v).functor)
    (R : ChDiagram T C) :
    F.act.map (whiskerRight g R) ≫ (F.translate v R).hom =
      (F.translate u R).hom ≫ whiskerRight g (F.act.obj R) := by
  ext t n
  rw [NatTrans.comp_app,NatTrans.comp_app,comp_f,comp_f,whiskerRight_app]
  apply F.π_ext R ((TMap.translate v).functor.obj t)
  intro q i _
  conv_lhs =>
    erw [Category.assoc]
    rhs; erw [translate_π]
  conv_rhs =>
    erw [Category.assoc]
    rhs; erw [map_π]
  conv_lhs => erw [act_map_π_assoc, whiskerRight_app]
  conv_rhs => erw [translate_π_assoc]
  erw [← comp_f, ← comp_f, ← R.map_comp, ← R.map_comp]
  congr 3

end Formal

namespace Slot
variable (ps : List (Cut T))

open OrderDual

def pushChange :
    ((slotFormal ps).push f).Change (slotFormal (ps.map f.cut)) where
  toChange := CubeLess.dualPerm (finCongr (List.length_map ..).symm)
  weight i := by
    let e : Fin ps.length ≃ Fin (ps.map f.cut).length :=
      finCongr (List.length_map ..).symm
    change f.lin (-(∑ j ∈ ofDual i, (ps.get j).1)) =
      -(∑ j ∈ (ofDual i).map e.toEmbedding, ((ps.map f.cut).get j).1)
    simp [e]

variable (R : ChDiagram U C)

/-- Slot under affine pullback. -/
def pull :
    (slot ps).obj (f.functor ⋙ R) ≅ f.functor ⋙ (slot (ps.map f.cut)).obj R :=
  (slotFormal ps).pull f R ≪≫ isoWhiskerLeft _ ((pushChange f ps).iso.app R)

@[reassoc]
lemma res_pull :
    res ps _ ≫ (pull f ps R).hom = whiskerLeft f.functor (res _ R) := by
  change (point ps).incl _ ≫ ((slotFormal ps).pull f R).hom ≫
    whiskerLeft f.functor ((pushChange f ps).iso.hom.app R) = _
  rw [Formal.Point.incl_pull_assoc, ← whiskerLeft_comp,
    Formal.Change.incl_iso _ _ _ (point _)]
  · rfl
  · rfl
  · rfl

def pullNat :
    (whiskeringLeft T U _).obj f.functor ⋙ slot ps (C := C) ≅
      slot (ps.map f.cut) ⋙ (whiskeringLeft T U _).obj f.functor :=
  (slotFormal ps).pullNat f ≪≫ isoWhiskerRight (pushChange f ps).iso _

variable {R} in
@[reassoc]
lemma pull_naturality {S : ChDiagram U C} (a : R ⟶ S) :
    (slot ps).map (whiskerLeft f.functor a) ≫ (pull f ps S).hom =
      (pull f ps R).hom ≫ whiskerLeft f.functor ((slot _).map a) :=
  (pullNat f ps).hom.naturality a

variable (X : U ⥤ C)

/-- Slot on objects under affine pullback. -/
def pullObj :
    (slotObj ps).obj (f.functor ⋙ X) ≅ f.functor ⋙ (slotObj (ps.map f.cut)).obj X :=
  (single₀ ps _).symm ≪≫ pull f ps (X ⋙ single C _ 0) ≪≫
    isoWhiskerLeft _ (single₀ _ X)

@[reassoc]
lemma single₀_pullObj :
    (single₀ ps (f.functor ⋙ X)).hom ≫ (pullObj f ps X).hom =
      (pull f ps (X ⋙ single C _ 0)).hom ≫ whiskerLeft f.functor (single₀ _ X).hom := by
  rw [pullObj,Iso.trans_hom,Iso.symm_hom,Iso.hom_inv_id_assoc]; rfl

@[reassoc]
lemma resObj_pullObj :
    resObj ps _ ≫ (pullObj f ps X).hom = whiskerLeft f.functor (resObj _ X) := by
  erw [← res_single₀, Category.assoc, single₀_pullObj, res_pull_assoc f ps (X ⋙ single C _ 0),
    ← whiskerLeft_comp, res_single₀]

def pullObjNat :
    (whiskeringLeft T U _).obj f.functor ⋙ slotObj ps (C := C) ≅
      slotObj (ps.map f.cut) ⋙ (whiskeringLeft T U _).obj f.functor :=
  isoWhiskerLeft _ ((slotFormal ps).single₀Act).symm ≪≫
    (isoWhiskerLeft ((whiskeringRight U _ _).obj (single C (up ℤ) 0)) (pullNat f ps) ≪≫
      isoWhiskerRight (slotFormal (ps.map f.cut)).single₀Act ((whiskeringLeft T U _).obj f.functor))

variable {X} in
@[reassoc]
lemma pullObj_naturality {Y : U ⥤ C} (a : X ⟶ Y) :
    (slotObj ps).map (whiskerLeft f.functor a) ≫ (pullObj f ps Y).hom =
      (pullObj f ps X).hom ≫ whiskerLeft f.functor ((slotObj _).map a) :=
  (pullObjNat f ps).hom.naturality a

/-- Slot and translation. -/
def translate (u : T) (R : ChDiagram T C) :
    (slot ps).obj ((TMap.translate u).functor ⋙ R) ≅
      (TMap.translate u).functor ⋙ (slot ps).obj R :=
  (slotFormal ps).translate u R

@[reassoc]
lemma res_translate (u : T) (R : ChDiagram T C) :
    res ps _ ≫ (translate ps u R).hom = whiskerLeft _ (res ps R) :=
  (point ps).incl_translate u R

@[reassoc]
lemma translate_naturality (u : T) {R S : ChDiagram T C} (a : R ⟶ S) :
    (slot ps).map (whiskerLeft _ a) ≫ (translate ps u S).hom =
      (translate ps u R).hom ≫ whiskerLeft _ ((slot ps).map a) :=
  (slotFormal ps).translate_naturality u a

@[reassoc]
lemma translate_map {u v : T}
    (g : (TMap.translate u).functor ⟶ (TMap.translate v).functor)
    (R : ChDiagram T C) :
    (slot ps).map (whiskerRight g R) ≫ (translate ps v R).hom =
      (translate ps u R).hom ≫ whiskerRight g ((slot ps).obj R) :=
  (slotFormal ps).translate_map g R

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
