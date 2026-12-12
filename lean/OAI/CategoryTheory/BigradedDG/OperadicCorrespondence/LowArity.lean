import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Comparison
import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.ContextActions

/-!
Given lifts of objects, we construct the action in arities zero, one and two and verify
compatibility with tensor products.
-/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open _root_.CategoryTheory Morita.BundledCategory DG
open _root_.CategoryTheory.MonoidalCategory

/-- Object lifting for strict functors into a relabeling. -/
def EssentiallySurjective {A B : DG.DGCat} (f : A ⟶ B) : Prop :=
  ∀ {C : DG.DGCat} (g : C ⟶ B) (p : C.Obj → A.Obj),
    (∀ a, f.obj (p a) = g.obj a) →
      ∃ l : C ⟶ A, l.obj = p ∧ l ≫ f = g

universe v u
variable {C : Type u} [SubstitutionSystem.{v} C]

structure LiftedAction (F : SplitDiagram (TermContext C) DG.DGCat) where
  categories : Contexts C → Morita.BundledCategory
  inc (x : Contexts C) : (categories x).dgCategory ⟶ F.obj x.ctx
  fullyFaithful (x) : FullyFaithful (inc x)
  essentiallySurjective (x) : EssentiallySurjective (inc x)
  all (c : C) : Function.Surjective (inc (atom c)).obj
  cutFullyFaithful (x y : Contexts C) : FullyFaithful (F.split (Contexts.cuts x y))
  unitObj : categories Contexts.nil
  actOnLabels {x y : Contexts C} : (x.env ⟶ y.env) → ((categories x).dgCategory ⟶ (categories y).dgCategory)
  actOnLabels_id (x : Contexts C) : actOnLabels (𝟙 x.env) = 𝟙 _
  actOnLabels_comp {x y z : Contexts C} (f : x.env ⟶ y.env) (g : y.env ⟶ z.env) :
    actOnLabels (f ≫ g) = actOnLabels f ≫ actOnLabels g
  actOnLabels_inc {x y : Contexts C} (f : x.env ⟶ y.env) :
    actOnLabels f ≫ inc y = inc x ≫ F.map f.active
  tensorObj {x y} : categories x → categories y → categories (x++y)
  assoc {x y z} (a : categories x) (b : categories y) (c : categories z) :
    tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  left {x} (a : categories x) : tensorObj unitObj a = a
  right {x} (a : categories x) : tensorObj a unitObj = a
  tensorMap {x y x' y' : Contexts C} {f : x.env ⟶ x'.env} {g : y.env ⟶ y'.env}
      {h : (x++y).env ⟶ (x'++y').env} (w : Contexts.TensorSquare f g h)
      (a : categories x) (b : categories y) :
    (actOnLabels h).obj (tensorObj a b) = tensorObj ((actOnLabels f).obj a) ((actOnLabels g).obj b)

  tensorObj_inc {x y} (a : categories x) (b : categories y) :
    (inc (x++y) ≫ F.split (Contexts.cuts x y)).obj (tensorObj a b)
      = ((inc x).obj a, (inc y).obj b)

variable {F : SplitDiagram (TermContext C) DG.DGCat}

abbrev split (F : SplitDiagram (TermContext C) DG.DGCat) (x y : Contexts C) :=
  F.split (Contexts.cuts x y)

namespace LiftedAction
variable (Z : LiftedAction F) {x y z : Contexts C}

def pair : Binary (Z.categories x) (Z.categories y) (Z.categories (x++y)) where
  obj := Z.tensorObj
  arrow := liftHom
    (A := (Z.categories x).dgCategory ⊗ (Z.categories y).dgCategory) (B := (Z.categories (x++y)).dgCategory)
    (Z.inc x ⊗ₘ Z.inc y) (Z.inc (x++y) ≫ split F x y)
    ((Z.fullyFaithful _).comp (Z.cutFullyFaithful _ _))
    (fun p => Z.tensorObj p.1 p.2) (fun p => Z.tensorObj_inc p.1 p.2)

/-- Evaluation in F on lines. -/
def includeClass (l : BundledHom (Z.categories x)) : CohomologyArrow (F.obj x.ctx) :=
  mapClass (Z.inc _) l

lemma includeClass_one (a : Z.categories x) : Z.includeClass (.id a) = .id ((Z.inc x).obj a) :=
  mapClass_one ..

lemma includeClass_actOnLabels (f : x.env ⟶ y.env) (l : BundledHom (Z.categories x)) :
    Z.includeClass (mapClass (Z.actOnLabels f) l) = mapClass (F.map f.active)
      (Z.includeClass l) := by
  unfold includeClass; rw [← mapClass_comp, Z.actOnLabels_inc, mapClass_comp]

lemma includeClass_pair (l : BundledHom (Z.categories x)) (m : BundledHom (Z.categories y)) :
    mapClass (split F x y) (Z.includeClass (Z.pair.mapBundledHom l m)) =
      tensorClass (Z.includeClass l) (Z.includeClass m) := by
  unfold includeClass
  rw [← mapClass_comp, ← mapClass_tensorClass]
  exact liftHom_mapClass
    (A := (Z.categories x).dgCategory ⊗ (Z.categories y).dgCategory) (B := (Z.categories (x++y)).dgCategory)
    (Z.inc x ⊗ₘ Z.inc y) (Z.inc (x++y) ≫ split F x y)
    ((Z.fullyFaithful _).comp (Z.cutFullyFaithful _ _))
    (fun p => Z.tensorObj p.1 p.2) (fun p => Z.tensorObj_inc p.1 p.2)
    (tensorClass l m)

lemma eq_of_fullyFaithful {D : DG.DGCat} {d : F.obj x.ctx ⟶ D} (hd : FullyFaithful d)
    {l l' : BundledHom (Z.categories x)}
    (s : l.src = l'.src) (t : l.tgt = l'.tgt)
    (h : mapClass d (Z.includeClass l) = mapClass d (Z.includeClass l')) :
    l = l' :=
  ((Z.fullyFaithful x).comp hd).cancel s t (by rw [mapClass_comp, mapClass_comp]; exact h)

private lemma cut3 (F : SplitDiagram (TermContext C) DG.DGCat)
    (l : CohomologyArrow (F.obj (x++y++z).ctx)) :
    mapClass (F.obj x.ctx ◁ split F y z) (mapClass (split F x (y++z)) l) =
      mapClass (α_ _ _ _).hom
        (mapClass (split F x y ▷ F.obj z.ctx) (mapClass (split F (x++y) z) l)) := by
  rw [← mapClass_comp, ← mapClass_comp, ← mapClass_comp]
  exact congrArg (fun f => mapClass f l) (F.coassoc
    (Contexts.cuts x y) (Contexts.cuts y z)
    (Contexts.cuts (x++y) z) (Contexts.cuts x (y++z))
    (Contexts.fst_fst ..) (Contexts.fst_snd ..) (Contexts.snd_snd ..)).symm

lemma pair_assoc (l : BundledHom (Z.categories x)) (m : BundledHom (Z.categories y))
    (n : BundledHom (Z.categories z)) :
    Z.pair.mapBundledHom (Z.pair.mapBundledHom l m) n = Z.pair.mapBundledHom l
      (Z.pair.mapBundledHom m n) := by
  have peel : FullyFaithful (F.obj x.ctx ◁ split F y z) := by
    rw [← id_tensorHom]
    exact (FullyFaithful.id _).tensor (Z.cutFullyFaithful _ _)
  refine Z.eq_of_fullyFaithful (x := x++y++z) ((Z.cutFullyFaithful x (y++z)).comp peel)
    (Z.assoc ..) (Z.assoc ..) ?_
  rw [mapClass_comp, mapClass_comp]
  change mapClass _ (mapClass (split F x (y++z)) _) = mapClass _ (mapClass (split F x (y++z)) _)
  erw [cut3 F, Z.includeClass_pair, Z.includeClass_pair, mapClass_right, mapClass_left]
  erw [Z.includeClass_pair, Z.includeClass_pair, mapClass_assoc]

open BraidedCategory

lemma isEmpty_nil : IsEmpty (Slot (Contexts.nil (C := C)).ctx) := ⟨fun i => Fin.elim0 i⟩

lemma split_nil (F : SplitDiagram (TermContext C) DG.DGCat) (x : Contexts C) :
    split F x Contexts.nil ≫ F.obj x.ctx ◁ (F.unit isEmpty_nil).hom =
      (ρ_ _).inv := by
  unfold split
  erw [F.flip (Contexts.cuts x Contexts.nil).flip, Category.assoc,
    ← braiding_naturality_left, ← Category.assoc,
    F.cons (Contexts.cuts x Contexts.nil).flip (Contexts.fst_nil x) isEmpty_nil,
    leftUnitor_inv_braiding]

lemma pair_left (l : BundledHom (Z.categories x)) : Z.pair.mapBundledHom (.id Z.unitObj) l = l := by
  refine Z.eq_of_fullyFaithful (Z.cutFullyFaithful Contexts.nil x) (Z.left _) (Z.left _) ?_
  apply mapClass_iso ((F.unit isEmpty_nil).hom ▷ F.obj x.ctx)
  erw [Z.includeClass_pair, Z.includeClass_one, mapClass_right, mapClass_one,
    ← mapClass_comp, F.cons (Contexts.cuts Contexts.nil x) (Contexts.snd_nil x) isEmpty_nil, mapClass_lunit]
  rfl

lemma pair_right (l : BundledHom (Z.categories x)) :
    Z.pair.mapBundledHom l (.id Z.unitObj) = l := by
  refine Z.eq_of_fullyFaithful (Z.cutFullyFaithful x Contexts.nil) (Z.right _) (Z.right _) ?_
  apply mapClass_iso (F.obj x.ctx ◁ (F.unit isEmpty_nil).hom)
  erw [Z.includeClass_pair, Z.includeClass_one, mapClass_left, mapClass_one,
    ← mapClass_comp, split_nil, mapClass_runit]
  rfl

lemma pair_tensorMap {u v : Contexts C} {f : x.env ⟶ u.env} {g : y.env ⟶ v.env}
    {h : (x++y).env ⟶ (u++v).env} (w : Contexts.TensorSquare f g h)
    (l : BundledHom (Z.categories x)) (m : BundledHom (Z.categories y)) :
    mapClass (Z.actOnLabels h) (Z.pair.mapBundledHom l m) =
      Z.pair.mapBundledHom (mapClass (Z.actOnLabels f) l) (mapClass (Z.actOnLabels g) m) := by
  refine Z.eq_of_fullyFaithful (Z.cutFullyFaithful _ _) (Z.tensorMap w ..) (Z.tensorMap w ..) ?_
  erw [Z.includeClass_actOnLabels, Z.includeClass_pair, Z.includeClass_actOnLabels,
      Z.includeClass_actOnLabels, ← mapClass_comp,
    F.natural (Contexts.cuts ..) (Contexts.cuts ..) h.active f.active g.active w.l w.r,
    mapClass_comp, Z.includeClass_pair, mapClass_tensorClass]

def contextAction : ContextAction C where
  categories := Z.categories
  unitObj := Z.unitObj
  action f := inducedFunctor (Z.actOnLabels f)
  pair := Z.pair
  id := by intros; rw [inducedFunctor_over,Z.actOnLabels_id,mapClass_id]
  comp := by intros; rw [inducedFunctor_over,inducedFunctor_over,inducedFunctor_over,Z.actOnLabels_comp,mapClass_comp]
  assoc := Z.pair_assoc
  left := Z.pair_left
  right := Z.pair_right
  natural := by
    intro _ _ _ _ _ _ _ w l m
    rw [inducedFunctor_over, inducedFunctor_over, inducedFunctor_over, Z.pair_tensorMap w l m]

lemma includeClass_act (f : x.env ⟶ y.env) (l : BundledHom (Z.categories x)) :
    Z.includeClass (Z.contextAction.act f l) = mapClass (F.map f.active) (Z.includeClass l) := by
  change Z.includeClass (x := y) ((inducedFunctor (Z.actOnLabels f)).mapBundledHom l) = _
  rw [inducedFunctor_over, Z.includeClass_actOnLabels]

lemma eval_null (p : Contexts.nil.env ⟶ x.env) (e : (F.obj Contexts.nil.ctx).Obj) :
    (Z.inc x).obj (Z.contextAction.null p) = (F.map p.active).obj e := by
  have h := congrArg (fun f => f.obj Z.unitObj) (Z.actOnLabels_inc p)
  change _ = (F.map p.active).obj ((Z.inc _).obj Z.unitObj) at h
  refine h.trans (congrArg _ ?_)
  exact (objectsFunctor.mapIso (F.unit isEmpty_nil)).toEquiv.injective rfl

end LiftedAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open DG _root_.CategoryTheory Morita.BundledCategory

variable {C : Type*} [SubstitutionSystem C]

namespace LowArityAction

abbrev two (a b : C) := atom a ++ atom b

abbrev three (a b c : C) := atom a ++ atom b ++ atom c

abbrev value (X : SplitDiagram (TermContext C) DG.DGCat) (x : Contexts C) := X.obj x.ctx

abbrev mapActive (X : SplitDiagram (TermContext C) DG.DGCat) {x y : Contexts C}
    (f : x.env ⟶ y.env) :
    value X x ⟶ value X y :=
  X.activeCat.map f

end LowArityAction

open LowArityAction

structure LowArityAction (X : SplitDiagram (TermContext C) DG.DGCat) where
  unaryCategories : C → Morita.BundledCategory
  unaryMap (a) : (unaryCategories a).dgCategory ⟶ value X (atom a)
  binaryObj {a b} : unaryCategories a → unaryCategories b → (value X (two a b)).Obj
  ternaryObj {a b c} : unaryCategories a → unaryCategories b → unaryCategories c → (value X (three a b c)).Obj
  view {a b} (x : unaryCategories a) (y : unaryCategories b) :
    (split X (atom a) (atom b)).obj (binaryObj x y) = ((unaryMap a).obj x, (unaryMap b).obj y)
  front {a b c} (x : unaryCategories a) (y : unaryCategories b) (z : unaryCategories c) :
    (split X (two a b) (atom c)).obj (ternaryObj x y z) = (binaryObj x y, (unaryMap c).obj z)
  back {a b c} (x : unaryCategories a) (y : unaryCategories b) (z : unaryCategories c) :
    (split X (atom a) (two b c)).obj (ternaryObj x y z) = ((unaryMap a).obj x, binaryObj y z)

namespace LowArityAction
variable {X : SplitDiagram (TermContext C) DG.DGCat}

structure Restriction (R : LowArityAction X) (a : C) where
  sourceCategory : Morita.BundledCategory
  low : sourceCategory.dgCategory ⟶ (R.unaryCategories a).dgCategory

variable {R : LowArityAction X} {a b c : C}

abbrev Restriction.leg (P : R.Restriction a) : P.sourceCategory.dgCategory ⟶ value X (atom a) :=
  P.low ≫ R.unaryMap a

abbrev Restriction.binaryObj (P : R.Restriction a) (Q : R.Restriction b) (x : P.sourceCategory)
    (y : Q.sourceCategory) :=
  R.binaryObj (P.low.obj x) (Q.low.obj y)

abbrev Restriction.ternaryObj (P : R.Restriction a) (Q : R.Restriction b) (H : R.Restriction c)
    (x : P.sourceCategory) (y : Q.sourceCategory) (z : H.sourceCategory) :=
  R.ternaryObj (P.low.obj x) (Q.low.obj y) (H.low.obj z)

variable (P : R.Restriction a) (Q : R.Restriction b) (H : R.Restriction c)

abbrev binary (a b c : C) := (two a b).env ⟶ (atom c).env

abbrev nullary (a : C) := Contexts.nil.env ⟶ (atom a).env

structure RealizesBinary (f : binary a b c) (o : Binary P.sourceCategory Q.sourceCategory
      H.sourceCategory) :
    Prop where
  picture (x : BundledHom P.sourceCategory) (y : BundledHom Q.sourceCategory) :
    ∃ p : (value X (two a b)).bundled.cohomology (P.binaryObj Q x.src y.src) (P.binaryObj Q x.tgt y.tgt),
      mapClass (split X (atom a) (atom b)) (.ofHom p)
        = tensorClass (mapClass P.leg x) (mapClass Q.leg y) ∧
      mapClass (mapActive X f) (.ofHom p) = mapClass H.leg (o.mapBundledHom x y)
  whiskerRight {e} (g : (three a b e).env ⟶ (two c e).env)
    (w : Contexts.TensorSquare f (𝟙 (atom e).env) g)
    (x : P.sourceCategory) (y : Q.sourceCategory) (z : R.unaryCategories e) :
    (mapActive X g).obj (R.ternaryObj (P.low.obj x) (Q.low.obj y) z)
      = R.binaryObj (H.low.obj (o x y)) z
  whiskerLeft {e} (g : (three e a b).env ⟶ (two e c).env)
    (w : Contexts.TensorSquare (𝟙 (atom e).env) f g)
    (x : R.unaryCategories e) (y : P.sourceCategory) (z : Q.sourceCategory) :
    (mapActive X g).obj (R.ternaryObj x (P.low.obj y) (Q.low.obj z))
      = R.binaryObj x (H.low.obj (o y z))

structure RealizesNullary (f : nullary a) (v : P.sourceCategory) : Prop where
  arrives (x) : (mapActive X f).obj x = P.leg.obj v
  whiskerRight {e} (g : (Contexts.nil ++ atom e).env ⟶ (two a e).env)
    (w : Contexts.TensorSquare f (𝟙 (atom e).env) g)
    (x : R.unaryCategories e) :
    (mapActive X g).obj ((R.unaryMap e).obj x) = R.binaryObj (P.low.obj v) x
  whiskerLeft {e} (g : (atom e ++ Contexts.nil).env ⟶ (two e a).env)
    (w : Contexts.TensorSquare (𝟙 (atom e).env) f g)
    (x : R.unaryCategories e) :
    (mapActive X g).obj ((R.unaryMap e).obj x) = R.binaryObj x (P.low.obj v)

variable {P Q H}

lemma RealizesBinary.arrives {f : binary a b c} {o : Binary P.sourceCategory Q.sourceCategory
      H.sourceCategory}
    (h : RealizesBinary P Q H f o) (x : P.sourceCategory) (y : Q.sourceCategory) :
    (mapActive X f).obj (P.binaryObj Q x y) = H.leg.obj (o x y) := by
  obtain ⟨_, _, k⟩ := h.picture (.id x) (.id y)
  exact congrArg BundledHom.src k

end LowArityAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArityAction

noncomputable section

open DG _root_.CategoryTheory Morita.BundledCategory MonoidalCategory

variable {C : Type*} [SubstitutionSystem C] {X : SplitDiagram (TermContext C) DG.DGCat}
variable {x y z : Contexts C}

def Coherent (X : SplitDiagram (TermContext C) DG.DGCat) : Prop :=
  ∀ x y, FullyFaithful (split X x y)

abbrev ContextArrow (X : SplitDiagram (TermContext C) DG.DGCat) (x : Contexts C) :=
  CohomologyArrow (value X x)

def SplitsAs (p : ContextArrow X x) (q : ContextArrow X y) (r : ContextArrow X (x++y)) : Prop :=
  mapClass (split X x y) r = tensorClass p q

lemma SplitsAs.unique (firm : Coherent X) {p : ContextArrow X x} {q : ContextArrow X y}
    {r r' : ContextArrow X (x++y)} (h : SplitsAs p q r) (k : SplitsAs p q r')
    (hs : r.src = r'.src) (ht : r.tgt = r'.tgt) :
    r = r' :=
  (firm x y).cancel hs ht (h.trans k.symm)

lemma SplitsAs.tensorMap {p : ContextArrow X x} {q : ContextArrow X y} {r : ContextArrow X (x++y)}
    (tr : SplitsAs p q r)
    {x' y' : Contexts C} {f : x.env ⟶ x'.env} {g : y.env ⟶ y'.env}
    {h : (x++y).env ⟶ (x'++y').env} (w : Contexts.TensorSquare f g h) :
    SplitsAs (mapClass (mapActive X f) p) (mapClass (mapActive X g) q)
      (mapClass (mapActive X h) r) := by
  unfold SplitsAs
  erw [← mapClass_comp, X.natural (Contexts.cuts ..) (Contexts.cuts ..)
    h.active f.active g.active w.l w.r, mapClass_comp, tr, mapClass_tensorClass]
  rfl

private lemma split_assoc (r : ContextArrow X (x++y++z)) :
    mapClass (value X x ◁ split X y z) (mapClass (split X x (y++z)) r) =
      mapClass (α_ _ _ _).hom
        (mapClass (split X x y ▷ value X z) (mapClass (split X (x++y) z) r)) := by
  rw [← mapClass_comp, ← mapClass_comp, ← mapClass_comp]
  exact congrArg (fun f => mapClass f r) (X.coassoc
    (Contexts.cuts x y) (Contexts.cuts y z)
    (Contexts.cuts (x++y) z) (Contexts.cuts x (y++z))
    (Contexts.fst_fst ..) (Contexts.fst_snd ..) (Contexts.snd_snd ..)).symm

lemma SplitsAs.assoc (firm : Coherent X)
    {p : ContextArrow X x} {q : ContextArrow X y} {t : ContextArrow X z}
    {l : ContextArrow X (x++y)} {r : ContextArrow X (y++z)} {s : ContextArrow X (x++y++z)}
    (hl : SplitsAs p q l) (hr : SplitsAs q t r)
    (h : SplitsAs l t s)
    (hs : (split X x (y++z)).obj s.src = (p.src, r.src))
    (ht : (split X x (y++z)).obj s.tgt = (p.tgt, r.tgt)) :
    SplitsAs p r s := by
  have rich : FullyFaithful (value X x ◁ split X y z) := by
    rw [← id_tensorHom]
    exact (FullyFaithful.id _).tensor (firm _ _)
  refine rich.cancel hs ht ?_
  erw [split_assoc s, h, mapClass_right, mapClass_left, hl, hr, mapClass_assoc]

/-- Chosen point of empty. -/
def unitObj (X : SplitDiagram (TermContext C) DG.DGCat) : (value X Contexts.nil).Obj :=
  (X.unit LiftedAction.isEmpty_nil).inv.obj ()

lemma subsingleton_empty (x y : (value X Contexts.nil).Obj) : x = y :=
  (objectsFunctor.mapIso (X.unit LiftedAction.isEmpty_nil)).toEquiv.injective rfl

def emptyId (X : SplitDiagram (TermContext C) DG.DGCat) : ContextArrow X Contexts.nil :=
  .id (unitObj X)

lemma SplitsAs.emptyId_left (p : ContextArrow X x) : SplitsAs (emptyId X) p p := by
  unfold SplitsAs emptyId
  apply mapClass_iso ((X.unit LiftedAction.isEmpty_nil).hom ▷ value X x)
  erw [mapClass_right, mapClass_one, ← mapClass_comp,
    X.cons (Contexts.cuts Contexts.nil x) (Contexts.snd_nil x) LiftedAction.isEmpty_nil, mapClass_lunit]
  rfl

lemma SplitsAs.emptyId_right (p : ContextArrow X x) : SplitsAs p (emptyId X) p := by
  unfold SplitsAs emptyId
  apply mapClass_iso (value X x ◁ (X.unit LiftedAction.isEmpty_nil).hom)
  erw [mapClass_left, mapClass_one, ← mapClass_comp, LiftedAction.split_nil, mapClass_runit]
  rfl

lemma act_id (p : ContextArrow X x) : mapClass (mapActive X (𝟙 x.env)) p = p := by
  erw [mapActive, X.activeCat.map_id, mapClass_id]

lemma step (f : x.env ⟶ y.env) (g : y.env ⟶ z.env) (p : ContextArrow X x) :
    mapClass (mapActive X g) (mapClass (mapActive X f) p) = mapClass (mapActive X (f ≫ g)) p := by
  unfold mapActive
  erw [X.activeCat.map_comp, mapClass_comp]
  rfl

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArityAction

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArityAction

noncomputable section

open DG _root_.CategoryTheory Morita.BundledCategory MonoidalCategory

variable {C : Type*} [SubstitutionSystem C]
variable {X Y : SplitDiagram (TermContext C) DG.DGCat}
variable (R : LowArityAction X) (k : X ⟶ Y)

section
variable {x y : Contexts C}

lemma app_split {z : (value X (x++y)).Obj} {a : (value X x).Obj} {b : (value X y).Obj}
    (e : (split X x y).obj z = (a, b)) :
    (split Y x y).obj ((k.app _).obj z) = ((k.app _).obj a, (k.app _).obj b) :=
  (congrArg (fun f => f.obj z) (k.split (Contexts.cuts x y))).trans
    (congrArg (k.app x.ctx ⊗ₘ k.app y.ctx).obj e)

lemma app_mapActive (f : x.env ⟶ y.env) (z : (value X x).Obj) :
    (mapActive Y f).obj ((k.app _).obj z) = (k.app _).obj ((mapActive X f).obj z) :=
  congrArg (fun g => g.obj z) (k.natural f.active).symm

end

def post : LowArityAction Y where
  unaryCategories := R.unaryCategories
  unaryMap a := R.unaryMap a ≫ k.app _
  binaryObj x y := (k.app _).obj (R.binaryObj x y)
  ternaryObj x y z := (k.app _).obj (R.ternaryObj x y z)
  view x y := app_split k (R.view x y)
  front x y z := app_split k (R.front x y z)
  back x y z := app_split k (R.back x y z)

variable {R} {a b c : C}

def Restriction.post (P : R.Restriction a) : (R.post k).Restriction a where
  sourceCategory := P.sourceCategory
  low := P.low

lemma Restriction.leg_post (P : R.Restriction a) : (P.post k).leg = P.leg ≫ k.app _ :=
  (Category.assoc ..).symm

variable {P : R.Restriction a} {Q : R.Restriction b} {H : R.Restriction c}

lemma RealizesBinary.post {f : binary a b c} {o : Binary P.sourceCategory Q.sourceCategory
      H.sourceCategory}
    (h : RealizesBinary P Q H f o) :
    RealizesBinary (P.post k) (Q.post k) (H.post k) f o where
  picture x y := by
    obtain ⟨p, t, r⟩ := h.picture x y
    let s := mapClass (k.app (two a b).ctx) (.ofHom p)
    refine ⟨s.val, ?_, ?_⟩
    · change mapClass (split Y _ _) (mapClass _ (.ofHom p)) = _
      erw [← mapClass_comp, k.split (Contexts.cuts ..), mapClass_comp, t, mapClass_tensorClass,
        Restriction.leg_post, Restriction.leg_post, mapClass_comp P.leg, mapClass_comp Q.leg]
    · change mapClass (mapActive Y f) (mapClass _ (.ofHom p)) = _
      erw [← mapClass_comp, ← k.natural f.active, mapClass_comp, r, Restriction.leg_post,
          mapClass_comp H.leg]
      rfl
  whiskerRight g w x y z :=
    (app_mapActive k g _).trans (congrArg (k.app _).obj (h.whiskerRight g w x y z))
  whiskerLeft g w x y z :=
    (app_mapActive k g _).trans (congrArg (k.app _).obj (h.whiskerLeft g w x y z))

lemma RealizesNullary.post {f : nullary a} {v : P.sourceCategory}
    (h : RealizesNullary P f v) : RealizesNullary (P.post k) f v where

  arrives x :=
    (congrArg (mapActive Y f).obj (subsingleton_empty x ((k.app _).obj (unitObj X)))).trans <|
      (app_mapActive k f _).trans (congrArg (k.app _).obj (h.arrives _))
  whiskerRight g w x :=
    (app_mapActive k g _).trans (congrArg (k.app _).obj (h.whiskerRight g w x))
  whiskerLeft g w x :=
    (app_mapActive k g _).trans (congrArg (k.app _).obj (h.whiskerLeft g w x))

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArityAction

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArityAction

noncomputable section

open DG _root_.CategoryTheory Morita.BundledCategory

variable {C : Type*} [SubstitutionSystem C] {X : SplitDiagram (TermContext C) DG.DGCat} {a b c : C}

structure PairedLegs (R S : LowArityAction X) (a : C) where
  l : R.Restriction a
  r : S.Restriction a
  fullyFaithfulL : FullyFaithful l.leg
  fullyFaithfulR : FullyFaithful r.leg
  onto : Function.Surjective r.leg.obj

variable {R S : LowArityAction X}

abbrev PairedLegs.correspondence (P : PairedLegs R S a) :
    Correspondence P.l.sourceCategory P.r.sourceCategory where
  ambientCategory := _
  l := P.l.leg
  r := P.r.leg
  fullL := P.fullyFaithfulL
  fullR := P.fullyFaithfulR
  onto := P.onto

structure NullaryLift (P : PairedLegs R S a) (f : nullary a) where
  l : P.l.sourceCategory
  r : P.r.sourceCategory
  realizesNullaryL : RealizesNullary P.l f l
  realizesNullaryR : RealizesNullary P.r f r

namespace NullaryLift
variable {P : PairedLegs R S a} {f : nullary a} (h : NullaryLift P f)

def matching : P.correspondence.Matching h.l h.r :=
  isoOf ((h.realizesNullaryL.arrives (unitObj X)).symm.trans (h.realizesNullaryR.arrives _))

lemma isoClass_eq_mapClass : isoClass h.matching = mapClass (mapActive X f) (emptyId X) := by
  unfold matching emptyId
  rw [isoClass_of, mapClass_one, h.realizesNullaryL.arrives]

end NullaryLift

structure BinaryLift (P : PairedLegs R S a) (Q : PairedLegs R S b) (H : PairedLegs R S c)
    (f : binary a b c) where
  l : Binary P.l.sourceCategory Q.l.sourceCategory H.l.sourceCategory
  r : Binary P.r.sourceCategory Q.r.sourceCategory H.r.sourceCategory
  realizesBinaryL : RealizesBinary P.l Q.l H.l f l
  realizesBinaryR : RealizesBinary P.r Q.r H.r f r

variable {P : PairedLegs R S a} {Q : PairedLegs R S b} {H : PairedLegs R S c}
variable {x x' : P.l.sourceCategory} {u u' : P.r.sourceCategory} {y y' : Q.l.sourceCategory}
  {v v' : Q.r.sourceCategory}

abbrev CompatibleTensor (P : PairedLegs R S a) (Q : PairedLegs R S b)
    (x : P.l.sourceCategory) (u : P.r.sourceCategory) (y : Q.l.sourceCategory)
      (v : Q.r.sourceCategory) :=
  (value X (two a b)).bundled.Iso (P.l.binaryObj Q.l x y) (P.r.binaryObj Q.r u v)

theorem get_binaryObj (firm : Coherent X) (s : P.correspondence.Matching x u)
    (t : Q.correspondence.Matching y v) :
    ∃ i : CompatibleTensor P Q x u y v,
      SplitsAs (x := atom a) (y := atom b) (isoClass s) (isoClass t) (isoClass i) :=
  isoClass_lift _ (firm (atom a) (atom b)) (crossIso s t)
    (R.view (P.l.low.obj x) (Q.l.low.obj y))
    (S.view (P.r.low.obj u) (Q.r.low.obj v))

namespace BinaryLift
variable {f : binary a b c} (h : BinaryLift P Q H f) (firm : Coherent X)

private lemma exists_pairLift (firm : Coherent X)
    (s : P.correspondence.Matching x u) (t : Q.correspondence.Matching y v) :
    ∃ k : H.correspondence.Matching (h.l x y) (h.r u v),
      ∀ p : ContextArrow X (two a b),
        SplitsAs (isoClass s) (isoClass t) p →
        p.src = P.l.binaryObj Q.l x y → p.tgt = P.r.binaryObj Q.r u v →
        isoClass k = mapClass (mapActive X f) p := by
  obtain ⟨i, tr⟩ := get_binaryObj firm s t
  obtain ⟨k, e⟩ :=
    isoClass_mapClass (mapActive X f) i (h.realizesBinaryL.arrives x y)
      (h.realizesBinaryR.arrives u v)
  refine ⟨k, ?_⟩
  intro p w a b
  have g : p = isoClass i := SplitsAs.unique firm w tr a b
  rw [g]; exact e

def pairLift (s : P.correspondence.Matching x u) (t : Q.correspondence.Matching y v) :
    H.correspondence.Matching (h.l x y) (h.r u v) :=
  (h.exists_pairLift firm s t).choose

lemma isoClass_eq_mapClass (s : P.correspondence.Matching x u) (t : Q.correspondence.Matching y v)
    (p : ContextArrow X (two a b))
    (w : SplitsAs (isoClass s) (isoClass t) p)
    (a : p.src = P.l.binaryObj Q.l x y)
    (b : p.tgt = P.r.binaryObj Q.r u v) :
    isoClass (h.pairLift firm s t) = mapClass (mapActive X f) p :=
  (h.exists_pairLift firm s t).choose_spec p w a b

lemma sends (s : P.correspondence.Matching x u) (s' : P.correspondence.Matching x' u')
    (t : Q.correspondence.Matching y v) (t' : Q.correspondence.Matching y' v')
    (l : P.l.sourceCategory.cohomology x x') (r : P.r.sourceCategory.cohomology u u')
    (m : Q.l.sourceCategory.cohomology y y') (n : Q.r.sourceCategory.cohomology v v')
    (e : P.correspondence.map s s' l = r) (e' : Q.correspondence.map t t' m = n) :
    H.correspondence.map (h.pairLift firm s t) (h.pairLift firm s' t') (h.l.map l m) =
      h.r.map r n := by
  obtain ⟨i, tr⟩ := get_binaryObj firm s t
  obtain ⟨j, w⟩ := get_binaryObj firm s' t'
  obtain ⟨p, p₁, p₂⟩ := h.realizesBinaryL.picture (.ofHom l) (.ofHom m)
  obtain ⟨q, q₁, q₂⟩ := h.realizesBinaryR.picture (.ofHom r) (.ofHom n)
  have sq : CommutesUpToIso (isoClass i) (isoClass j) (.ofHom p) (.ofHom q) := by
    apply CommutesUpToIso.reflect _ _ _ _ _ (firm (atom a) (atom b))
    erw [tr, w, p₁, q₁]
    exact ((P.correspondence.commutesUpToIso s s' l r).mpr e).pair
      ((Q.correspondence.commutesUpToIso t t' m n).mpr e')
  have g := sq.apply (mapActive X f)
  erw [← h.isoClass_eq_mapClass firm s t _ tr rfl rfl, ← h.isoClass_eq_mapClass firm s' t' _ w rfl rfl, p₂, q₂] at g
  exact (H.correspondence.commutesUpToIso ..).mp g

abbrev compatiblePairing :
    CompatiblePairing P.correspondence Q.correspondence H.correspondence h.l h.r where
  pairLift := h.pairLift firm
  map s s' t t' l m := h.sends firm s s' t t' l _ m _ rfl rfl

end BinaryLift

namespace BinaryLift

lemma left (firm : Coherent X) {u0 : nullary a} (root : NullaryLift P u0)
    {f : binary a b b} (h : BinaryLift P Q Q f)
    (g : (Contexts.nil ++ atom b).env ⟶ (two a b).env)
    (w : Contexts.TensorSquare u0 (𝟙 (atom b).env) g) (e : g ≫ f = 𝟙 _)
    (t : Q.correspondence.Matching y v) :
    isoClass (h.pairLift firm root.matching t) = isoClass t := by
  have k := (SplitsAs.emptyId_left (X := X) (x := atom b) (isoClass t)).tensorMap w
  rw [← root.isoClass_eq_mapClass, act_id] at k
  refine (h.isoClass_eq_mapClass firm root.matching t _ k
    (root.realizesNullaryL.whiskerRight g w (Q.l.low.obj y))
    (root.realizesNullaryR.whiskerRight g w (Q.r.low.obj v))).trans ?_
  erw [step, e, act_id]

lemma right (firm : Coherent X) {u0 : nullary b} (root : NullaryLift Q u0)
    {f : binary a b a} (h : BinaryLift P Q P f)
    (g : (atom a ++ Contexts.nil).env ⟶ (two a b).env)
    (w : Contexts.TensorSquare (𝟙 (atom a).env) u0 g) (e : g ≫ f = 𝟙 _)
    (s : P.correspondence.Matching x u) :
    isoClass (h.pairLift firm s root.matching) = isoClass s := by
  have k := (SplitsAs.emptyId_right (X := X) (x := atom a) (isoClass s)).tensorMap w
  rw [← root.isoClass_eq_mapClass, act_id] at k
  refine (h.isoClass_eq_mapClass firm s root.matching _ k
    (root.realizesNullaryL.whiskerLeft g w (P.l.low.obj x))
    (root.realizesNullaryR.whiskerLeft g w (P.r.low.obj u))).trans ?_
  erw [step, e, act_id]

variable {d e g : C} {D : PairedLegs R S d} {E : PairedLegs R S e} {G : PairedLegs R S g}
variable {z : H.l.sourceCategory} {w : H.r.sourceCategory}

private theorem ternaryObjMatching (firm : Coherent X)
    (i : CompatibleTensor P Q x u y v) (p : H.correspondence.Matching z w) :
    ∃ j : (value X (three a b c)).bundled.Iso
      (P.l.ternaryObj Q.l H.l x y z) (P.r.ternaryObj Q.r H.r u v w),
      SplitsAs (x := two a b) (y := atom c) (isoClass i) (isoClass p) (isoClass j) :=
  isoClass_lift _ (firm (two a b) (atom c)) (crossIso i p)
    (R.front (P.l.low.obj x) (Q.l.low.obj y) (H.l.low.obj z))
    (S.front (P.r.low.obj u) (Q.r.low.obj v) (H.r.low.obj w))

lemma assoc (firm : Coherent X)
    {f : binary a b d} {f' : binary b c e}
    {k : binary d c g} {k' : binary a e g}
    (m : BinaryLift P Q D f) (n : BinaryLift Q H E f')
    (l : BinaryLift D H G k) (r : BinaryLift P E G k')
    (α : (three a b c).env ⟶ (two d c).env)
    (β : (three a b c).env ⟶ (two a e).env)
    (za : Contexts.TensorSquare f (𝟙 (atom c).env) α)
    (zb : Contexts.TensorSquare (𝟙 (atom a).env) f' β)
    (eq : α ≫ k = β ≫ k')
    (s : P.correspondence.Matching x u) (t : Q.correspondence.Matching y v)
      (p : H.correspondence.Matching z w) :
    isoClass (l.pairLift firm (m.pairLift firm s t) p) =
      isoClass (r.pairLift firm s (n.pairLift firm t p)) := by
  obtain ⟨i, ti⟩ := get_binaryObj firm s t
  obtain ⟨h, th⟩ := get_binaryObj firm t p
  obtain ⟨j, tj⟩ := ternaryObjMatching firm i p
  have tj' := SplitsAs.assoc firm ti th tj
    (R.back (P.l.low.obj x) (Q.l.low.obj y) (H.l.low.obj z))
    (S.back (P.r.low.obj u) (Q.r.low.obj v) (H.r.low.obj w))
  have ha := tj.tensorMap za
  have hb := tj'.tensorMap zb
  rw [act_id, ← m.isoClass_eq_mapClass firm s t _ ti rfl rfl] at ha
  rw [act_id, ← n.isoClass_eq_mapClass firm t p _ th rfl rfl] at hb
  erw [l.isoClass_eq_mapClass firm (m.pairLift firm s t) p _ ha
      (m.realizesBinaryL.whiskerRight α za x y (H.l.low.obj z))
      (m.realizesBinaryR.whiskerRight α za u v (H.r.low.obj w)),
    r.isoClass_eq_mapClass firm s (n.pairLift firm t p) _ hb
      (n.realizesBinaryL.whiskerLeft β zb (P.l.low.obj x) y z)
      (n.realizesBinaryR.whiskerLeft β zb (P.r.low.obj u) v w),
    step, step, eq]

end BinaryLift

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArityAction
