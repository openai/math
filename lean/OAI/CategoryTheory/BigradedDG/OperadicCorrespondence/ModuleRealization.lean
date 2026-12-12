import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.LowArity
import OAI.CategoryTheory.DG.SplitRestriction

/-!
The lifted operations give a module correspondence with fully faithful legs.
-/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open DG _root_.CategoryTheory Morita.BundledCategory LowArityAction

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]
variable {p : C → D} (r : SubstitutionMap p)

abbrev onPullback (Y : SplitDiagram (TermContext D) DG.DGCat) :=
  r.preservesSlots.toPreservesCuts.pullObj Y

section Cuts
variable (Y : SplitDiagram (TermContext D) DG.DGCat)

private lemma cuts_change {x y z : TermContext D}
    {f f' : z ⟶ x} {g g' : z ⟶ y} (h : Cuts f g) (h' : Cuts f' g')
    (u : f = f') (v : g = g') : Y.split h = Y.split h' := by
  subst u; subst v; rfl

lemma split_pullback (a b : C) :
    split (onPullback r Y) (atom a) (atom b) =
      split Y (atom (p a)) (atom (p b)) :=
  cuts_change Y (r.preservesSlots.toPreservesCuts.cuts (Contexts.cuts ..)) (Contexts.cuts ..)
    (r.toSelect ..) (r.toSelect ..)

lemma pullback_head (a b c : C) :
    split (onPullback r Y) (two a b) (atom c) =
      split Y (two (p a) (p b)) (atom (p c)) :=
  cuts_change Y (r.preservesSlots.toPreservesCuts.cuts (Contexts.cuts ..)) (Contexts.cuts ..)
    (r.toSelect ..) (r.toSelect ..)

lemma pullback_tail (a b c : C) :
    split (onPullback r Y) (atom a) (two b c) =
      split Y (atom (p a)) (two (p b) (p c)) :=
  cuts_change Y (r.preservesSlots.toPreservesCuts.cuts (Contexts.cuts ..)) (Contexts.cuts ..)
    (r.toSelect ..) (r.toSelect ..)

end Cuts

section Zip

/-- Projected equation left. -/
private lemma map_tensorSquare {x y x' y' : Contexts C} {f : x.env ⟶ x'.env}
    {g : y.env ⟶ y'.env} {h : (x++y).env ⟶ (x'++y').env}
    (w : Contexts.TensorSquare f g h) :
    (r.activeFunctor.map h).underlying ≫ r.functor.map (Contexts.fst x' y') =
      r.functor.map (Contexts.fst x y) ≫ (r.activeFunctor.map f).underlying ∧
    (r.activeFunctor.map h).underlying ≫ r.functor.map (Contexts.snd x' y') =
      r.functor.map (Contexts.snd x y) ≫ (r.activeFunctor.map g).underlying :=
  ⟨(r.functor.map_comp h.underlying _).symm.trans ((congrArg r.functor.map w.l).trans
      (r.functor.map_comp ..)),
    (r.functor.map_comp h.underlying _).symm.trans ((congrArg r.functor.map w.r).trans
      (r.functor.map_comp ..))⟩

variable {a b c e : C}

lemma pullback_whiskerRight {f : binary a b c} {g : (three a b e).env ⟶ (two c e).env}
    (w : Contexts.TensorSquare f (𝟙 (atom e).env) g) :
    Contexts.TensorSquare (x := two (p a) (p b)) (x' := atom (p c))
      (r.activeFunctor.map f) (𝟙 (atom (p e)).env) (r.activeFunctor.map g) := by
  have t := map_tensorSquare r w
  unfold Contexts.fst Contexts.snd at t
  rw [r.toSelect, r.toSelect, r.toSelect, r.toSelect, r.activeFunctor.map_id] at t
  exact ⟨t.1, t.2⟩

lemma pullback_whiskerLeft {f : binary a b c} {g : (three e a b).env ⟶ (two e c).env}
    (w : Contexts.TensorSquare (𝟙 (atom e).env) f g) :
    Contexts.TensorSquare (y := two (p a) (p b)) (y' := atom (p c))
      (𝟙 (atom (p e)).env) (r.activeFunctor.map f) (r.activeFunctor.map g) := by
  have t := map_tensorSquare r w
  unfold Contexts.fst Contexts.snd at t
  rw [r.toSelect, r.toSelect, r.toSelect, r.toSelect, r.activeFunctor.map_id] at t
  exact ⟨t.1, t.2⟩

lemma pullback_prior {f : nullary a} {g : (Contexts.nil (C := C) ++ atom e).env ⟶ (two a e).env}
    (w : Contexts.TensorSquare f (𝟙 (atom e).env) g) :
    Contexts.TensorSquare (x := Contexts.nil) (x' := atom (p a))
      (r.activeFunctor.map f) (𝟙 (atom (p e)).env) (r.activeFunctor.map g) := by
  have t := map_tensorSquare r w
  unfold Contexts.fst Contexts.snd at t
  rw [r.toSelect, r.toSelect, r.toSelect, r.toSelect, r.activeFunctor.map_id] at t
  exact ⟨t.1, t.2⟩

lemma pullback_later {f : nullary a} {g : (atom e ++ Contexts.nil (C := C)).env ⟶ (two e a).env}
    (w : Contexts.TensorSquare (𝟙 (atom e).env) f g) :
    Contexts.TensorSquare (y := Contexts.nil) (y' := atom (p a))
      (𝟙 (atom (p e)).env) (r.activeFunctor.map f) (r.activeFunctor.map g) := by
  have t := map_tensorSquare r w
  unfold Contexts.fst Contexts.snd at t
  rw [r.toSelect, r.toSelect, r.toSelect, r.toSelect, r.activeFunctor.map_id] at t
  exact ⟨t.1, t.2⟩

end Zip

namespace LiftedAction
variable {Y : SplitDiagram (TermContext D) DG.DGCat}
variable (Z : LiftedAction Y)

private lemma sees_tensorObj {x y : Contexts D} (a : Z.categories x) (b : Z.categories y) :
    (split Y x y).obj ((Z.inc _).obj (Z.tensorObj a b)) =
      ((Z.inc x).obj a, (Z.inc y).obj b) :=
  Z.tensorObj_inc a b

def lowArityAction : LowArityAction (onPullback r Y) where
  unaryCategories a := Z.categories (atom (p a))
  unaryMap _ := Z.inc _
  binaryObj x y := (Z.inc _).obj (Z.tensorObj x y)
  ternaryObj x y z := (Z.inc _).obj (Z.tensorObj (Z.tensorObj x y) z)
  view := by intros; erw [split_pullback,sees_tensorObj]; rfl
  front := by intros; erw [pullback_head,sees_tensorObj]; rfl
  back := by intros; erw [pullback_tail,Z.assoc,sees_tensorObj]; rfl

private lemma sees_tensorMap {x y x' y' : Contexts D} {f : x.env ⟶ x'.env}
    {g : y.env ⟶ y'.env} {h : (x++y).env ⟶ (x'++y').env}
    (w : Contexts.TensorSquare f g h) (a : Z.categories x) (b : Z.categories y) :
    (mapActive Y h).obj ((Z.inc _).obj (Z.tensorObj a b)) =
      (Z.inc _).obj (Z.tensorObj ((Z.actOnLabels f).obj a) ((Z.actOnLabels g).obj b)) :=
  (congrArg (fun k => k.obj (Z.tensorObj a b)) (Z.actOnLabels_inc h).symm).trans
    (congrArg (Z.inc _).obj (Z.tensorMap w a b))

private lemma fixed {x : Contexts D} (z : Z.categories x) :
    (Z.actOnLabels (𝟙 x.env)).obj z = z := by
  rw [Z.actOnLabels_id]; rfl

private lemma from_left {x y x' : Contexts D} {f : x.env ⟶ x'.env}
    {h : (x++y).env ⟶ (x'++y).env}
    (w : Contexts.TensorSquare f (𝟙 y.env) h) (a : Z.categories x) (b : Z.categories y)
    (c : Z.categories x') (e : c = (Z.actOnLabels f).obj a) :
    (mapActive Y h).obj ((Z.inc _).obj (Z.tensorObj a b)) =
      (Z.inc _).obj (Z.tensorObj c b) := by
  rw [Z.sees_tensorMap w, e, fixed]

private lemma from_right {x y y' : Contexts D} {g : y.env ⟶ y'.env}
    {h : (x++y).env ⟶ (x++y').env}
    (w : Contexts.TensorSquare (𝟙 x.env) g h) (a : Z.categories x) (b : Z.categories y)
    (c : Z.categories y') (e : c = (Z.actOnLabels g).obj b) :
    (mapActive Y h).obj ((Z.inc _).obj (Z.tensorObj a b)) =
      (Z.inc _).obj (Z.tensorObj a c) := by
  rw [Z.sees_tensorMap w, e, fixed]

variable {a b c : C}

lemma realizesNullary (P : (Z.lowArityAction r).Restriction a)
    (f : nullary a) (v : P.sourceCategory) (hv : P.low.obj v = Z.contextAction.nullaryAlong r f) :
    RealizesNullary P f v where
  arrives x := by
    change _ = (Z.inc (atom (p a))).obj (P.low.obj v)
    rw [hv]
    exact (Z.eval_null (x := atom (p a)) (r.activeFunctor.map f) x).symm
  whiskerRight g w x := by
    have k := Z.from_left (pullback_prior r w) Z.unitObj x _ hv
    erw [Z.left] at k
    exact k
  whiskerLeft g w x := by
    have k := Z.from_right (pullback_later r w) x Z.unitObj _ hv
    erw [Z.right] at k
    exact k

private lemma sees_two {x y z : Contexts D} (f : (x++y).env ⟶ z.env)
    (l : BundledHom (Z.categories x)) (m : BundledHom (Z.categories y)) :
    Z.includeClass ((Z.contextAction.two f).mapBundledHom l m) = mapClass (mapActive Y f)
      (Z.includeClass (Z.pair.mapBundledHom l m)) := by
  erw [Z.contextAction.two_over, Z.includeClass_act]
  rfl

private lemma via (P : (Z.lowArityAction r).Restriction a) (x : BundledHom P.sourceCategory) :
    mapClass P.leg x = Z.includeClass (x := atom (p a)) (mapClass P.low x) :=
  mapClass_comp P.low ((Z.lowArityAction r).unaryMap a) x

lemma realizesBinary (P : (Z.lowArityAction r).Restriction a)
    (Q : (Z.lowArityAction r).Restriction b) (H : (Z.lowArityAction r).Restriction c)
    (f : binary a b c) (o : Binary P.sourceCategory Q.sourceCategory H.sourceCategory)
    (agree : ∀ x y, mapClass H.low (o.mapBundledHom x y) =
      (Z.contextAction.binaryAlong r f).mapBundledHom (mapClass P.low x) (mapClass Q.low y)) :
    RealizesBinary P Q H f o := by
  have obj (x y) :
      H.low.obj (o x y) = (Z.contextAction.binaryAlong r f) (P.low.obj x) (Q.low.obj y) :=
    congrArg BundledHom.src (agree (.id x) (.id y))
  constructor
  · intro x y
    let l : BundledHom (Z.categories (atom (p a))) := mapClass P.low x
    let m : BundledHom (Z.categories (atom (p b))) := mapClass Q.low y
    refine ⟨(Z.includeClass (Z.pair.mapBundledHom l m)).val, ?_, ?_⟩
    · erw [split_pullback, via, via]
      exact Z.includeClass_pair l m
    · erw [via, agree]
      exact (Z.sees_two (z := atom (p c)) (r.activeFunctor.map f) l m).symm
  · intro e g w x y z
    let u := Z.tensorObj (x := atom (p a)) (y := atom (p b)) (P.low.obj x) (Q.low.obj y)
    exact Z.from_left (pullback_whiskerRight r w) u z _ (obj x y)
  · intro e g w x y z
    let u := Z.tensorObj (x := atom (p a)) (y := atom (p b)) (P.low.obj y) (Q.low.obj z)
    have k := Z.from_right (pullback_whiskerLeft r w) x u _ (obj y z)
    unfold u at k
    erw [← Z.assoc] at k
    exact k

end LiftedAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open DG _root_.CategoryTheory Morita.BundledCategory LowArityAction
open DG.SplitSeam.Slot

variable {d : SplitSeam.{0}} {X : SplitDiagram (TermContext d.Slot) DG.DGCat}
variable {P Q : Type} {T : Composition P} {U : Composition Q}

structure ModuleRealization (X : SplitDiagram (TermContext d.Slot) DG.DGCat) (i : d.Node)
    (j : d.East)
    (W : LeftAction T) (p : P) where
  lowArityAction : LowArityAction X
  endMap : (T.hom p p).dgCategory ⟶ (lowArityAction.unaryCategories (arrow i i)).dgCategory
  east : (W.module p).dgCategory ⟶ (lowArityAction.unaryCategories (SplitSeam.Slot.east j i)).dgCategory
  unit : RealizesNullary (R := lowArityAction) ⟨T.hom p p, endMap⟩ (SplitSeam.entry i) (T.unit p)
  compose : RealizesBinary (R := lowArityAction) ⟨_, endMap⟩ ⟨_, endMap⟩ ⟨_, endMap⟩ (SplitSeam.composeArrows i i i) T.compose
  actLeft : RealizesBinary (R := lowArityAction) ⟨_, endMap⟩ ⟨_, east⟩ ⟨_, east⟩ (SplitSeam.actEast j i i) W.actLeft

variable {i : d.Node} {j : d.East} {p : P} {q : Q} {W : LeftAction T} {V : LeftAction U}

namespace ModuleRealization
variable (l : ModuleRealization X i j W p)

abbrev actionLeg : l.lowArityAction.Restriction (arrow i i) := ⟨_, l.endMap⟩

abbrev moduleLeg : l.lowArityAction.Restriction (SplitSeam.Slot.east j i) := ⟨_, l.east⟩

def FullyFaithfulLegs : Prop := FullyFaithful l.actionLeg.leg ∧ FullyFaithful l.moduleLeg.leg

def Surjective : Prop :=
  Function.Surjective l.actionLeg.leg.obj ∧ Function.Surjective l.moduleLeg.leg.obj

end ModuleRealization

structure CommonRefinement (l : ModuleRealization X i j W p) (r : ModuleRealization X i j V q) :
    Prop where
  coherent : Coherent X
  left : l.FullyFaithfulLegs
  right : r.FullyFaithfulLegs
  surjective : r.Surjective

namespace CommonRefinement
variable {l : ModuleRealization X i j W p} {r : ModuleRealization X i j V q}
  (k : CommonRefinement l r)

abbrev a : PairedLegs l.lowArityAction r.lowArityAction (arrow i i) :=
  ⟨l.actionLeg, r.actionLeg, k.left.1, k.right.1, k.surjective.1⟩

abbrev e : PairedLegs l.lowArityAction r.lowArityAction (SplitSeam.Slot.east j i) :=
  ⟨l.moduleLeg, r.moduleLeg, k.left.2, k.right.2, k.surjective.2⟩

abbrev nullaryLift : NullaryLift k.a (SplitSeam.entry i) :=
  ⟨_, _, l.unit, r.unit⟩

abbrev compose : BinaryLift k.a k.a k.a (SplitSeam.composeArrows i i i) :=
  ⟨_, _, l.compose, r.compose⟩

abbrev actLeft : BinaryLift k.a k.e k.e (SplitSeam.actEast j i i) :=
  ⟨_, _, l.actLeft, r.actLeft⟩

open Operations.ValidComposite

def moduleComparison : ModuleComparison W V p q where
  A := k.a.correspondence
  E := k.e.correspondence
  unit := k.nullaryLift.matching
  Compose := k.compose.compatiblePairing k.coherent
  ActLeft := k.actLeft.compatiblePairing k.coherent
  assoc s t v :=
    let h := Operations.compose i i i
    isoClass_inj (BinaryLift.assoc k.coherent k.compose k.compose k.compose k.compose _ _
      (tensorMap_head h _) (tensorMap_tail h _) (agree h h h h) s t v)

  left s := isoClass_inj (BinaryLift.left k.coherent k.nullaryLift k.compose _
    (tensorMap_partialLiftL i _) (unitL (Operations.compose i i i)) s)
  right s := isoClass_inj (BinaryLift.right k.coherent k.nullaryLift k.compose _
    (tensorMap_partialLiftR _ i) (unitR (Operations.compose i i i)) s)
  mix s t v :=
    let h := Operations.compose i i i
    let g := Operations.actLeft j i i
    isoClass_inj (BinaryLift.assoc k.coherent k.compose k.actLeft k.actLeft k.actLeft _ _
      (tensorMap_head h _) (tensorMap_tail g _) (agree h g g g) s t v)
  start s := isoClass_inj (BinaryLift.left k.coherent k.nullaryLift k.actLeft _
    (tensorMap_partialLiftL i _) (unitL (Operations.actLeft j i i)) s)

end CommonRefinement

namespace ModuleRealization
variable (l : ModuleRealization X i j W p)
variable {Y : SplitDiagram (TermContext d.Slot) DG.DGCat} (k : X ⟶ Y)

def post : ModuleRealization Y i j W p where
  lowArityAction := l.lowArityAction.post k
  endMap := l.endMap
  east := l.east
  unit := l.unit.post k
  compose := l.compose.post k
  actLeft := l.actLeft.post k

lemma actionLeg_post : (l.post k).actionLeg.leg = l.actionLeg.leg ≫ k.app _ :=
  l.actionLeg.leg_post k

lemma moduleLeg_post : (l.post k).moduleLeg.leg = l.moduleLeg.leg ≫ k.app _ :=
  l.moduleLeg.leg_post k

lemma fullyFaithfulLegs_post (hl : l.FullyFaithfulLegs)
    (ha : FullyFaithful (k.app (atom (arrow i i)).ctx))
    (he : FullyFaithful (k.app (atom (SplitSeam.Slot.east j i)).ctx)) : (l.post k).FullyFaithfulLegs := by
  rw [FullyFaithfulLegs, actionLeg_post, moduleLeg_post]
  exact ⟨hl.1.comp ha, hl.2.comp he⟩

end ModuleRealization

namespace Relabeling
variable {S : Morita.BundledCategory} (j : Relabeling S)

lemma fullyFaithful : FullyFaithful j.forget :=
  fun _ _ => Algebra.BigradedComplex.CochainMap.quasiIso_id _

lemma onto : Function.Surjective j.forget.obj := j.key.surjective

lemma mapClass_forget (x : BundledHom j.category) : mapClass j.forget x = j.forgetClass x :=
  (inducedFunctor_over ..).symm.trans (j.forgetOnHomology_over x)

end Relabeling

namespace LiftedAction
variable {C : Type*} [SubstitutionSystem C] {s : d.Slot → C}
  {Y : SplitDiagram (TermContext C) DG.DGCat}
variable (Z : LiftedAction Y) (r : SubstitutionMap s) (i : d.Node) (j : d.East)

abbrev endRestriction : (Z.lowArityAction r).Restriction (arrow i i) :=
  ⟨(Z.contextAction.composition r).hom i i, (Z.contextAction.composition r).relabeling.forget⟩

abbrev eastRestriction : (Z.lowArityAction r).Restriction (SplitSeam.Slot.east j i) :=
  ⟨(Z.contextAction.leftAction r j).module i, (Z.contextAction.leftAction r j).relabeling.forget⟩

private lemma actionLeg_mapClass (x : BundledHom (Z.endRestriction r i).sourceCategory) :
    mapClass (Z.endRestriction r i).low x = (Z.contextAction.composition r).relabeling.forgetClass
      x :=
  Relabeling.mapClass_forget ..

private lemma moduleLeg_mapClass (x : BundledHom (Z.eastRestriction r i j).sourceCategory) :
    mapClass (Z.eastRestriction r i j).low x =
      (Z.contextAction.leftAction r j).relabeling.forgetClass x :=
  Relabeling.mapClass_forget ..

def moduleRealization :
    ModuleRealization (onPullback r Y) i j (Z.contextAction.leftAction r j) i where
  lowArityAction := Z.lowArityAction r
  endMap := (Z.endRestriction r i).low
  east := (Z.eastRestriction r i j).low
  unit := Z.realizesNullary r (Z.endRestriction r i) _ _ rfl
  compose := Z.realizesBinary r (Z.endRestriction r i) (Z.endRestriction r i) (Z.endRestriction r i) _ _ (by
    intro x y
    erw [actionLeg_mapClass, actionLeg_mapClass, actionLeg_mapClass]
    exact (Z.contextAction.composition r).low_compose x y)
  actLeft := Z.realizesBinary r (Z.endRestriction r i) (Z.eastRestriction r i j) (Z.eastRestriction r i j) _ _ (by
    intro x y
    erw [moduleLeg_mapClass, actionLeg_mapClass, moduleLeg_mapClass]
    exact (Z.contextAction.leftAction r j).low_actLeft x y)

lemma fullyFaithfulLegs : (Z.moduleRealization r i j).FullyFaithfulLegs :=
  ⟨(Z.contextAction.composition r).relabeling.fullyFaithful.comp (Z.fullyFaithful _),
    (Z.contextAction.leftAction r j).relabeling.fullyFaithful.comp (Z.fullyFaithful _)⟩

lemma surjective : (Z.moduleRealization r i j).Surjective :=
  ⟨(Z.all _).comp (Z.contextAction.composition r).relabeling.onto,
    (Z.all _).comp (Z.contextAction.leftAction r j).relabeling.onto⟩

end LiftedAction

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]
variable {p : d.Slot → C} {q : d.Slot → D}
variable {X : SplitDiagram (TermContext C) DG.DGCat} {Y : SplitDiagram (TermContext D) DG.DGCat}
variable (Z : LiftedAction X) (V : LiftedAction Y)

def crossing (r : SubstitutionMap p) (s : SubstitutionMap q) (i : d.Node) (j : d.East)
    (k : onPullback r X ⟶ onPullback s Y)
    (ha : FullyFaithful (k.app (atom (arrow i i)).ctx))
    (he : FullyFaithful (k.app (atom (SplitSeam.Slot.east j i)).ctx))
    (firm : Coherent (onPullback s Y)) :
    ModuleComparison (Z.contextAction.leftAction r j) (V.contextAction.leftAction s j) i i :=
  CommonRefinement.moduleComparison (l := (Z.moduleRealization r i j).post k)
    (r := V.moduleRealization s i j)
    ⟨firm, (Z.moduleRealization r i j).fullyFaithfulLegs_post k (Z.fullyFaithfulLegs ..) ha he,
        V.fullyFaithfulLegs .., V.surjective ..⟩

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

noncomputable section

open DG _root_.CategoryTheory LowArityAction

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]

/-- `FullyFaithful` at all cuts. -/
def PreservesCuts (Y : SplitDiagram (TermContext D) DG.DGCat) : Prop :=
  ∀ {a b c : TermContext D} {l : a ⟶ b} {r : a ⟶ c} (w : Cuts l r),
    FullyFaithful (Y.split w)

lemma PreservesCuts.coherent {p : C → D} {Y : SplitDiagram (TermContext D) DG.DGCat}
    (h : OperadicCorrespondence.PreservesCuts Y) (r : SubstitutionMap p) :
    Coherent (onPullback r Y) :=
  fun a b => h (r.preservesSlots.toPreservesCuts.cuts (Contexts.cuts a b))

section change

variable {A : Type*} [SubstitutionSystem A]
variable {p : A → C} {q : C → D} (r : SubstitutionMap p) (s : SubstitutionMap q)

private lemma pull_eq {F G : TermContext A ⥤ TermContext D} (e : F = G)
    (f : DG.PreservesCuts F) (g : DG.PreservesCuts G) (Y : SplitDiagram (TermContext D) DG.DGCat) :
    f.pullObj Y = g.pullObj Y := by
  subst e
  rfl

lemma onPullback_follow (Y : SplitDiagram (TermContext D) DG.DGCat) :
    onPullback r (onPullback s Y) = onPullback (r.follow s) Y :=
  pull_eq (r.follow_functor s).symm (r.preservesSlots.toPreservesCuts.comp
      s.preservesSlots.toPreservesCuts)
    (r.follow s).preservesSlots.toPreservesCuts Y

variable {X : SplitDiagram (TermContext C) DG.DGCat} {Y : SplitDiagram (TermContext D) DG.DGCat}

def continuePullback (k : X ⟶ onPullback s Y) :
    onPullback r X ⟶ onPullback (r.follow s) Y :=
  (r.preservesSlots.toPreservesCuts.pull DG.DGCat).map k ≫ eqToHom (onPullback_follow r s Y)

private lemma app_eq {M N : SplitDiagram (TermContext A) DG.DGCat} (e : M = N) (x : TermContext A) :
    (eqToHom e).app x = eqToHom (congrArg (fun Q => Q.obj x) e) := by
  subst e
  rfl

lemma continue_atom (k : X ⟶ onPullback s Y) (a : A) :
    (continuePullback r s k).app (atom a).ctx = k.app (atom (p a)).ctx := by
  change k.app (atom (p a)).ctx ≫ (eqToHom (onPullback_follow r s Y)).app (atom a).ctx = _
  rw [app_eq]
  exact Category.comp_id _

end change

variable {d : SplitSeam.{0}}

namespace LiftedAction
variable {p : d.Slot → C} {X : SplitDiagram (TermContext C) DG.DGCat}
variable (Z : LiftedAction X) (r : SubstitutionMap p)

abbrev homMap (i i' : d.Node) :
    ((Z.contextAction.composition r).hom i i').dgCategory ⟶ X.obj (atom (p (.arrow i i'))).ctx :=
  (Z.contextAction.composition r).relabeling.forget ≫ Z.inc _

abbrev eastMark (i : d.Node) (j : d.East) :
    ((Z.contextAction.leftAction r j).module i).dgCategory ⟶ X.obj (atom (p (.east j i))).ctx :=
  (Z.contextAction.leftAction r j).relabeling.forget ≫ Z.inc _

end LiftedAction

variable {p : d.Slot → C} {q : C → D}
variable {X : SplitDiagram (TermContext C) DG.DGCat} {Y : SplitDiagram (TermContext D) DG.DGCat}
variable (Z : LiftedAction X) (V : LiftedAction Y) (r : SubstitutionMap p) (s : SubstitutionMap q)
variable (i : d.Node) (j : d.East)
variable (k : X ⟶ onPullback s Y)
  (ha : FullyFaithful (k.app (atom (p (.arrow i i))).ctx))
  (he : FullyFaithful (k.app (atom (p (.east j i))).ctx))
  (broad : OperadicCorrespondence.PreservesCuts Y)

include ha he broad in
def compareModules :
    ModuleComparison (Z.contextAction.leftAction r j) (V.contextAction.leftAction (r.follow s) j) i
      i :=
  crossing Z V r (r.follow s) i j (continuePullback r s k)
    (by erw [continue_atom]; exact ha)
    (by erw [continue_atom]; exact he)
    (broad.coherent _)

lemma compareModules_left :
    (compareModules Z V r s i j k ha he broad).A.l =
      Z.homMap r i i ≫ k.app (atom (p (.arrow i i))).ctx :=
  ((Z.moduleRealization r i j).actionLeg_post (continuePullback r s k)).trans
    (congrArg (fun h => Z.homMap r i i ≫ h) (continue_atom r s k (.arrow i i)))

lemma compareModules_right :
    (compareModules Z V r s i j k ha he broad).A.r =
      V.homMap (r.follow s) i i := rfl

lemma compareModules_east_l :
    (compareModules Z V r s i j k ha he broad).E.l =
      Z.eastMark r i j ≫ k.app (atom (p (.east j i))).ctx :=
  ((Z.moduleRealization r i j).moduleLeg_post (continuePullback r s k)).trans
    (congrArg (fun h => Z.eastMark r i j ≫ h) (continue_atom r s k (.east j i)))

lemma compareModules_east_r :
    (compareModules Z V r s i j k ha he broad).E.r =
      V.eastMark (r.follow s) i j := rfl

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence
