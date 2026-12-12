import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Contexts
import OAI.CategoryTheory.BigradedDG.OperadicCorrespondence.Relabeling
import OAI.CategoryTheory.DG.SplitSeam

/-!
The unary, nullary and binary operations determine the action on contexts and its composition laws.
-/

namespace OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory
open DG

variable {C : Type*} [SubstitutionSystem C]
open Morita.BundledCategory

structure ContextAction (C : Type*) [SubstitutionSystem C] where
  categories : Contexts C → Morita.BundledCategory
  unitObj : categories Contexts.nil
  action {x y : Contexts C} : (x.env ⟶ y.env) → categories x ⥤ₕ categories y
  pair {x y : Contexts C} : Binary (categories x) (categories y) (categories (x++y))
  id {x : Contexts C} (l : BundledHom (categories x)) : (action (𝟙 x.env)).mapBundledHom l = l
  comp {x y z : Contexts C} (f : x.env ⟶ y.env) (g : y.env ⟶ z.env) (l : BundledHom (categories x)) :
    (action (f ≫ g)).mapBundledHom l = (action g).mapBundledHom ((action f).mapBundledHom l)

  assoc {x y z} (l : BundledHom (categories x)) (m : BundledHom (categories y)) (n : BundledHom (categories z)) :
    pair.mapBundledHom (pair.mapBundledHom l m) n = pair.mapBundledHom l (pair.mapBundledHom m n)
  left {x} (l : BundledHom (categories x)) : pair.mapBundledHom (.id unitObj) l = l
  right {x} (l : BundledHom (categories x)) : pair.mapBundledHom l (.id unitObj) = l
  natural {x y x' y' : Contexts C} {f : x.env ⟶ x'.env} {g : y.env ⟶ y'.env}
      {h : (x++y).env ⟶ (x'++y').env} (z : Contexts.TensorSquare f g h)
      (l : BundledHom (categories x)) (m : BundledHom (categories y)) :
    (action h).mapBundledHom (pair.mapBundledHom l m) = pair.mapBundledHom ((action f).mapBundledHom l) ((action g).mapBundledHom m)

namespace ContextAction
variable (S : ContextAction C) {x y z x' y' z' : Contexts C}

abbrev L (x : Contexts C) := BundledHom (S.categories x)

def act (f : x.env ⟶ y.env) : S.L x → S.L y := (S.action f).mapBundledHom

def tensorObj : S.L x → S.L y → S.L (x++y) := S.pair.mapBundledHom

def root : S.L Contexts.nil := BundledHom.id S.unitObj

def null (p : Contexts.nil.env ⟶ x.env) : S.categories x := (S.action p).obj S.unitObj

def two (f : (x++y).env ⟶ z.env) : Binary (S.categories x) (S.categories y) (S.categories z) :=
  S.pair.thenOp (S.action f)

theorem step (f : x.env ⟶ y.env) (g : y.env ⟶ z.env) (l : S.L x) :
    S.act g (S.act f l) = S.act (f ≫ g) l := (S.comp ..).symm

theorem unzip {f : x.env ⟶ x'.env} {g : y.env ⟶ y'.env}
    {h : (x++y).env ⟶ (x'++y').env} (z : Contexts.TensorSquare f g h)
    (l : S.L x) (m : S.L y) :
    S.act h (S.tensorObj l m) = S.tensorObj (S.act f l) (S.act g m) :=
  S.natural z l m

theorem id_null (p : Contexts.nil.env ⟶ x.env) :
    BundledHom.id (S.null p) = S.act p S.root := (QuasiFunctor.mapBundledHom_id ..).symm

theorem two_over (p : (x++y).env ⟶ z.env) (l : S.L x) (m : S.L y) :
    (S.two p).mapBundledHom l m = S.act p (S.tensorObj l m) := Binary.thenOp_mapBundledHom ..

theorem tensorObj_assoc (l : S.L x) (m : S.L y) (n : S.L z) :
    S.tensorObj (S.tensorObj l m) n = S.tensorObj l (S.tensorObj m n) := S.assoc ..

theorem root_law (t : Contexts.nil.env ⟶ x.env) (p : (x++y).env ⟶ y.env)
    (a : (Contexts.nil++y).env ⟶ (x++y).env) (zip : Contexts.TensorSquare t (𝟙 _) a)
    (e : a ≫ p = 𝟙 _) (l : S.L y) :
    (S.two p).mapBundledHom (.id (S.null t)) l = l := by
  have u := S.unzip zip S.root l
  have i : S.act (𝟙 _) l = l := S.id l
  rw [i] at u
  rw [two_over, id_null, ← u, step, e]
  exact (S.id _).trans (S.left _)

theorem law_root (t : Contexts.nil.env ⟶ y.env) (p : (x++y).env ⟶ x.env)
    (a : (x++Contexts.nil).env ⟶ (x++y).env) (zip : Contexts.TensorSquare (𝟙 _) t a)
    (e : a ≫ p = 𝟙 _) (l : S.L x) :
    (S.two p).mapBundledHom l (.id (S.null t)) = l := by
  have u := S.unzip zip l S.root
  have i : S.act (𝟙 _) l = l := S.id l
  rw [i] at u
  rw [two_over, id_null, ← u, step, e]
  exact (S.id _).trans (S.right _)

theorem triple
    (p : (x++y).env ⟶ x'.env) (q : (y++z).env ⟶ z'.env)
    (r : (x'++z).env ⟶ y'.env) (s : (x++z').env ⟶ y'.env)
    (a : (x++y++z).env ⟶ (x'++z).env)
    (b : (x++(y++z)).env ⟶ (x++z').env)
    (za : Contexts.TensorSquare p (𝟙 _) a) (zb : Contexts.TensorSquare (𝟙 _) q b)
    (e : a ≫ r = b ≫ s)
    (l : S.L x) (m : S.L y) (n : S.L z) :
    (S.two r).mapBundledHom ((S.two p).mapBundledHom l m) n =
      (S.two s).mapBundledHom l ((S.two q).mapBundledHom m n) := by
  have i : S.act (𝟙 _) l = l := S.id l
  have j : S.act (𝟙 _) n = n := S.id n
  have u := S.unzip za (S.tensorObj l m) n
  have v := S.unzip zb l (S.tensorObj m n)
  rw [j] at u
  rw [i] at v
  rw [two_over, two_over, two_over, two_over, ← u, ← v, step, step, e, tensorObj_assoc]

end ContextAction

end

end OAI.CategoryTheory.BigradedDG.OperadicCorrespondence

namespace OAI.CategoryTheory

noncomputable section

open DG _root_.CategoryTheory BigradedDG.Morita.BundledCategory

variable {C D : Type*} [SubstitutionSystem C] [SubstitutionSystem D]
variable {p : C → D} (r : SubstitutionMap p)

namespace DG.SubstitutionMap
open BigradedDG.OperadicCorrespondence SubstitutionSystem

variable {x y z : TermContext C}

private lemma comp_select
    (i : y.Pos → x.Pos) (hi : Function.Injective i)
    (ci : ∀ a, x.color (i a) = y.color a)
    (j : z.Pos → y.Pos) (hj : Function.Injective j)
    (cj : ∀ a, y.color (j a) = z.color a) :
    x.select y i hi ci ≫ y.select z j hj cj =
      x.select z (i ∘ j) (hi.comp hj) (fun a => (ci _).trans (cj a)) := by
  apply TermContext.hom_ext; intro k
  apply eq_of_heq
  exact (Contexts.comp_select_term ..).trans ((Contexts.select_term ..).trans
    (Contexts.select_term (i := i ∘ j) k (hi.comp hj) (fun a => (ci _).trans (cj a))).symm)

private lemma imageVar (k : x.Pos) (c) (e : x.color k = c) :
    r.term (x.asVar k c e) = (x.post p).asVar k (p c) (congrArg p e) := by
  subst c
  exact r.variable_eq x k

/-- Normalized `SubstitutionMap` takes select to select, using the same positions. -/
lemma toSelect (x y : TermContext C) (i : y.Pos → x.Pos) (hi : Function.Injective i)
    (ci : ∀ a, x.color (i a) = y.color a) :
    r.functor.map (x.select y i hi ci) =
      (r.functor.obj x).select (r.functor.obj y) i hi (fun a =>
        ((x.post p).normalize_color _).trans <|
          (congrArg p (ci a)).trans ((y.post p).normalize_color _).symm) := by
  have e : r.raw.map (x.select y i hi ci) =
      (x.post p).select (y.post p) i hi (fun a => congrArg p (ci a)) :=
    TermContext.hom_ext fun _ => r.imageVar ..
  change (x.post p).fromNormalized ≫ r.raw.map _ ≫ (y.post p).toNormalized = _
  rw [e]
  unfold TermContext.fromNormalized TermContext.toNormalized
  erw [comp_select, comp_select]
  rfl

/-- Envelope functor of a rename. -/
abbrev activeFunctor : ActiveCat (TermContext C) ⥤ ActiveCat (TermContext D) :=
  r.preservesSlots.toPreservesCuts.activeCat

end DG.SubstitutionMap

namespace BigradedDG.OperadicCorrespondence.ContextAction

variable (S : ContextAction D) {a b c : C}

/-- Nullary operation along a rename. -/
def nullaryAlong (f : Contexts.nil.env ⟶ (atom a).env) : S.categories (atom (p a)) :=
  S.null (r.activeFunctor.map f)

def binaryAlong (f : (atom a ++ atom b).env ⟶ (atom c).env) :
    Binary (S.categories (atom (p a))) (S.categories (atom (p b))) (S.categories (atom (p c))) :=
  S.two (r.activeFunctor.map f)

lemma zero_two
    (t : Contexts.nil.env ⟶ (atom a).env)
    (f : (atom a ++ atom b).env ⟶ (atom b).env)
    (w : (Contexts.nil ++ atom b).env ⟶ (atom a ++ atom b).env)
    (z : Contexts.TensorSquare t (𝟙 _) w) (e : w ≫ f = 𝟙 _)
    (l : S.L (atom (p b))) :
    (S.binaryAlong r f).mapBundledHom (.id (S.nullaryAlong r t)) l = l := by
  refine S.root_law (x := atom (p a)) (y := atom (p b)) (r.activeFunctor.map t)
    (r.activeFunctor.map f)
    (r.activeFunctor.map w) ?_ ?_ l
  · constructor
    · have h := congrArg r.functor.map z.l
      unfold Contexts.fst at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect] at h
      exact h
    · have h := congrArg r.functor.map z.r
      unfold Contexts.snd at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect,
        ActiveCat.underlying_id, r.functor.map_id] at h
      exact h
  · exact (r.activeFunctor.map_comp _ _).symm.trans
      ((congrArg r.activeFunctor.map e).trans (r.activeFunctor.map_id _))

lemma two_zero
    (t : Contexts.nil.env ⟶ (atom b).env)
    (f : (atom a ++ atom b).env ⟶ (atom a).env)
    (w : (atom a ++ Contexts.nil).env ⟶ (atom a ++ atom b).env)
    (z : Contexts.TensorSquare (𝟙 _) t w) (e : w ≫ f = 𝟙 _)
    (l : S.L (atom (p a))) :
    (S.binaryAlong r f).mapBundledHom l (.id (S.nullaryAlong r t)) = l := by
  refine S.law_root (x := atom (p a)) (y := atom (p b)) (r.activeFunctor.map t)
    (r.activeFunctor.map f)
    (r.activeFunctor.map w) ?_ ?_ l
  · constructor
    · have h := congrArg r.functor.map z.l
      unfold Contexts.fst at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect,
        ActiveCat.underlying_id, r.functor.map_id] at h
      exact h
    · have h := congrArg r.functor.map z.r
      unfold Contexts.snd at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect] at h
      exact h
  · exact (r.activeFunctor.map_comp _ _).symm.trans
      ((congrArg r.activeFunctor.map e).trans (r.activeFunctor.map_id _))

lemma tripleR {d e k : C}
    (f : (atom a ++ atom b).env ⟶ (atom d).env)
    (g : (atom b ++ atom c).env ⟶ (atom e).env)
    (h : (atom d ++ atom c).env ⟶ (atom k).env)
    (i : (atom a ++ atom e).env ⟶ (atom k).env)
    (u : (atom a ++ atom b ++ atom c).env ⟶ (atom d ++ atom c).env)
    (v : (atom a ++ (atom b ++ atom c)).env ⟶ (atom a ++ atom e).env)
    (zu : Contexts.TensorSquare f (𝟙 _) u) (zv : Contexts.TensorSquare (𝟙 _) g v)
    (eq : u ≫ h = v ≫ i)
    (l : S.L (atom (p a))) (m : S.L (atom (p b))) (n : S.L (atom (p c))) :
    (S.binaryAlong r h).mapBundledHom ((S.binaryAlong r f).mapBundledHom l m) n =
      (S.binaryAlong r i).mapBundledHom l ((S.binaryAlong r g).mapBundledHom m n) := by
  refine S.triple (x := atom (p a)) (y := atom (p b)) (z := atom (p c))
    (x' := atom (p d)) (z' := atom (p e)) (y' := atom (p k))
    (r.activeFunctor.map f) (r.activeFunctor.map g) (r.activeFunctor.map h) (r.activeFunctor.map i)
    (r.activeFunctor.map u) (r.activeFunctor.map v) ?_ ?_ ?_ l m n
  · constructor
    · have h := congrArg r.functor.map zu.l
      unfold Contexts.fst at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect] at h
      exact h
    · have h := congrArg r.functor.map zu.r
      unfold Contexts.snd at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect,
        ActiveCat.underlying_id, r.functor.map_id] at h
      exact h
  · constructor
    · have h := congrArg r.functor.map zv.l
      unfold Contexts.fst at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect,
        ActiveCat.underlying_id, r.functor.map_id] at h
      exact h
    · have h := congrArg r.functor.map zv.r
      unfold Contexts.snd at h
      rw [Functor.map_comp, Functor.map_comp, r.toSelect, r.toSelect] at h
      exact h
  · exact (r.activeFunctor.map_comp u h).symm.trans
      ((congrArg r.activeFunctor.map eq).trans (r.activeFunctor.map_comp v i))

end BigradedDG.OperadicCorrespondence.ContextAction

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory

noncomputable section

open DG BigradedDG.OperadicCorrespondence _root_.CategoryTheory BigradedDG.Morita.BundledCategory
  DG.SplitSeam.Slot

namespace DG.SplitSeam

def enterWest {d : SplitSeam} (i : d.West) (p q : d.Node) :
    ActiveCat.mk ctx⟦west i p, arrow p q⟧ ⟶ ActiveCat.mk ctx⟦west i q⟧ :=
  contextHom⟦_,_ | .actWest (.var _ 0) (.var _ 1)⟧

end DG.SplitSeam

namespace BigradedDG.OperadicCorrespondence

variable {d : SplitSeam.{0}}

namespace Operations

structure ValidComposite (a b c : d.Slot) : Prop where
  touch : a.endpoints.dst = b.endpoints.src
  ends : c.endpoints = ⟨a.endpoints.src, b.endpoints.dst⟩

namespace ValidComposite

variable {a b c e f g : d.Slot}

abbrev composeOp (h : ValidComposite a b c) :
    (atom a ++ atom b).env ⟶ (atom c).env :=
  contextHom⟦ctx⟦a,b⟧,_ | .concat (.var _ 0) (.var _ 1) c h.touch h.ends⟧

def head (h : ValidComposite a b e) (c : d.Slot) :
    (atom a ++ atom b ++ atom c).env ⟶ (atom e ++ atom c).env :=
  contextHom⟦ctx⟦a,b,c⟧,_ | .concat (.var _ 0) (.var _ 1) e h.touch h.ends, .var _ 2⟧

def tail (h : ValidComposite b c f) (a : d.Slot) :
    (atom a ++ (atom b ++ atom c)).env ⟶ (atom a ++ atom f).env :=
  contextHom⟦ctx⟦a,b,c⟧,_ | .var _ 0, .concat (.var _ 1) (.var _ 2) f h.touch h.ends⟧

lemma tensorMap_head (h : ValidComposite a b e) (c : d.Slot) :
    Contexts.TensorSquare h.composeOp (𝟙 _) (h.head c) := by
  constructor <;> apply SplitSeam.ext_arrow <;> intro i <;>
    obtain rfl : i = 0 := Fin.eq_zero i <;> rfl

lemma tensorMap_tail (h : ValidComposite b c f) (a : d.Slot) :
    Contexts.TensorSquare (𝟙 _) h.composeOp (h.tail a) := by
  constructor <;> apply SplitSeam.ext_arrow <;> intro i <;>
    obtain rfl : i = 0 := Fin.eq_zero i <;> rfl

lemma agree (h : ValidComposite a b e) (j : ValidComposite b c f)
    (k : ValidComposite e c g) (l : ValidComposite a f g) :
    h.head c ≫ k.composeOp = j.tail a ≫ l.composeOp := by
  apply ActiveCat.Hom.ext
  apply SplitSeam.ext_arrow; intro i
  obtain rfl : i = 0 := Fin.eq_zero i
  rfl

abbrev partialLift (p : d.Node) : Contexts.nil.env ⟶ (atom (arrow p p)).env := SplitSeam.entry p

def partialLiftL (p : d.Node) (a : d.Slot) :
    (Contexts.nil ++ atom a).env ⟶ (atom (arrow p p) ++ atom a).env :=
  contextHom⟦ctx⟦a⟧,_ | .identityEdge _ p, .var _ 0⟧

def partialLiftR (a : d.Slot) (p : d.Node) :
    (atom a ++ Contexts.nil).env ⟶ (atom a ++ atom (arrow p p)).env :=
  contextHom⟦ctx⟦a⟧,_ | .var _ 0, .identityEdge _ p⟧

lemma tensorMap_partialLiftL (p : d.Node) (a : d.Slot) :
    Contexts.TensorSquare (partialLift p) (𝟙 _) (partialLiftL p a) := by
  constructor <;> apply SplitSeam.ext_arrow <;> intro i <;>
    obtain rfl : i = 0 := Fin.eq_zero i <;> rfl

lemma tensorMap_partialLiftR (a : d.Slot) (p : d.Node) :
    Contexts.TensorSquare (𝟙 _) (partialLift p) (partialLiftR a p) := by
  constructor <;> apply SplitSeam.ext_arrow <;> intro i <;>
    obtain rfl : i = 0 := Fin.eq_zero i <;> rfl

lemma unitL {p : d.Node} (h : ValidComposite (arrow p p) a a) :
    partialLiftL p a ≫ h.composeOp = 𝟙 _ := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro i
  obtain rfl : i = 0 := Fin.eq_zero i; rfl

lemma unitR {p : d.Node} (h : ValidComposite a (arrow p p) a) :
    partialLiftR a p ≫ h.composeOp = 𝟙 _ := by
  apply ActiveCat.Hom.ext; apply SplitSeam.ext_arrow; intro i
  obtain rfl : i = 0 := Fin.eq_zero i; rfl

variable {C : Type*} [SubstitutionSystem C] (S : ContextAction C)
  {s : d.Slot → C} (R : SubstitutionMap s)

abbrev two (h : ValidComposite a b c) :=
  S.binaryAlong R h.composeOp

lemma assoc (h : ValidComposite a b e) (j : ValidComposite b c f)
    (k : ValidComposite e c g) (l : ValidComposite a f g)
    (x : S.L (atom (s a))) (y : S.L (atom (s b))) (z : S.L (atom (s c))) :
    (two S R k).mapBundledHom ((two S R h).mapBundledHom x y) z =
      (two S R l).mapBundledHom x ((two S R j).mapBundledHom y z) :=
  S.tripleR R h.composeOp j.composeOp k.composeOp l.composeOp
    (h.head c) (j.tail a) (h.tensorMap_head _) (j.tensorMap_tail _) (h.agree j k l) x y z

lemma left {p : d.Node} (h : ValidComposite (arrow p p) a a) (x : S.L (atom (s a))) :
    (two S R h).mapBundledHom (.id (S.nullaryAlong R (partialLift p))) x = x :=
  S.zero_two R (partialLift p) h.composeOp (partialLiftL p a) (tensorMap_partialLiftL p a) h.unitL x

lemma right {p : d.Node} (h : ValidComposite a (arrow p p) a) (x : S.L (atom (s a))) :
    (two S R h).mapBundledHom x (.id (S.nullaryAlong R (partialLift p))) = x :=
  S.two_zero R (partialLift p) h.composeOp (partialLiftR a p) (tensorMap_partialLiftR a p) h.unitR x

end ValidComposite

lemma compose (p q r : d.Node) : ValidComposite (arrow p q) (arrow q r) (arrow p r) := ⟨rfl, rfl⟩

lemma actRight (i : d.West) (p q : d.Node) :
    ValidComposite (west i p) (arrow p q) (west i q) := ⟨rfl, rfl⟩

lemma actLeft (j : d.East) (p q : d.Node) :
    ValidComposite (arrow p q) (east j q) (east j p) := ⟨rfl, rfl⟩

lemma pairModules {i : d.West} {j : d.East} (p : d.Node) (h : d.canJoin i j) :
    ValidComposite (west i p) (east j p) (join i j h) := ⟨rfl, rfl⟩

end Operations

namespace ContextAction

open Operations

variable {C : Type*} [SubstitutionSystem C] (S : ContextAction C) {s : d.Slot → C}
  (R : SubstitutionMap s)

def composition : Composition d.Node where
  rawHom p q := S.categories (atom (s (arrow p q)))
  rawUnit p := S.nullaryAlong R (SplitSeam.entry p)
  rawComp {p q r} := S.binaryAlong R (SplitSeam.composeArrows p q r)
  rawAssoc {p q r u} :=
    ValidComposite.assoc S R (compose p q r) (compose q r u) (compose p r u) (compose p q u)
  rawLeftUnit {p q} := ValidComposite.left S R (compose p p q)
  rawRightUnit {p q} := ValidComposite.right S R (compose p q q)

def leftAction (j : d.East) : LeftAction (S.composition R) where
  rawModule p := S.categories (atom (s (east j p)))
  rawLeftAction {p q} := S.binaryAlong R (SplitSeam.actEast j p q)
  rawAssoc {p q r} :=
    ValidComposite.assoc S R (compose p q r) (actLeft j q r) (actLeft j p r) (actLeft j p q)
  rawLeftUnit {p} := ValidComposite.left S R (actLeft j p p)

def rightActionOn (i : d.West) {J : Type} (e : J → d.East)
    (h : ∀ j, d.canJoin i (e j)) :
    RightAction (S.composition R) where
  J := J
  leftAction j := S.leftAction R (e j)
  rawModule p := S.categories (atom (s (west i p)))
  target j := S.categories (atom (s (join i (e j) (h j))))
  rawRightAction {p q} := S.binaryAlong R (SplitSeam.enterWest i p q)
  rawPairing j {p} := S.binaryAlong R (SplitSeam.join p (h j))
  rawAssoc {p q r} :=
    ValidComposite.assoc S R (actRight i p q) (compose p q r) (actRight i q r) (actRight i p r)
  rawRightUnit {p} := ValidComposite.right S R (actRight i p p)
  rawMixedAssoc j {p q} :=
    ValidComposite.assoc S R (actRight i p q) (actLeft (e j) p q)
      (pairModules q (h j)) (pairModules p (h j))

def rightAction (i : d.West) : RightAction (S.composition R) :=
  S.rightActionOn R i (fun j : {j // d.canJoin i j} => j.val) (fun j => j.2)

end ContextAction
end BigradedDG.OperadicCorrespondence

end

end OAI.CategoryTheory
