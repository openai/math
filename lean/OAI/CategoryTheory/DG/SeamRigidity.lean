import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.DGModule.Restriction
import OAI.CategoryTheory.DG.SlotBundles

/-!
Marked generators with adjoints define rigidity for seam diagrams. The condition on joined cones is
invariant under Morita equivalence.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

open Seam.Color

namespace Seam

inductive NullaryArrow {s : Seam.{u}} : s.Node → s.Node → Type u
  | unit (p : s.Node) : NullaryArrow p p
  | mark {p q : s.Node} (a : s.Mark p q) : NullaryArrow p q

namespace NullaryArrow

variable {s : Seam.{u}} {p q r : s.Node}

def toMap (a : NullaryArrow p q) : ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦arrow p q⟧ :=
  match a with
  | .unit _ => Seam.unit _
  | .mark k => Seam.mark k

private def raw (a : NullaryArrow p q) (x : TermContext s.Color) : WordTerm x (arrow p q) :=
  match a with
  | .unit _ => .unit _ _
  | .mark k => .mark _ k

def toTerm (a : NullaryArrow p q) (x : TermContext s.Color) : WordTerm x (arrow p q) where
  vars := 0
  word := (a.raw x).word
  spans := (a.raw x).spans
  linear w hw := by
    rw [(a.raw x).linear w hw]
    cases a <;> rfl

def compose (a : NullaryArrow p q) (b : NullaryArrow q r) :
    ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk ctx⟦arrow p r⟧ :=
  contextHom⟦_, _ | .stack (a.toTerm _) (b.toTerm _)⟧

def left (a : NullaryArrow p q) (r : s.Node) :
    ActiveCat.mk ctx⟦arrow q r⟧ ⟶ ActiveCat.mk ctx⟦arrow p r⟧ :=
  contextHom⟦_, _ | .stack (a.toTerm _) (.var _ 0)⟧

def right (a : NullaryArrow p q) (r : s.Node) :
    ActiveCat.mk ctx⟦arrow r p⟧ ⟶ ActiveCat.mk ctx⟦arrow r q⟧ :=
  contextHom⟦_, _ | .stack (.var _ 0) (a.toTerm _)⟧

end NullaryArrow
end Seam

namespace BarGluing

open Seam

abbrev DGHom (X : DG.DGCat) (x y : X.Obj) : Type :=
  (Morita.IndexedCategory.ofCategory X).cohomHom x y

section

/-- Applying a strict functor to a class, at chosen target names. -/
def mapAt {X Y : DG.DGCat} (f : X ⟶ Y) {x y : X.Obj} {u v : Y.Obj}
    (e : f.obj x = u) (e' : f.obj y = v) (a : DGHom X x y) :
    DGHom Y u v :=
  Morita.CohomologyMap.ofMap (DGCat.on f e e') a

/-- f(a) then g(b) compose to identity of m, strictly named endpoints. -/
def CompMapsToId {X Y Z : DG.DGCat} {x x' : X.Obj} {y y' : Y.Obj}
    (f : X ⟶ Z) (a : DGHom X x x')
    (g : Y ⟶ Z) (b : DGHom Y y y')
    (m : Z.Obj) : Prop :=
  ∃ (k : Z.Obj)
    (e : f.obj x = m) (e' : f.obj x' = k)
    (d : g.obj y = k) (d' : g.obj y' = m),
    mapAt g d d' b ⋄ mapAt f e e' a = (Morita.IndexedCategory.ofCategory Z).one m

end

structure MarkedComposition (s : Seam.{u}) where
  arrowCat (p q : s.Node) : DG.DGCat
  generator {p q} (a : NullaryArrow p q) : (arrowCat p q).Obj
  composite {p q r} (a : NullaryArrow p q) (b : NullaryArrow q r) : (arrowCat p r).Obj
  left {p q} (a : NullaryArrow p q) (r : s.Node) : arrowCat q r ⟶ arrowCat p r
  right {p q} (a : NullaryArrow p q) (r : s.Node) : arrowCat r p ⟶ arrowCat r q

namespace MarkedComposition

variable {s : Seam.{u}} (L : MarkedComposition s)

structure Adj {p q : s.Node} (a : NullaryArrow p q) (b : NullaryArrow q p) where
  η : DGHom (L.arrowCat p p) (L.generator (.unit p)) (L.composite a b)
  ε : DGHom (L.arrowCat q q) (L.composite b a) (L.generator (.unit q))
  degree : ℤ
  grη : Morita.Homogeneous (0, degree) η
  grε : Morita.Homogeneous (0, -degree) ε
  leftTriangle : CompMapsToId (L.right a p) η (L.left a q) ε (L.generator a)
  rightTriangle : CompMapsToId (L.left b p) η (L.right b q) ε (L.generator b)

def HasRight {p q : s.Node} (a : NullaryArrow p q) : Prop :=
  ∃ b, Nonempty (L.Adj a b)

def HasLeft {p q : s.Node} (a : NullaryArrow p q) : Prop :=
  ∃ b, Nonempty (L.Adj b a)

structure Rigid : Prop where
  right (p q : s.Node) : (L.arrowCat p q).bundled.Generates
    (fun a : {a : NullaryArrow p q // L.HasRight a} => L.generator a.1)
  left (p q : s.Node) : (L.arrowCat p q).bundled.Generates
    (fun a : {a : NullaryArrow p q // L.HasLeft a} => L.generator a.1)

end MarkedComposition

end BarGluing

namespace SplitDiagram

section

variable {C : Type u} [SubstitutionSystem.{v} C] (F : SplitDiagram (TermContext C) DG.DGCat)

/-- Name of a nullary operation. -/
def nullaryValue {x : TermContext C} (a : ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk x) : (F.obj x).Obj :=
  (F.act a).obj ((F.unit ⟨fun i => Fin.elim0 i⟩).inv.obj ())

theorem nullaryValue_comp {x y : TermContext C} (a : ActiveCat.mk ctx⟦⟧ ⟶ ActiveCat.mk x)
    (f : ActiveCat.mk x ⟶ ActiveCat.mk y) :
    F.nullaryValue (a ≫ f) = (F.act f).obj (F.nullaryValue a) :=
  DGCat.obj_congr (F.act_comp a f) _

end

open Seam

variable {s : Seam.{u}} (F : SplitDiagram (TermContext s.Color) DG.DGCat)

/-- `NullaryArrow` data of a seam `SplitDiagram`. -/
def seamAction : BarGluing.MarkedComposition s where
  arrowCat p q := F.obj ctx⟦arrow p q⟧
  generator a := F.nullaryValue a.toMap
  composite a b := F.nullaryValue (a.compose b)
  left a r := F.act (a.left r)
  right a r := F.act (a.right r)

abbrev Rigid : Prop := F.seamAction.Rigid

end SplitDiagram

end

end OAI.CategoryTheory.DG

/-! Ordinary cohomology arrows packaged with endpoints. -/

namespace OAI.CategoryTheory.DG.BarGluing

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

structure BundledDGHom (A : DG.DGCat) where
  src : A.Obj
  dst : A.Obj
  val : DGHom A src dst

namespace BundledDGHom

variable {A B C : DG.DGCat} {x y z : A.Obj} {a b c : BundledDGHom A}

def put (u : DGHom A x y) : BundledDGHom A := ⟨x, y, u⟩

theorem put_injective : Function.Injective (put (A := A) (x := x) (y := y)) := by
  intro _ _ h
  exact eq_of_heq (BundledDGHom.mk.inj h).2.2

def atEnds (a : BundledDGHom A) (l : a.src = x) (r : a.dst = y) : DGHom A x y :=
  l ▸ r ▸ a.val

theorem put_atEnds (a : BundledDGHom A) (l : a.src = x) (r : a.dst = y) :
    put (a.atEnds l r) = a := by cases l; cases r; rfl

def one (A : DG.DGCat) (x : A.Obj) : BundledDGHom A :=
  put ((Morita.IndexedCategory.ofCategory A).one x)

open Classical in
def compTotal (a b : BundledDGHom A) : BundledDGHom A :=
  put (if e : a.dst = b.src then b.val ⋄ a.atEnds rfl e else 0)

theorem put_compTotal (u : DGHom A x y) (v : DGHom A y z) :
    (put u).compTotal (put v) = put (v ⋄ u) := by
  rw [compTotal, dite_eq_left (show (put u).dst = (put v).src from rfl)]
  rfl

theorem one_compTotal (a : BundledDGHom A) :
    (one A a.src).compTotal a = a :=
  (put_compTotal _ a.val).trans (congrArg put (Morita.cohomComp_id a.val))

theorem compTotal_one (a : BundledDGHom A) :
    a.compTotal (one A a.dst) = a :=
  (put_compTotal a.val _).trans (congrArg put (Morita.id_cohomComp a.val))

/-- Push by a functor. -/
def map (a : BundledDGHom A) (f : A ⟶ B) : BundledDGHom B :=
  put (mapH (f.map a.src a.dst) a.val)

theorem put_mapAt (u : DGHom A x y) (f : A ⟶ B) {s t}
    (l : f.obj x = s) (r : f.obj y = t) :
    put (mapAt f l r u) = (put u).map f := by
  cases l; cases r; rfl

theorem map_id (a : BundledDGHom A) :
    a.map (𝟙 A) = a := by
  change put (mapH (Cochain.id _) a.val) = _
  rw [mapH_id]
  rfl

theorem map_comp (a : BundledDGHom A) (f : A ⟶ B) (g : B ⟶ C) :
    a.map (f ≫ g) = (a.map f).map g := by
  obtain ⟨x, y, v⟩ := a
  obtain ⟨_, _, rfl⟩ := (A.homComplex x y).surj v
  rfl

theorem map_arrow (a : BundledDGHom A) (f : A ⟶ B) :
    a.map f = put ((DGCat.quasiFunctor f).underlying.mapCohomology a.val) :=
  congrArg put (Morita.toQuasiFunctor_cohomology (A := Morita.IndexedCategory.ofCategory A)
      (B := Morita.IndexedCategory.ofCategory B) f _ _ a.val).symm

theorem map_one (f : A ⟶ B) (x : A.Obj) :
    (one A x).map f = one B (f.obj x) :=
  (map_arrow _ f).trans (congrArg put ((DGCat.quasiFunctor f).underlying.mapCohomology_one x))

theorem map_compTotal (m : a.dst = b.src) (f : A ⟶ B) :
    (a.compTotal b).map f = (a.map f).compTotal (b.map f) := by
  rw [← a.put_atEnds rfl m]
  exact show (compTotal _ (put b.val)).map f = _ from by
    rw [put_compTotal, map_arrow, map_arrow, map_arrow, put_compTotal]
    exact congrArg put ((DGCat.quasiFunctor f).underlying.mapCohomology_mul b.val _)

/-- The two aligned arrows compose to identity. -/
theorem compMapsToId_iff {s t : B.Obj} (u : DGHom A x y) (v : DGHom B s t)
    (f : A ⟶ C) (g : B ⟶ C) (z : C.Obj) :
    CompMapsToId f u g v z ↔ f.obj y = g.obj s ∧
      (((put u).map f).compTotal ((put v).map g)) = one C z := by
  constructor
  · rintro ⟨_, l, m, n, r, e⟩
    refine ⟨m.trans n.symm, ?_⟩
    rw [← put_mapAt u f l m, ← put_mapAt v g n r, put_compTotal, e]
    rfl
  · rintro ⟨m, e⟩
    have l : f.obj x = z := congrArg src e
    have r : g.obj t = z := congrArg dst e
    rw [← put_mapAt u f l m, ← put_mapAt v g rfl r, put_compTotal] at e
    exact ⟨_, l, m, rfl, r, put_injective e⟩

variable {d d' : Degree}

def Homogeneous (a : BundledDGHom A) (d : Degree) : Prop := Morita.Homogeneous d a.val

theorem Homogeneous.atEnds (h : a.Homogeneous d) (l : a.src = x) (r : a.dst = y) :
    Morita.Homogeneous d (a.atEnds l r) := by cases l; cases r; exact h

theorem Homogeneous.map (ha : a.Homogeneous d) (f : A ⟶ B) :
    (a.map f).Homogeneous d :=
  Morita.CohomologyMap.map_degree (Morita.CohomologyMap.ofMap (f.map ..)) ha

theorem ext {a b : BundledDGHom A} (l : a.src = b.src) (r : a.dst = b.dst)
    (h : HEq a.val b.val) : a = b := by
  cases a; cases b
  cases l; cases r; cases h; rfl

end BundledDGHom

end

end OAI.CategoryTheory.DG.BarGluing

/-! ## Cutting signatures -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

open OAI.Algebra.BigradedComplex BigradedDG
set_option backward.isDefEq.respectTransparency false

section

variable {A X Y Z : DG.DGCat}

/-- `BeckChevalley` both directions. -/
structure TwoSidedBeckChevalley (s : A ⟶ X) (t : A ⟶ Y) (u : X ⟶ Z) (v : Y ⟶ Z) : Prop where
  fst : BeckChevalley s t u v
  snd : BeckChevalley t s v u

theorem TwoSidedBeckChevalley.swap {s : A ⟶ X} {t : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (h : TwoSidedBeckChevalley s t u v) : TwoSidedBeckChevalley t s v u := ⟨h.snd, h.fst⟩

end

namespace SplitSeam

open Slot

variable {d : SplitSeam.{u}} {i : d.West} {j : d.East} {p q : d.Node}

def eastAct (p : d.Node) (y : d.EastMark j q) :
    ActiveCat.mk ctx⟦arrow p q⟧ ⟶ ActiveCat.mk ctx⟦east j p⟧ :=
  contextHom⟦_, _ | .actEast (.var _ 0) (.splitSeamKey _ (.east y))⟧

def westAct (x : d.WestMark i p) (q : d.Node) :
    ActiveCat.mk ctx⟦arrow p q⟧ ⟶ ActiveCat.mk ctx⟦west i q⟧ :=
  contextHom⟦_, _ | .actWest (.splitSeamKey _ (.west x)) (.var _ 0)⟧

/-- Insert the negative slot by a mark. -/
def westHere (x : d.WestMark i p) (j : d.East) :
    ActiveCat.mk ctx⟦east j p⟧ ⟶ ActiveCat.mk ctx⟦west i p, east j p⟧ :=
  contextHom⟦_, _ | .splitSeamKey _ (.west x), .var _ 0⟧

/-- Insert the positive slot by a mark. -/
def eastHere (i : d.West) (y : d.EastMark j q) :
    ActiveCat.mk ctx⟦west i q⟧ ⟶ ActiveCat.mk ctx⟦west i q, east j q⟧ :=
  contextHom⟦_, _ | .var _ 0, .splitSeamKey _ (.east y)⟧

def westJoin (x : d.WestMark i p) (h : d.canJoin i j) :
    ActiveCat.mk ctx⟦east j p⟧ ⟶ ActiveCat.mk ctx⟦Slot.join i j h⟧ :=
  westHere x j ≫ join p h

def eastJoin (y : d.EastMark j q) (h : d.canJoin i j) :
    ActiveCat.mk ctx⟦west i q⟧ ⟶ ActiveCat.mk ctx⟦Slot.join i j h⟧ :=
  eastHere i y ≫ join q h

end SplitSeam

namespace Seam

open Color
variable {s : Seam.{u}} (p q r t : s.Node)

def mergeTwo (j k : s.Node) :
    ActiveCat.mk ctx⟦arrow p q, arrow q r, bimodule j k⟧ ⟶ ActiveCat.mk ctx⟦arrow p r,
      bimodule j k⟧ :=
  contextHom⟦_, _ | .stack (.var _ 0) (.var _ 1), .var _ 2⟧

def LL :
    ActiveCat.mk ctx⟦arrow p q, arrow q r, bimodule r t⟧ ⟶ ActiveCat.mk ctx⟦arrow p q,
      bimodule q t⟧ :=
  contextHom⟦_, _ | .var _ 0, .left (.var _ 1) (.var _ 2)⟧

def RR :
    ActiveCat.mk ctx⟦arrow p q, arrow q r, bimodule t p⟧ ⟶ ActiveCat.mk ctx⟦arrow q r,
      bimodule t q⟧ :=
  contextHom⟦_, _ | .var _ 1, .right (.var _ 2) (.var _ 0)⟧

def LR :
    ActiveCat.mk ctx⟦arrow p q, arrow r t, bimodule q r⟧ ⟶ ActiveCat.mk ctx⟦arrow r t,
      bimodule p r⟧ :=
  contextHom⟦_, _ | .var _ 1, .left (.var _ 0) (.var _ 2)⟧

def RL :
    ActiveCat.mk ctx⟦arrow p q, arrow r t, bimodule q r⟧ ⟶ ActiveCat.mk ctx⟦arrow p q,
      bimodule q t⟧ :=
  contextHom⟦_, _ | .var _ 0, .right (.var _ 2) (.var _ 1)⟧

end Seam

namespace BarGluing

open Seam Seam.Color

/-- Prepend condition for an arbitrary would-be cyclic bar. -/
def Prepend {V : Type} (β : VertexString V ⥤ DG.DGCat) : Prop :=
  ∀ (p : V) {l m : VertexString V} (f : l ⟶ m),
    BeckChevalley (β.map (VertexString.consMap p f))
      (β.map ((VertexString.drop p).app l))
      (β.map ((VertexString.drop p).app m))
      (β.map f)

class HasBarGluing : Prop where

  /-- Span square, any strict derived colimit cocone. -/
  span {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
      (h : F.Segal) (r : F.Rigid)
      {z : DG.DGCat} {t : F.barDiagram ⟶ (const _).obj z} (c : IsHocolim (ho t))
      (p q : s.Node) :
    TwoSidedBeckChevalley (F.act (left p q p)) (F.act (right q p q))
      (SplitDiagram.leg t p) (SplitDiagram.leg t q)

  prepend {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
      (h : F.Segal) (r : F.Rigid) :
    Prepend F.barDiagram

  of_prepend {V : Type} {β : VertexString V ⥤ DG.DGCat}
      (h : Prepend β)
      {z : DG.DGCat} {t : β ⟶ (const _).obj z} (c : IsHocolim (ho t))
      (p q : V) :
    BeckChevalley (β.map ((tune⟦p, q⟧).vertex 0))
      (β.map ((tune⟦p, q⟧).vertex (Fin.last 1)))
      (t.app (VertexString.one p)) (t.app (VertexString.one q))

  /-- Reduced separating square in `SplitSeam`, at negative mark x, positive mark y. -/
  splitSeam {d : SplitSeam.{0}} (k : d.Pair)
      {F : SplitDiagram (TermContext d.Slot) DG.DGCat} (h : F.Segal)
      (r : (k.preservesCuts.pullObj F).Rigid)
      {z : DG.DGCat} {t : (k.preservesCuts.pullObj F).barDiagram ⟶ (const _).obj z}
      (c : IsHocolim (ho t))
      {p q : d.Node} (x : d.WestMark k.west p) (y : d.EastMark k.east q) :
    TwoSidedBeckChevalley (F.act (SplitSeam.eastAct p y)) (F.act (SplitSeam.westAct x q))
      (F.act (SplitSeam.westHere x k.east) ≫ SplitDiagram.leg t p)
      (F.act (SplitSeam.eastHere k.west y) ≫ SplitDiagram.leg t q)

  left_left {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
      (h : F.Segal) (rig : F.Rigid)
      (p q r t : s.Node) :
    TwoSidedBeckChevalley (F.act (LL p q r t)) (F.act (mergeTwo p q r r t))
      (F.act (left p q t)) (F.act (left p r t))

  right_right {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
      (h : F.Segal) (rig : F.Rigid)
      (p q r t : s.Node) :
    TwoSidedBeckChevalley (F.act (RR p q r t)) (F.act (mergeTwo p q r t p))
      (F.act (right t q r)) (F.act (right t p r))

  left_right {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DG.DGCat}
      (h : F.Segal) (rig : F.Rigid)
      (p q r t : s.Node) :
    TwoSidedBeckChevalley (F.act (LR p q r t)) (F.act (RL p q r t))
      (F.act (right p r t)) (F.act (left p q t))

  left_change {s : Seam.{0}} {F G : SplitDiagram (TermContext s.Color) DG.DGCat}
      (τ : F ⟶ G) (hf : F.Segal) (hg : G.Segal) (rig : F.Rigid)
      (p q r : s.Node) (h : WeakEq (τ.app ctx⟦arrow p q⟧)) :
    TwoSidedBeckChevalley (F.act (left p q r)) (τ.app _) (τ.app _) (G.act (left p q r))

  right_change {s : Seam.{0}} {F G : SplitDiagram (TermContext s.Color) DG.DGCat}
      (τ : F ⟶ G) (hf : F.Segal) (hg : G.Segal) (rig : F.Rigid)
      (p q r : s.Node) (h : WeakEq (τ.app ctx⟦arrow q r⟧)) :
    TwoSidedBeckChevalley (F.act (right p q r)) (τ.app _) (τ.app _) (G.act (right p q r))

  /-- Cancel `BeckChevalley` given generation along v. -/
  cancel_horiz {O X Y Z B C : DG.DGCat}
      {s : O ⟶ X} {t : O ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
      {s' : X ⟶ B} {u' : B ⟶ C} {v' : Z ⟶ C}
      (w : BeckChevalley s t u v) (w' : CommSq s' u u' v')
      (h : BeckChevalley (s ≫ s') t u' (v ≫ v')) (d : DGCat.SplitGenerates v) :
    BeckChevalley s' u u' v'

  cancel_vert {O X Y Z B C : DG.DGCat}
      {s : O ⟶ X} {t : O ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
      {t' : Y ⟶ B} {u' : Z ⟶ C} {v' : B ⟶ C}
      (w : BeckChevalley s t u v) (w' : CommSq v t' u' v')
      (h : BeckChevalley s (t ≫ t') (u ≫ u') v') (d : DGCat.SplitGenerates u) :
    BeckChevalley v t' u' v'

namespace HasBarGluing

variable [HasBarGluing]

/-- Literal joining version of span. -/
theorem join_span {s : Seam.{0}} (e : s.Closed) {F : SplitDiagram (TermContext s.Color) DG.DGCat}
    (h : F.Segal) (r : F.Rigid) (c : IsHocolim (ho (F.joinCone e)))
    (p q : s.Node) :
    TwoSidedBeckChevalley (F.act (left p q p)) (F.act (right q p q))
      (F.act (close p e)) (F.act (close q e)) := by
  simpa only [SplitDiagram.leg_joinCone] using span h r c p q

theorem join_splitSeam {d : SplitSeam.{0}} (k : d.Pair) (e : d.Closed)
    {F : SplitDiagram (TermContext d.Slot) DG.DGCat} (h : F.Segal)
    (r : (k.preservesCuts.pullObj F).Rigid)
    (c : IsHocolim (ho ((k.preservesCuts.pullObj F).joinCone e)))
    {p q : d.Node} (x : d.WestMark k.west p) (y : d.EastMark k.east q) :
    TwoSidedBeckChevalley (F.act (SplitSeam.eastAct p y)) (F.act (SplitSeam.westAct x q))
      (F.act (SplitSeam.westJoin x (k.opens e))) (F.act (SplitSeam.eastJoin y (k.opens e))) := by
  have f (p : d.Node) :
      SplitDiagram.leg ((k.preservesCuts.pullObj F).joinCone e) p =
        F.act (SplitSeam.join p (k.opens e)) :=
    ((k.preservesCuts.pullObj F).leg_joinCone e p).trans (congrArg F.act (k.close p e))
  rw [SplitSeam.westJoin, SplitSeam.eastJoin, SplitDiagram.act_comp, SplitDiagram.act_comp, ← f,
      ← f]
  exact splitSeam k h r c x y

end HasBarGluing

end BarGluing

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.SplitDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Seam

lemma segal_morita {J : Type*} [Category* J] [HasProjections J] {F G : SplitDiagram J DG.DGCat}
    {τ : F ⟶ G} (w : WeakEq τ) : F.Segal ↔ G.Segal := by
  unfold Segal
  apply forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun c => ?_
  rw [← WeakEq.left (WeakEq.tensor (w _) (w _)), ← τ.split, WeakEq.right (w _)]

lemma joinCone_morita {s : Seam.{0}} (o : s.Closed)
    {F G : SplitDiagram (TermContext s.Color) DG.DGCat}
    {τ : F ⟶ G} (w : WeakEq τ) :
    IsHocolim (ho (F.joinCone o)) ↔ IsHocolim (ho (G.joinCone o)) := by
  let a := τ.app ctx⟦Color.join o⟧
  let b : F.barDiagram ⟶ G.barDiagram := {
    app := fun _ => τ.app _
    naturality := fun _ _ _ => τ.act_natural _
  }
  have wa : WeakEq a := w _
  have wb : WeakEq b := fun _ => w _
  have := wa.isIso
  have := wb.isIso
  have e : ho (F.joinCone o) ≫ hoConst _ (ho a) = ho b ≫ ho (G.joinCone o) := by
    rw [hoConst_ho, ← ho_comp, ← ho_comp]
    exact congrArg _ (NatTrans.ext (funext fun _ => τ.act_natural _))
  constructor
  · intro h
    have H := h.post (ho a)
    rw [e] at H
    simpa using H.pre (inv (ho b))
  · intro h
    have H := h.pre (ho b)
    rw [← e] at H
    simpa only [Category.assoc, ← HoAction.comp, IsIso.hom_inv_id, HoAction.id,
      Category.comp_id] using H.post (inv (ho a))

end

end OAI.CategoryTheory.DG.SplitDiagram
