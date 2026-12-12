import OAI.CategoryTheory.DG.ActionOnCohomology
import OAI.CategoryTheory.DG.DoubledComparison
import OAI.CategoryTheory.DG.PathRepresentations
import OAI.CategoryTheory.DG.VertexRegrading

/-!
Pairings on a diagram of actions pull back along compatible embeddings of its components.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.PathColor.DiagramMap
variable {V W : Type} {j k : V → W} {X : Diagram V} {Y : Diagram W}

inductive Same (f : DiagramMap j X Y) : ∀ {k}, DiagramMap k X Y → Prop
  | refl : Same f f

namespace Same

variable {f : DiagramMap j X Y} {g : DiagramMap k X Y}

lemma of_eq {g : DiagramMap j X Y} (e : f = g) : f.Same g := by subst e; exact .refl

lemma doubled (h : f.Same g) : f.doubled.Same g.doubled := by cases h; exact .refl

lemma positive (h : f.Same g) : f.positive.Same g.positive := by cases h; exact .refl

end Same
end CategoryTheory.DG.PathColor.DiagramMap

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.PathColor hiding Diagram

structure DegreeFunction (D : ColorQuiver) where
  fn (i) : D.Colors i → ℤ
  eq : ∀ {i j} (f : D.Edge i j) v, fn i v = fn j (D.mapColors f v)

variable {D E : ColorQuiver} {r : D.Map E} {c : DegreeFunction D} {d : DegreeFunction E}

def DegreeFunction.Same (r : D.Map E) (c : DegreeFunction D) (d : DegreeFunction E) : Prop :=
  ∀ i v, c.fn i v = d.fn (r.index i) (r.colors i v)

structure PathDiagramFamily (D : ColorQuiver) where
  obj (i) : PathColor.Diagram (D.Colors i)
  map : ∀ {i j} (f : D.Edge i j), PathColor.DiagramMap (D.mapColors f) (obj i) (obj j)

variable {X T : PathDiagramFamily D} {Y U : PathDiagramFamily E}

namespace PathDiagramFamily

structure Map (r : D.Map E) (X : PathDiagramFamily D) (Y : PathDiagramFamily E) where
  app (i) : PathColor.DiagramMap (r.colors i) (X.obj i) (Y.obj (r.index i))
  natural : ∀ {i j} (f : D.Edge i j),
    ((X.map f).comp (app j)).Same ((app i).comp (Y.map (r.edge f)))

def SegalCof (X : PathDiagramFamily D) : Prop := ∀ i, (X.obj i).SegalCof

def Map.Weak (f : Map r X Y) : Prop := ∀ i a, WeakEq ((f.app i).app a)

def positiveAlgebra (X : PathDiagramFamily D) : AlgebraFamily D where
  obj i := positive (X.obj i)
  map f := (X.map f).positive

def Map.positiveAlgebra (f : Map r X Y) : X.positiveAlgebra.Map r Y.positiveAlgebra where
  app i := (f.app i).positive
  natural e := (f.natural e).positive

def envelopingAlgebra (X : PathDiagramFamily D) : AlgebraFamily D where
  obj i := doubled (X.obj i)
  map f := (X.map f).doubled

def Map.envelopingAlgebra (f : Map r X Y) : X.envelopingAlgebra.Map r Y.envelopingAlgebra where
  app i := (f.app i).doubled
  natural e := (f.natural e).doubled

def shiftedRepresentation (X : PathDiagramFamily D) (K : PathRepFunctor) (c : DegreeFunction D) :
    AlgebraRepFamily X.envelopingAlgebra where
  obj i := (K.make (X.obj i)).twist (c.fn i)
  map f := (K.map (X.map f)).twist (c.eq f)

section
variable {V W S : Type} {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
  {Z : PathColor.Diagram S}
  {j j' : V → W} {k : W → S} {v : V → ℤ} {w : W → ℤ} {t : S → ℤ}

private lemma same (K : PathRepFunctor)
    {f : PathColor.DiagramMap j X Y} {g : PathColor.DiagramMap j' X Y} (h : f.Same g)
    (e : ∀ x, v x = w (j x)) (e' : ∀ x, v x = w (j' x)) :
    ((K.map f).twist e).Same ((K.map g).twist e') := by cases h; exact .refl

private lemma comp (K : PathRepFunctor) (f : PathColor.DiagramMap j X Y)
    (g : PathColor.DiagramMap k Y Z)
    (e : ∀ x, v x = w (j x)) (d : ∀ x, w x = t (k x)) :
    (((K.map f).twist e).comp ((K.map g).twist d)).Same
      ((K.map (f.comp g)).twist (e := v) (s := t) fun x => (e x).trans (d _)) := by
  rw [K.comp]
  exact .refl

end

def Map.shiftedRepresentation (f : Map r X Y) (K : PathRepFunctor)
    (cost : DegreeFunction.Same r c d) :
    AlgebraRepFamily.Map f.envelopingAlgebra (X.shiftedRepresentation K c)
      (Y.shiftedRepresentation K d) where
  app i := (K.map (f.app i)).twist (cost i)
  natural {i j} e :=
    (comp K (X.map e) (f.app j) (c.eq e) (cost j)).trans (
      (same K (f.natural e) _ _).trans (
        comp K (f.app i) (Y.map (r.edge e)) (cost i) (d.eq _)).symm)

lemma Map.Weak.shiftedRepresentation {f : Map r X Y} (h : f.Weak)
    (hx : X.SegalCof) (hy : Y.SegalCof) (K : PathRepFunctor) (cost : DegreeFunction.Same r c d) :
    (f.shiftedRepresentation K cost).Quasi :=
  fun i => (K.quasi (hx i) (hy _) (f.app i) (h i)).twist (cost i)

end PathDiagramFamily

structure PairingDiagram (X T : PathDiagramFamily D) where
  neg (i) : (reflected _).obj (X.obj i) ⟶ T.obj i
  pos (i) : X.obj i ⟶ T.obj i
  natural : ∀ {i j} (f : D.Edge i j),
    DiagonalComparisonSquare (neg i) (pos i) (neg j) (pos j) (X.map f) (T.map f)

namespace PairingDiagram

def pair (B : PairingDiagram X T) :
    X.envelopingAlgebra.Hom (T.positiveAlgebra.tensor T.positiveAlgebra.op) where
  app i := diagonalComparison (B.neg i) (B.pos i)
  natural f := .of_eq (B.natural f).diagonalComparison_natural.symm

def diag (B : PairingDiagram X T) : AlgebraRepFamily X.envelopingAlgebra :=
  T.positiveAlgebra.diagonal.res B.pair

abbrev RepComparison (B : PairingDiagram X T) (K : PathRepFunctor) (c : DegreeFunction D) :=
  RepZigzag (X.shiftedRepresentation K c) B.diag

structure Square (B : PairingDiagram X T) (B' : PairingDiagram Y U)
    (f : PathDiagramFamily.Map r X Y) (g : PathDiagramFamily.Map r T U) : Prop where
  compatibility (i) : DiagonalComparisonSquare (B.neg i) (B.pos i) (B'.neg (r.index i)) (B'.pos (r.index i))
    (f.app i) (g.app i)

namespace Square

variable {B : PairingDiagram X T} {B' : PairingDiagram Y U}
    {f : PathDiagramFamily.Map r X Y} {g : PathDiagramFamily.Map r T U}
    (s : Square B B' f g)
include s

lemma pair :
    B.pair.comp (g.positiveAlgebra.tensor g.positiveAlgebra.op) =
      f.envelopingAlgebra.comp B'.pair :=
  AlgebraFamily.Map.ext (funext fun i => (s.compatibility i).diagonalComparison_natural)

def diag : AlgebraRepFamily.Map f.envelopingAlgebra B.diag B'.diag :=
  g.positiveAlgebra.diagonal.restrictSquare s.pair

lemma quasi (w : g.Weak) : s.diag.Quasi :=
  AlgebraRepFamily.Map.Quasi.restrictSquare
    (AlgebraFamily.Map.diagonal_quasi (a := g.positiveAlgebra) fun i x =>
      ((DGCat.weakEq_morita _).mp (w i ((plus _).obj x))).1)
    s.pair

end Square
end PairingDiagram
end Geometry.Skein.CupDescent

end

end OAI

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.PathColor MonoidalCategory

variable {V W U : Type} {j : V → W} {k : W → U}
    {X : PathColor.Diagram V} {Y : PathColor.Diagram W} {Z : PathColor.Diagram U}
    {A : AlgebraDiagram V DGCat} {B : AlgebraDiagram W DGCat} {C : AlgebraDiagram U DGCat}

structure PairedAction (X : PathColor.Diagram V) (A : AlgebraDiagram V DGCat) where
  pos : (positive X).Hom A
  neg : (negative X).Hom A.op

abbrev PairedAction.pair (r : PairedAction X A) : (doubled X).Hom (A.tensor A.op) :=
  ((unpair _).realize X).comp (r.pos.tensor r.neg)

structure Commutes (r : PairedAction X A) (s : PairedAction Y B)
    (f : PathColor.DiagramMap j X Y) (a : AlgebraDiagram.Map j A B) : Prop where
  pos (x) : r.pos.app x ≫ a.app x = f.positive.app x ≫ s.pos.app (x.relabel j)
  neg (x) : r.neg.app x ≫ a.op.app x = f.negative.app x ≫ s.neg.app (x.relabel j)

variable {r : PairedAction X A} {s : PairedAction Y B} {t : PairedAction Z C}
  {f : PathColor.DiagramMap j X Y} {a : AlgebraDiagram.Map j A B}
  {g : PathColor.DiagramMap k Y Z} {b : AlgebraDiagram.Map k B C}

lemma Commutes.pair (e : Commutes r s f a) :
    r.pair.comp (a.tensor a.op) = f.doubled.comp s.pair := by
  refine AlgebraDiagram.Map.ext (funext fun x => ?_)
  change ((_ : _ ⟶ _) ≫ (r.pos.app x ⊗ₘ r.neg.app x)) ≫ (a.app x ⊗ₘ a.op.app x) = _
  erw [assoc, tensorHom_comp_tensorHom, e.pos, e.neg, ← tensorHom_comp_tensorHom,
    ← assoc, ← unpair_natural]
  rfl

structure ActionEmbedding (K : PathRepFunctor) (j : V → W) (r : PairedAction X A)
    (s : PairedAction Y B) where
  pathMap : PathColor.DiagramMap j X Y
  diagramMap : AlgebraDiagram.Map j A B
  commutes : Commutes r s pathMap diagramMap
  quasi : (K.map pathMap).Quasi
  ff (x) : DGCat.QuasiFullyFaithful (diagramMap.app x)

variable {K : PathRepFunctor}

variable {V' W' U' : Type} {j' : V' → W'} {k' : W' → U'}
    {X' : PathColor.Diagram V'} {Y' : PathColor.Diagram W'} {Z' : PathColor.Diagram U'}
    {A' : AlgebraDiagram V' DGCat} {B' : AlgebraDiagram W' DGCat} {C' : AlgebraDiagram U' DGCat}
    {r' : PairedAction X' A'} {s' : PairedAction Y' B'} {t' : PairedAction Z' C'}
    {l : V → V'} {m : W → W'} {n : U → U'}

/-- Square over a pair of embeddings. -/
structure Square (e : ActionEmbedding K j r s) (e' : ActionEmbedding K j' r' s')
    (f : PathColor.DiagramMap l X X') (a : AlgebraDiagram.Map l A A')
    (g : PathColor.DiagramMap m Y Y') (b : AlgebraDiagram.Map m B B') : Prop where
  pathMap : (f.comp e'.pathMap).Same (e.pathMap.comp g)
  diagramMap : (a.comp e'.diagramMap).Same (e.diagramMap.comp b)

end

end OAI.Geometry.Skein.PairingDescent

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG CupDescent

variable {V W V' W' : Type} {j : V → W} {j' : V' → W'}
    {X : PathColor.Diagram V} {Y : PathColor.Diagram W}
    {A : AlgebraDiagram V DGCat} {B : AlgebraDiagram W DGCat}
    {X' : PathColor.Diagram V'} {Y' : PathColor.Diagram W'}
    {A' : AlgebraDiagram V' DGCat} {B' : AlgebraDiagram W' DGCat}

structure ActionDiagram (D : ColorQuiver) where
  degree : DegreeFunction D
  pairedDiagram : PathDiagramFamily D
  actionDiagram : AlgebraFamily D
  pairedAction (i : D.Index) : PairedAction (pairedDiagram.obj i) (actionDiagram.obj i)
  commutes : ∀ {i j} (e : D.Edge i j),
    Commutes (pairedAction i) (pairedAction j) (pairedDiagram.map e) (actionDiagram.map e)

variable {D : ColorQuiver} (P : ActionDiagram D) (K : PathRepFunctor)

def ActionDiagram.pair :
    P.pairedDiagram.envelopingAlgebra.Hom (P.actionDiagram.tensor P.actionDiagram.op) where
  app i := (P.pairedAction i).pair
  natural e := .of_eq (P.commutes e).pair.symm

abbrev ActionDiagram.DescendedAction :=
  RepZigzag (P.pairedDiagram.shiftedRepresentation K P.degree) (P.actionDiagram.diagonal.res P.pair)

structure Restriction (r : PairedAction X A) where
  index : D.Index
  key : V → D.Colors index
  actionEmbedding : ActionEmbedding K key r (P.pairedAction index)

variable {P K} {r : PairedAction X A} {s : PairedAction Y B} {r' : PairedAction X' A'}
  {s' : PairedAction Y' B'}

namespace Restriction

abbrev degree (H : Restriction P K r) := P.degree.fn H.index ∘ H.key

structure Compatible (H : Restriction P K r) (I : Restriction P K s)
    (f : PathColor.DiagramMap j X Y) (a : AlgebraDiagram.Map j A B) : Prop where
  commutes : Commutes r s f a
  witness : ∃ e : D.Edge H.index I.index,
    Square H.actionEmbedding I.actionEmbedding f a (P.pairedDiagram.map e) (P.actionDiagram.map e)

lemma Compatible.degree
    {H : Restriction P K r} {I : Restriction P K s} {f : PathColor.DiagramMap j X Y}
      {a : AlgebraDiagram.Map j A B}
    (q : Compatible H I f a) (x) : H.degree x = I.degree (j x) := by
  obtain ⟨e, he⟩ := q.witness
  exact (P.degree.eq e (H.key x)).trans
    (congrArg (P.degree.fn I.index) (congrFun he.diagramMap.key.symm x))

end Restriction

namespace RestrictedDiagram

structure RestrictedAction (P : ActionDiagram D) (K : PathRepFunctor) where
  V : Type
  X : PathColor.Diagram V
  A : AlgebraDiagram V DGCat
  pairedAction : PairedAction X A
  atActionDiagram : Restriction P K pairedAction

structure Link (S T : RestrictedAction P K) where
  j : S.V → T.V
  f : PathColor.DiagramMap j S.X T.X
  a : AlgebraDiagram.Map j S.A T.A
  compatible : S.atActionDiagram.Compatible T.atActionDiagram f a

variable (P K)

def indexDiagram : ColorQuiver where
  Index := RestrictedAction P K
  Edge := Link
  Colors := RestrictedAction.V
  mapColors e := e.j

def projection : (indexDiagram P K).Map D where
  index i := i.atActionDiagram.index
  colors i := i.atActionDiagram.key
  edge e := e.compatible.witness.choose

def family : ActionDiagram (indexDiagram P K) where
  pairedDiagram := ⟨RestrictedAction.X, fun e => e.f⟩
  actionDiagram := ⟨RestrictedAction.A, fun e => e.a⟩
  pairedAction := RestrictedAction.pairedAction
  degree := ⟨fun i => i.atActionDiagram.degree, fun e => e.compatible.degree⟩
  commutes e := e.compatible.commutes

def pairMap : (family P K).pairedDiagram.Map (projection P K) P.pairedDiagram where
  app i := i.atActionDiagram.actionEmbedding.pathMap
  natural e := e.compatible.witness.choose_spec.pathMap

def actionMap : (family P K).actionDiagram.Map (projection P K) P.actionDiagram where
  app i := i.atActionDiagram.actionEmbedding.diagramMap
  natural e := e.compatible.witness.choose_spec.diagramMap

lemma projection_preservesDegree : DegreeFunction.Same (projection P K) (family P K).degree P.degree :=
  fun _ _ => rfl

lemma pair :
    (family P K).pair.comp ((actionMap P K).tensor (actionMap P K).op) =
      (pairMap P K).envelopingAlgebra.comp P.pair :=
  AlgebraFamily.Map.ext (funext fun i => i.atActionDiagram.actionEmbedding.commutes.pair)

private lemma quasiIso
    {D1 D2 : ColorQuiver} {m : D1.Map D2} {c : DegreeFunction D1} {d : DegreeFunction D2}
    {B1 : PathDiagramFamily D1} {B2 : PathDiagramFamily D2} (f : B1.Map m B2)
    (q : ∀ i, (K.map (f.app i)).Quasi) (cost : DegreeFunction.Same m c d) :
    (f.shiftedRepresentation K cost).Quasi :=
  fun i => (q i).twist (cost i)

lemma q1 : ((pairMap P K).shiftedRepresentation K (projection_preservesDegree P K)).Quasi :=
  quasiIso K (pairMap P K) (fun i => i.atActionDiagram.actionEmbedding.quasi) (projection_preservesDegree P K)

lemma q2 : ((actionMap P K).diagonal.restrictSquare (pair P K)).Quasi :=
  AlgebraRepFamily.Map.Quasi.restrictSquare
    (AlgebraFamily.Map.diagonal_quasi (a := actionMap P K) fun i
        x => i.atActionDiagram.actionEmbedding.ff x)
    (pair P K)

variable {P K}

def pullbackAction (p : P.DescendedAction K) : (family P K).DescendedAction K :=
  p.pull (q1 P K) (q2 P K)

end RestrictedDiagram

namespace Restriction
open RestrictedDiagram

abbrev restrictedAction (H : Restriction P K r) : RestrictedAction P K :=
  ⟨_, _, _, r, H⟩

def diagonalComparison (H : Restriction P K r) (p : P.DescendedAction K) :
    DiagonalComparison ((K.make X).twist H.degree) A :=
  (pullbackAction p).diagonalComparison H.restrictedAction

lemma Compatible.diagonalComparison {H : Restriction P K r} {I : Restriction P K s}
    {f : PathColor.DiagramMap j X Y} {a : AlgebraDiagram.Map j A B}
    (q : Compatible H I f a) (p : P.DescendedAction K) :
    (H.diagonalComparison p).Compatible (I.diagonalComparison p) ((K.map f).twist q.degree) a :=
  (pullbackAction p).compatible_diagonalComparison (i := H.restrictedAction)
    (j := I.restrictedAction) ⟨_, _, _, q⟩

end Restriction

end

end OAI.Geometry.Skein.PairingDescent

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.AlgebraRep.Map

lemma twist_shiftElement {V W : Type} {j : V → W}
    {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {a : AlgebraDiagram.Map j A B}
    {K : AlgebraRep A} {L : AlgebraRep B} (c : Map a K L)
    {v : V → ℤ} {w : W → ℤ} (h : ∀ x, v x = w (j x))
    {x : VertexString V} {i : (A.obj x).Obj} (p : K.HElement x i) :
    (c.twist h).mapH (x := x) (i := i) (GrassmannH.shift (x.endpointShift v) p) =
      GrassmannH.shift ((x.relabel j).endpointShift w) (c.mapH p) :=
  Grassmann.ext fun _ => rfl

end CategoryTheory.DG.AlgebraRep.Map

namespace Geometry.Skein.CupDescent
open _root_.CategoryTheory OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.PathColor hiding Diagram

variable {D E : ColorQuiver} {r : D.Map E} {c : DegreeFunction D} {d : DegreeFunction E}
  {K : PathRepFunctor} {X T : PathDiagramFamily D} {Y U : PathDiagramFamily E}
  {f : PathDiagramFamily.Map r X Y} {g : PathDiagramFamily.Map r T U}

namespace PathDiagramFamily

abbrev Source (X : PathDiagramFamily D) (i : D.Index) (s : SingleEdge (D.Colors i)) :=
  (s.pointedTarget (X.obj i)).src.Obj

abbrev PointedHom (X : PathDiagramFamily D) (i : D.Index) (s : SingleEdge (D.Colors i))
    (a : X.Source i s) :=
  (s.pointedTarget (X.obj i)).PointedHom a

def shiftedClass (X : PathDiagramFamily D) (K : PathRepFunctor) (c : DegreeFunction D) (i : D.Index)
    (s : SingleEdge (D.Colors i))
    (a : X.Source i s) (m : X.PointedHom i s a) :
    ((X.shiftedRepresentation K c).obj i).HElement s.vertexString a :=
  GrassmannH.shift (s.vertexString.endpointShift (c.fn i)) (K.homologyEquiv _ s a m)

lemma Map.dot_shiftedClass (f : Map r X Y) (cost : DegreeFunction.Same r c d)
    (K : PathRepFunctor) (i : D.Index) (s : SingleEdge (D.Colors i)) (a : X.Source i s)
    (m : X.PointedHom i s a) :
    ((f.shiftedRepresentation K cost).app i).mapH (X.shiftedClass K c i s a m) =
      Y.shiftedClass K d (r.index i) (s.relabel (r.colors i)) _
        (((f.app i).compositionMap s).send rfl m) :=
  (AlgebraRep.Map.twist_shiftElement (K.map (f.app i)) (cost i)
    (x := s.vertexString) (i := a) (K.homologyEquiv _ s a m)).trans
    (congrArg (GrassmannH.shift _) (K.homologyEquiv_nat (f.app i) s a m))

end PathDiagramFamily

namespace PairingDiagram

abbrev targetCategory (T : PathDiagramFamily D) (i : D.Index) (s : SingleEdge (D.Colors i)) :=
  (T.positiveAlgebra.obj i).obj s.vertexString

variable (B : PairingDiagram X T) (i : D.Index) (s : SingleEdge (D.Colors i))

abbrev stop (a : X.Source i s) : (targetCategory T i s).Obj :=
  (((B.pair.app i).app s.vertexString).obj a).1

abbrev start (a : X.Source i s) : (targetCategory T i s).Obj :=
  (((B.pair.app i).app s.vertexString).obj a).2

abbrev ComparisonHom (a : X.Source i s) :=
  GrassmannHomH (targetCategory T i s) (B.start i s a) (B.stop i s a)

def Represents (p : B.RepComparison K c) (i : D.Index) (s : SingleEdge (D.Colors i))
    (a : X.Source i s) (m : X.PointedHom i s a) (d : B.ComparisonHom i s a) : Prop :=
  HEq ((p.path i).transportH (X.shiftedClass K c i s a m)) d

namespace Square

variable {B} {B' : PairingDiagram Y U}
    {p : B.RepComparison K c} {q : B'.RepComparison K d}

private lemma through_diagonal {A : AlgebraFamily D} {A' : AlgebraFamily E}
    {P : AlgebraFamily D} {P' : AlgebraFamily E}
    {b : A.Hom (P.tensor P.op)} {b' : A'.Hom (P'.tensor P'.op)}
    (g : P.Map r P') {f : A.Map r A'}
    (w : b.comp (g.tensor g.op) = f.comp b')
    (q : (g.diagonal.restrictSquare w).Quasi)
    (i : D.Index) (x : VertexString (D.Colors i)) (z : ((A.obj i).obj x).Obj)
    (t : ((P.diagonal.res b).obj i).HElement x z)
    (h : GrassmannHomH ((P.obj i).obj x) ((((b.app i).app x).obj z).2)
        ((((b.app i).app x).obj z).1)) :
    HEq t h ↔ HEq (((g.diagonal.restrictSquare w).app i).mapH t)
      (GrassmannH.via ((g.app i).app x) h) := by
  have a : HEq (((g.diagonal.restrictSquare w).app i).mapH (x := x) (i := z) h)
      (GrassmannH.via ((g.app i).app x) h) :=
    g.diagonal.restrictSquare_mapH w (i := i) (x := x) (z := z) h
  constructor
  · intro e
    have e' : t = h := eq_of_heq e
    rw [e']; exact a
  · exact fun e => heq_of_eq ((q i).mapH_bijective.injective
      (eq_of_heq (e.trans a.symm)))

def Sync (e : Square B B' f g) (cost : DegreeFunction.Same r c d)
    (p : B.RepComparison K c) (q : B'.RepComparison K d) : Prop :=
  ∀ i, AlgebraRep.CommutesOnH ((f.shiftedRepresentation K cost).app i) (e.diag.app i)
    (p.path i) (q.path (r.index i))

lemma Sync.iff
    {e : Square B B' f g} {cost : DegreeFunction.Same r c d}
    (sq : e.Sync cost p q) (wg : g.Weak)
    {i : D.Index} {s : SingleEdge (D.Colors i)}
    {a : X.Source i s} {m : X.PointedHom i s a} {h : B.ComparisonHom i s a}
    {b : Y.Source (r.index i) (s.relabel (r.colors i))}
    {n : Y.PointedHom (r.index i) (s.relabel (r.colors i)) b}
    {h' : B'.ComparisonHom (r.index i) (s.relabel (r.colors i)) b}
    (ab : ((f.app i).compositionMap s).src.obj a = b)
    (mn : ((f.app i).compositionMap s).send ab m = n)
    (hh : HEq (GrassmannH.via ((g.positiveAlgebra.app i).app s.vertexString) h) h') :
    B.Represents p i s a m h ↔ B'.Represents q (r.index i) (s.relabel (r.colors i)) b n h' := by
  subst b; subst n
  have e1 := through_diagonal g.positiveAlgebra e.pair (e.quasi wg) i s.vertexString a
    ((p.path i).transportH (X.shiftedClass K c i s a m)) h
  erw [sq i, f.dot_shiftedClass] at e1
  exact e1.trans ⟨fun e => e.trans hh, fun e => e.trans hh.symm⟩

def pull (e : Square B B' f g) (cost : DegreeFunction.Same r c d)
    (hx : X.SegalCof) (hy : Y.SegalCof) (wf : f.Weak) (wg : g.Weak)
    (q : B'.RepComparison K d) :
    { p : B.RepComparison K c // e.Sync cost p q } :=
  ⟨q.pull (wf.shiftedRepresentation hx hy K cost) (e.quasi wg), fun i =>
    (q.zigzagSquare_pull _ _ i).commutesOnH⟩

end Square
end PairingDiagram

end Geometry.Skein.CupDescent

end

end OAI

namespace OAI.Geometry.Skein.PairingDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG CupDescent OAI.CategoryTheory.DG.PathColor

variable {V : Type} {X : PathColor.Diagram V} {A : AlgebraDiagram V DGCat}

abbrev PairedAction.Pairing (r : PairedAction X A) (s : SingleEdge V)
    (a : (s.pointedTarget X).src.Obj) :=
  GrassmannHomH (A.obj s.vertexString) (((r.pair.app s.vertexString).obj a).2)
    (((r.pair.app s.vertexString).obj a).1)

variable {D E : ColorQuiver} {r : D.Map E} {P : ActionDiagram D} {Q : ActionDiagram E}
  {K : PathRepFunctor}

/-- The signal at a port carries m to d. -/
def EvaluatesPair (p : P.DescendedAction K) (i : D.Index) (s : SingleEdge (D.Colors i))
    (a : P.pairedDiagram.Source i s) (m : P.pairedDiagram.PointedHom i s a)
      (d : (P.pairedAction i).Pairing s a) : Prop :=
  HEq ((p.path i).transportH (P.pairedDiagram.shiftedClass K P.degree i s a m)) d

lemma transportH_heq_iff_via {A : AlgebraFamily D} {A' : AlgebraFamily E}
    {P : AlgebraFamily D} {P' : AlgebraFamily E}
    {b : A.Hom (P.tensor P.op)} {b' : A'.Hom (P'.tensor P'.op)}
    (g : P.Map r P') {f : A.Map r A'}
    (w : b.comp (g.tensor g.op) = f.comp b')
    (q : (g.diagonal.restrictSquare w).Quasi)
    (i : D.Index)
    {K : AlgebraRep (A.obj i)} {K' : AlgebraRep (A'.obj (r.index i))}
    (p : WeakZigzag K ((P.diagonal.res b).obj i))
    (p' : WeakZigzag K' ((P'.diagonal.res b').obj (r.index i)))
    (c : AlgebraRep.Map (f.app i) K K')
    (e : AlgebraRep.CommutesOnH c ((g.diagonal.restrictSquare w).app i) p p')
    (x : VertexString (D.Colors i)) (z : ((A.obj i).obj x).Obj)
    (t : K.HElement x z)
    (h : GrassmannHomH ((P.obj i).obj x) ((((b.app i).app x).obj z).2)
        ((((b.app i).app x).obj z).1)) :
    HEq (p.transportH t) h ↔ HEq (p'.transportH (c.mapH t))
      (GrassmannH.via ((g.app i).app x) h) := by
  have a : HEq (((g.diagonal.restrictSquare w).app i).mapH (x := x) (i := z) h)
      (GrassmannH.via ((g.app i).app x) h) :=
    g.diagonal.restrictSquare_mapH w (i := i) (x := x) (z := z) h
  rw [← e]
  constructor
  · intro he
    have hh : p.transportH t = h := eq_of_heq he
    rw [hh]; exact a
  · exact fun he => heq_of_eq ((q i).mapH_bijective.injective
      (eq_of_heq (he.trans a.symm)))

lemma evaluatesPair_iff (p : P.DescendedAction K) (p' : Q.DescendedAction K)
    (f : P.pairedDiagram.Map r Q.pairedDiagram)
    (g : P.actionDiagram.Map r Q.actionDiagram)
    (c : DegreeFunction.Same r P.degree Q.degree)
    (w : P.pair.comp (g.tensor g.op) = f.envelopingAlgebra.comp Q.pair)
    (q : (g.diagonal.restrictSquare w).Quasi)
    (i : D.Index)
    (e : AlgebraRep.CommutesOnH ((f.shiftedRepresentation K c).app i)
        ((g.diagonal.restrictSquare w).app i)
      (p.path i) (p'.path (r.index i)))
    {s : SingleEdge (D.Colors i)}
    {a : P.pairedDiagram.Source i s} {m : P.pairedDiagram.PointedHom i s a}
      {d : (P.pairedAction i).Pairing s a}
    {b : Q.pairedDiagram.Source (r.index i) (s.relabel (r.colors i))}
    {m' : Q.pairedDiagram.PointedHom (r.index i) (s.relabel (r.colors i)) b}
    {d' : (Q.pairedAction (r.index i)).Pairing (s.relabel (r.colors i)) b}
    (hab : ((f.app i).compositionMap s).src.obj a = b)
    (hm : ((f.app i).compositionMap s).send hab m = m')
    (hd : HEq (GrassmannH.via ((g.app i).app s.vertexString) d) d') :
    EvaluatesPair p i s a m d ↔ EvaluatesPair p' (r.index i) (s.relabel (r.colors i)) b m' d' := by
  subst b; subst m'
  have k := transportH_heq_iff_via g w q i _ _ _ e s.vertexString a (P.pairedDiagram.shiftedClass _ _ _ _ _ m) d
  erw [f.dot_shiftedClass] at k
  exact k.trans ⟨fun h => h.trans hd, fun h => h.trans hd.symm⟩

namespace Restriction
open RestrictedDiagram

variable {r : PairedAction X A} (H : Restriction P K r) (p : P.DescendedAction K)

def RepresentsPairing (s : SingleEdge V) (a : (s.pointedTarget X).src.Obj)
    (m : (s.pointedTarget X).PointedHom a)
    (d : r.Pairing s a) : Prop :=
  HEq ((H.diagonalComparison p).path.transportH (x := s.vertexString) (i := a)
    (GrassmannH.shift (s.vertexString.endpointShift H.degree) (K.homologyEquiv X s a m))) d

lemma receives_iff {s : SingleEdge V} {a : (s.pointedTarget X).src.Obj}
    {m : (s.pointedTarget X).PointedHom a}
    {d : r.Pairing s a}
    {b : P.pairedDiagram.Source H.index (s.relabel H.key)}
    {m' : P.pairedDiagram.PointedHom H.index (s.relabel H.key) b}
    {d' : (P.pairedAction H.index).Pairing (s.relabel H.key) b}
    (hab : (H.actionEmbedding.pathMap.compositionMap s).src.obj a = b)
    (hm : (H.actionEmbedding.pathMap.compositionMap s).send hab m = m')
    (hd : HEq (GrassmannH.via (H.actionEmbedding.diagramMap.app s.vertexString) d) d') :
    H.RepresentsPairing p s a m d ↔ EvaluatesPair p H.index (s.relabel H.key) b m' d' :=
  evaluatesPair_iff (pullbackAction p) p (pairMap P K) (actionMap P K)
    (projection_preservesDegree P K) (pair P K) (q2 P K) H.restrictedAction
    (p.zigzagSquare_pull (q1 P K) (q2 P K) H.restrictedAction).commutesOnH hab hm hd

end Restriction

end

end OAI.Geometry.Skein.PairingDescent
