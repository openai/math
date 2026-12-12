import OAI.Geometry.Skein.DiskEnhancement.VerticalEvaluation

/-!
A lift of a composable diagram of operations is determined by its action on labels.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

structure ComposableRelation where
  R : Type
  Related : R → R → Prop
  seq {x y z : _} : Related x y → Related y z → Related x z

def boundaryTuples [IntervalOperations] (I : Type) (P : Topology.Prism) : ComposableRelation where
  R := DiskEnhancement.BoundaryFamily I P
  Related := FeasibleFamily
  seq := FeasibleFamily.seq

variable {C : CylinderAlgebra .bare} {o : PrismExtension C}
variable {P Q R : Topology.Prism}

structure BoundaryDiagram (d : ComposableRelation) (P : Topology.Prism) where
  boundary : d.R → VertexLabel P
  ok {x y : _} : d.Related x y → Feasible (boundary x) (boundary y)

variable {d d' : ComposableRelation} {x y z : d.R}
variable {I J : Type}

namespace BoundaryDiagram

lemma ext {a b : BoundaryDiagram d P} (e : ∀ t, a.boundary t = b.boundary t) : a = b := by
  cases a; cases b; congr; exact funext e

abbrev color (a : BoundaryDiagram d P) (p : d.Related x y) : EdgeColor P :=
  familyColor (a.ok p)

def pull (a : BoundaryDiagram d P) (r : Q ⟶ P) : BoundaryDiagram d Q where
  boundary x := (a.boundary x).pull r
  ok p := feasible_pull (a.ok p) r

end BoundaryDiagram

structure ComposableRelation.Hom (d d' : ComposableRelation) where
  onR : d.R → d'.R
  ok {x y : _} : d.Related x y → d'.Related (onR x) (onR y)

abbrev InputDiagrams (I : Type) (d : ComposableRelation) (P : Topology.Prism) :=
  I → BoundaryDiagram d P

namespace InputDiagrams
variable (u : InputDiagrams I d P)

abbrev pull (r : Q ⟶ P) : InputDiagrams I d Q := fun i => (u i).pull r

abbrev colors (p : d.Related x y) : I → EdgeColor P := fun i => (u i).color p

abbrev boundaryTupleMap [IntervalOperations] : d.Hom (boundaryTuples I P) :=
  ⟨fun x i => (u i).boundary x, fun p i => (u i).ok p⟩

end InputDiagrams

def universalInputs [IntervalOperations] (I : Type) (P : Topology.Prism) :
    InputDiagrams I (boundaryTuples I P) P :=
  fun i => ⟨fun x => x i, fun p => p i⟩

structure OperationDiagram (u : InputDiagrams I d P) (c : BoundaryDiagram d P) where
  relatedOperation {x y : _} (p : d.Related x y) : Operation (u.colors p) (c.color p)

namespace OperationDiagram
variable {u : InputDiagrams I d P} {c : BoundaryDiagram d P}

lemma ext {m n : OperationDiagram u c}
    (e : ∀ x y (p : d.Related x y), m.relatedOperation p = n.relatedOperation p) : m = n := by
  cases m; cases n; congr; funext x y p; exact e x y p

def pull (n : OperationDiagram u c) (r : Q ⟶ P) : OperationDiagram (u.pull r) (c.pull r) :=
  ⟨fun p => (n.relatedOperation p).pull r⟩

def InputSupport (n : OperationDiagram u c) (s : Set I) : Prop :=
  ∀ {x y : _} (p : d.Related x y), (n.relatedOperation p).used = s

def var (u : InputDiagrams I d P) (i : I) : OperationDiagram u (u i) :=
  ⟨fun _ => .var _ i⟩

variable {w : InputDiagrams J d P}

def DisjointInputs (m : ∀ i, OperationDiagram w (u i)) : Prop :=
  ∀ {x y : _} (p : d.Related x y), DisjointUses (fun i => (m i).relatedOperation p)

def sub [Finite I] (n : OperationDiagram u c)
    (m : ∀ i, OperationDiagram w (u i)) (a : DisjointInputs m) : OperationDiagram w c :=
  ⟨fun p => (n.relatedOperation p).sub _ (a p)⟩

end OperationDiagram

variable [IntervalOperations]
open OAI.CategoryTheory.DG.MarkedDG

structure OperationLift (X : VerticalEvaluation o) [Finite I]
    {u : InputDiagrams I d P} {c : BoundaryDiagram d P} (n : OperationDiagram u c) where
  supportedMap {x y : _} (p : d.Related x y) : X.supportedMap (u.colors p) (c.color p)
  realizes {x y : _} (p : d.Related x y) : DiskEnhancement.Realizes X (n.relatedOperation p) (supportedMap p)
  doubles {x y z : _} (p : d.Related x y) (q : d.Related y z)
    (F : LabelFamily) (a : ∀ i, F.obj (X.cat (u.colors p i)))
    (b : ∀ i, F.obj (X.cat (u.colors q i))) :
    F.map (X.composeVertical (c.ok p) (c.ok q)) (F.pair
      ((supportedMap p).evalLabels F.toLaxLabels a) ((supportedMap q).evalLabels F.toLaxLabels b)) =

      (supportedMap (d.seq p q)).evalLabels F.toLaxLabels
        (fun i => F.map (X.composeVertical ((u i).ok p) ((u i).ok q)) (F.pair (a i) (b i)))

variable [Finite I] [Finite J]
variable {u : InputDiagrams I d P} {c : BoundaryDiagram d P} {n : OperationDiagram u c}
variable {X Y : VerticalEvaluation o}

namespace OperationLift

variable (g : OperationLift X n)

/-- Fully faithful through all rows. -/
def FullyFaithful : Prop :=
  ∀ {x y : _} (p : d.Related x y), QuasiFullyFaithful (g.supportedMap p).map

def var (X : VerticalEvaluation o) (u : InputDiagrams I d P) (i : I) :
    OperationLift X (.var u i) where
  supportedMap p := (X.tensorFamily (u.colors p)).var i
  realizes _ := .var X _ i
  doubles p q F a b := by rw [SupportedMap.var_evalLabels,SupportedMap.var_evalLabels,SupportedMap.var_evalLabels]

lemma fullyFaithful_var (u : InputDiagrams I d P) (i : I) : (var X u i).FullyFaithful :=
  fun _ => qff_tensorStable.slot _ _

variable {w : InputDiagrams J d P} {m : ∀ i, OperationDiagram w (u i)}

def sub (h : ∀ i, OperationLift X (m i)) (a : OperationDiagram.DisjointInputs m) :
    OperationLift X (n.sub m a) where
  supportedMap p := (X.tensorFamily (u.colors p)).substitute _
    (Realizes.disjointInputs (fun i => (h i).realizes p) (a p)) (g.supportedMap p)

  realizes p := (g.realizes p).sub (a := a p) (fun i => (h i).realizes p)
  doubles p q F a b := by
    rw [SupportedMap.sub_evalLabels, SupportedMap.sub_evalLabels, SupportedMap.sub_evalLabels,
        g.doubles p q F]
    exact congrArg _ (funext fun i => (h i).doubles p q F a b)

lemma FullyFaithful.sub {h : ∀ i, OperationLift X (m i)} (a : OperationDiagram.DisjointInputs m)
    (v : g.FullyFaithful) (e : ∀ i, (h i).FullyFaithful) :
    (g.sub h a).FullyFaithful :=
  fun p => (qff_tensorStable.pack (X.tensorFamily (w.colors p)).strong (X.tensorFamily (u.colors p))
    (Realizes.disjointInputs (fun i => (h i).realizes p) (a p)) (fun i => e i p) _).comp (v p)

end OperationLift

def HasFullRealization (X : VerticalEvaluation o) (n : OperationDiagram u c) : Prop :=
  ∃ g : OperationLift X n, g.FullyFaithful

lemma HasFullRealization.var (u : InputDiagrams I d P) (i : I) :
    HasFullRealization X (.var u i) :=
  ⟨_, OperationLift.fullyFaithful_var u i⟩

lemma HasFullRealization.sub {w : InputDiagrams J d P} {m : ∀ i, OperationDiagram w (u i)}
    (v : HasFullRealization X n) (e : ∀ i, HasFullRealization X (m i))
      {a : OperationDiagram.DisjointInputs m} :
    HasFullRealization X (n.sub m a) := by
  obtain ⟨_, w⟩ := v
  choose _ h using e
  exact ⟨_, OperationLift.FullyFaithful.sub _ a w h⟩

def CompositionCompatible (X : VerticalEvaluation o) (n : OperationDiagram u c) : Prop :=
  ∀ {x y z} (p : d.Related x y) (q : d.Related y z)
    (a : ∀ i, ObjectFamily (u.colors p i)) (b : ∀ i, ObjectFamily (u.colors q i)),
    (X.composeVertical (c.ok p) (c.ok q)).obj ((n.relatedOperation p).evaluate a, (n.relatedOperation q).evaluate b) =
      (n.relatedOperation (d.seq p q)).evaluate
        (fun i => (X.composeVertical ((u i).ok p) ((u i).ok q)).obj (a i, b i))

namespace BaseChangeMap

variable {r : Q ⟶ P} (f : BaseChangeMap X Y r)

omit [Finite I] in
lemma cross (F : LabelFamily) (p : d.Related x y) (q : d.Related y z)
    (a : ∀ i, F.obj (X.cat (u.colors p i)))
    (b : ∀ i, F.obj (X.cat (u.colors q i))) :
    (fun i => F.map (f.app (u.colors (d.seq p q) i))
      (F.map (X.composeVertical ((u i).ok p) ((u i).ok q)) (F.pair (a i) (b i)))) =
    (fun i => F.map (Y.composeVertical (((u.pull r) i).ok p) (((u.pull r) i).ok q))
      (F.pair (F.map (f.app _) (a i)) (F.map (f.app _) (b i)))) :=
  funext fun i => f.evalLabels ((u i).ok p) ((u i).ok q) F.toLaxLabels (a i) (b i)

include f in
lemma back_hasFullRealization (v : ArrayAction)
    (t : CompositionCompatible X n) (w : HasFullRealization Y (n.pull r)) :
    HasFullRealization X n := by
  obtain ⟨g, wide⟩ := w
  choose k s e using fun {x y} (p : d.Related x y) =>
    f.back v (n := n.relatedOperation p) (g.realizes p)
  refine ⟨⟨k, s, ?_⟩, fun p => (f.ff_iff (e p)).mpr (wide p)⟩
  intro x y z p q F a b
  apply F.reflect (f.dk (c.color (d.seq p q))).qff
  · intro i
    simp only [F.valueAt_map, F.valueAt_pair, F.valueAt_evalLabels, (s _).onLabels]
    exact t p q _ _
  have on {x y} (p : d.Related x y) (a) :
      F.map (f.app (c.color p)) ((k p).evalLabels F.toLaxLabels a) =
        (g.supportedMap p).evalLabels F.toLaxLabels (fun i => F.map (f.app _) (a i)) :=
    (e p).evalLabels F.toLaxLabels a
  erw [f.evalLabels (c.ok p) (c.ok q), on p, on q, on (d.seq p q), f.cross F p q a b]
  exact g.doubles p q F _ _

def Full : Prop := ∀ c, Function.Surjective (f.app c).obj

universe w

lemma onto (h : f.Full) (F : LaxLabels.{w} MarkedDG) (c : EdgeColor P) :
    Function.Surjective (F.map (f.app c)) := by
  choose k e using h c
  obtain ⟨b, -, l⟩ := (f.dk c).qff.lift_exists (𝟙 _) k (fun i => (e i).symm)
  exact fun x => ⟨F.map b x, by rw [← F.map_comp, l, F.map_id]⟩

lemma fore_hasFullRealization (v : ArrayAction)
    (h : f.Full) (w : HasFullRealization X n) :
    HasFullRealization Y (n.pull r) := by
  obtain ⟨g, wide⟩ := w
  choose k s e using fun {x y} (p : d.Related x y) =>
    f.fore v (g.realizes p) (fun _ => h _)
  refine ⟨⟨k, s, ?_⟩, fun p => (f.ff_iff (e p)).mp (wide p)⟩
  intro x y z p q F a b
  choose l el using fun i => f.onto h F.toLaxLabels (u.colors p i) (a i)
  choose m em using fun i => f.onto h F.toLaxLabels (u.colors q i) (b i)
  have on {x y} (p : d.Related x y) (a) :
      F.map (f.app (c.color p)) ((g.supportedMap p).evalLabels F.toLaxLabels a) =
        (k p).evalLabels F.toLaxLabels (fun i => F.map (f.app _) (a i)) :=
    (e p).evalLabels F.toLaxLabels a
  erw [← funext el, ← funext em, ← on p, ← on q,
    ← f.evalLabels (c.ok p) (c.ok q), ← f.cross F p q l m, ← on (d.seq p q),
    g.doubles p q F]

end BaseChangeMap

omit [IntervalOperations] in
private lemma upgrade
    {U V W : I → MarkedDG} (un : ∀ i, Nonempty (U i).Obj) (vn : ∀ i, Nonempty (V i).Obj)
    {A B D : MarkedDG} (m : ∀ i, U i ⊗ V i ⟶ W i) (M : A ⊗ B ⟶ D)
    (f : SupportedMap.OnMarkedDG U A) (g : SupportedMap.OnMarkedDG V B)
      (k : SupportedMap.OnMarkedDG W D)
    {s : Set I} (fs : f.support = s) (gs : g.support = s) (ks : k.support = s)
    (h : ∀ (F : LabelFamily) a b,
      F.map M (F.pair (f.evalLabels F.toLaxLabels a) (g.evalLabels F.toLaxLabels b)) =
        k.evalLabels F.toLaxLabels (fun i => F.map (m i) (F.pair (a i) (b i))))
    (F : LaxLabels.{1} MarkedDG) (a : ∀ i, F.obj (U i)) (b : ∀ i, F.obj (V i)) :
    F.map M (F.pair (f.evalLabels F a) (g.evalLabels F b)) =
      k.evalLabels F (fun i => F.map (m i) (F.pair (a i) (b i))) := by
  let J := Sum.elim U V
  let B₀ := IndexedTensor.choose J
  let x (i : I) : SupportedMap.OnMarkedDG J (U i) := B₀.var (.inl i)
  let y (i : I) : SupportedMap.OnMarkedDG J (V i) := B₀.var (.inr i)
  let l := (IndexedTensor.choose U).substitute x
    (fun _ _ n => B₀.var_decompose (fun e => n (Sum.inl.inj e))) f
  let r := (IndexedTensor.choose V).substitute y
    (fun _ _ n => B₀.var_decompose (fun e => n (Sum.inr.inj e))) g
  let u := (l.pair r (by simp [l, r, x, y])).post M
  let z (i) : SupportedMap.OnMarkedDG J (W i) :=
    ((x i).pair (y i) (by simp [x, y])).post (m i)
  let v := (IndexedTensor.choose W).substitute z (by
    intro i j n
    simp [z, x, y, n.symm]) k
  have ul (F : LaxLabels.{1} MarkedDG) (t : ∀ i, F.obj (J i)) :
      u.evalLabels F t =
        F.map M (F.pair (f.evalLabels F (fun i => t (.inl i)))
          (g.evalLabels F (fun i => t (.inr i)))) := by
    simp [SupportedMap.evalLabels, u, l, r, x, y, B₀]
  have vr (F : LaxLabels.{1} MarkedDG) (t : ∀ i, F.obj (J i)) :
      v.evalLabels F t =
        k.evalLabels F (fun i => F.map (m i) (F.pair (t (.inl i)) (t (.inr i)))) := by
    simp [SupportedMap.evalLabels, v, z, x, y, B₀]
  have eq : u = v := by
    refine LabelFamily.evalLabels_ext (fun i => ?_) ?_ ?_
    · cases i
      · exact un _
      · exact vn _
    · ext (i|i) <;> simp [u,l,r,v,z,x,y,fs,gs,ks]
    intro G t
    rw [ul, vr]
    exact h G _ _
  let t : ∀ i, F.obj (J i) := Sum.rec a b
  exact (ul F t).symm.trans ((congrArg (fun q => q.evalLabels F t) eq).trans (vr F t))

open VerticalEvaluation

section
variable {D : Targets I P}

private lemma supportedMap_doubles (v : ArrayAction) (M : TargetComposition D)
    (k : ∀ {x y} (p : FeasibleFamily x y), SupportedMap.OnMarkedDG (X.factors p) (D p))
    {s : Set I} (sc : ∀ {x y} (p : FeasibleFamily x y), (k p).support = s)
    (h : ∀ {x y z} (p : FeasibleFamily x y) (q : FeasibleFamily y z)
      (F : LabelFamily) (a : ∀ i, F.obj (X.factors p i)) (b : ∀ i, F.obj (X.factors q i)),
      F.map (M p q) (F.pair ((k p).evalLabels F.toLaxLabels a) ((k q).evalLabels F.toLaxLabels b)) =
        (k (p.seq q)).evalLabels F.toLaxLabels (X.factorComp p q F.toLaxLabels a b)) :
    PreservesComposition (X := X) (s := s) M (fun p => (k p).atSupport (sc p)) := by
  intro x y z p q F a b
  rw [SupportedMap.tensorLabels_at, SupportedMap.tensorLabels_at, SupportedMap.tensorLabels_at]
  exact upgrade (fun _ => v.available _) (fun _ => v.available _)
    (fun i => X.composeVertical (p i) (q i)) _ _ _ _ (sc p) (sc q) (sc _) (h p q) F a b

end

namespace BaseChangeMap

variable {r : Q ⟶ P} (f : BaseChangeMap X Y r)
variable {t : BoundaryDiagram (boundaryTuples I P) P} {m : OperationDiagram (universalInputs I P) t}
  {s : Set I}

lemma match_operationLift (v : ArrayAction) (l : X.UniquelyDetermined) (sc : m.InputSupport s)
    {g : OperationLift X m} (w : g.FullyFaithful) (h : OperationLift Y (m.pull r))
    {x y} (p : FeasibleFamily x y) : f.Fits (g.supportedMap p) (h.supportedMap p) := by
  let D : Targets I P := fun p => Y.cat ((t.color p).pull r)
  let M : TargetComposition D := fun p q => Y.composeVertical ((t.pull r).ok p) ((t.pull r).ok q)
  let lg {x y} (p : FeasibleFamily x y) : SupportedMap.OnMarkedDG (X.factors p) (D p) :=
    (g.supportedMap p).post (f.app _)
  let rh {x y} (p : FeasibleFamily x y) : SupportedMap.OnMarkedDG (X.factors p) (D p) :=
    (h.supportedMap p).precompFamily (f.inputs p.colors)
  have ls {x y} (p : FeasibleFamily x y) : (lg p).support = s :=
    (g.realizes p).inputSupport.trans (sc p)
  have rs {x y} (p : FeasibleFamily x y) : (rh p).support = s :=
    (h.realizes p).inputSupport.trans (sc p)
  refine SupportedMap.at_inj (ls p) (rs p) ?_
  refine l M (supportedMap_doubles v M lg ls ?_) (supportedMap_doubles v M rh rs ?_)
    (fun _ _ p => f.realizes_mat v (g.realizes p) (h.realizes p) (ls p) (rs p)) ?_ x y p
  · intro x y z p q F a b
    unfold lg
    erw [SupportedMap.post_evalLabels, SupportedMap.post_evalLabels, SupportedMap.post_evalLabels,
      ← f.evalLabels (t.ok p) (t.ok q), g.doubles p q F]
    rfl
  · intro x y z p q F a b
    unfold rh
    rw [SupportedMap.precompFamily_evalLabels, SupportedMap.precompFamily_evalLabels,
        SupportedMap.precompFamily_evalLabels]
    exact (h.doubles p q F _ _).trans
      (congrArg _ (f.cross (u := universalInputs I P) F p q a b).symm)
  · exact fun _ _ p => (qff_tensorStable.atScope_iff _ _).mpr ((w p).comp (f.dk _).qff)

end BaseChangeMap

namespace OperationLift
variable {t : BoundaryDiagram (boundaryTuples I P) P} {m : OperationDiagram (universalInputs I P) t}
  {s : Set I}

lemma unique (v : ArrayAction) (l : X.UniquelyDetermined) (sc : m.InputSupport s)
    {g : OperationLift X m} (w : g.FullyFaithful) (h : OperationLift X m) :
    g = h := by
  have e : ∀ x y (p : FeasibleFamily x y), g.supportedMap p = h.supportedMap p := by
    intro x y p
    have u : (g.supportedMap p).CommSquare (h.supportedMap p)
        (fun i => X.pull (p.colors i) (𝟙 _)) (X.pull (t.color p) (𝟙 _)) :=
      (X.pullbackMap (𝟙 P)).match_operationLift v l sc w h p
    apply SupportedMap.ext_evalLabels
    intro F a
    have e := u.evalLabels F a
    simp only [X.pull_id, F.map_id] at e
    exact e.trans (congrArg _ (funext fun i => F.map_id _))
  cases g; cases h; congr; funext x y p; exact e x y p

end OperationLift

end

end OAI.Geometry.Skein.DiskEnhancement
