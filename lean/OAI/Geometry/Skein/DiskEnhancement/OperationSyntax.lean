import OAI.Geometry.Skein.DiskEnhancement.VerticalEvaluation

/-!
Geometric and enhanced operations share substitution, support and evaluation on input labels.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable {P Q : Topology.Prism}
universe a

structure OperationSyntax (P : Topology.Prism) where
  expr {I : Type} [Finite I] (x : I → EdgeColor P) (c : EdgeColor P) : Type a
  atSet {I : Type} [Finite I] {x : I → EdgeColor P} {c : EdgeColor P} :
    expr x c → Set I
  var {I : Type} [Finite I] (x : I → EdgeColor P) (i : I) : expr x (x i)
  atSet_var {I : Type} [Finite I] (x : I → EdgeColor P) (i : I) :
    atSet (var x i) = {i}
  sub {I J : Type} [Finite I] [Finite J] {x : I → EdgeColor P} {y : J → EdgeColor P}
    {c : EdgeColor P} (q : expr x c) (w : ∀ i, expr y (x i)) :
    (∀ ⦃i i' j⦄, j ∈ atSet (w i) → j ∈ atSet (w i') → i = i') → expr y c
  atSet_sub {I : Type} [Finite I] {x : I → EdgeColor P} {c : EdgeColor P}
    {J : Type} [Finite J] {y : J → EdgeColor P}
    (q : expr x c) (w : ∀ i, expr y (x i)) (d) :
    atSet (sub q w d) = {j | ∃ i ∈ atSet q, j ∈ atSet (w i)}
  test : Type (a + 1)
  val (t : test) (c : EdgeColor P) : Type a
  read {I : Type} [Finite I] {x : I → EdgeColor P} {c : EdgeColor P}
    (t : test) (q : expr x c) : (∀ i, val t (x i)) → val t c
  read_var {I : Type} [Finite I] (x : I → EdgeColor P)
    (t : test) (i : I) (s : ∀ i, val t (x i)) :
    read t (var x i) s = s i
  read_sub {I : Type} [Finite I] {x : I → EdgeColor P} {c : EdgeColor P}
    {J : Type} [Finite J] {y : J → EdgeColor P}
    (t : test) (q : expr x c) (w : ∀ i, expr y (x i))
    (d) (s : ∀ j, val t (y j)) :
    read t (sub q w d) s = read t q (fun i => read t (w i) s)
  detect {I : Type} [Finite I] {x : I → EdgeColor P} {c : EdgeColor P}
    {q q' : expr x c} : (∀ t s, read t q s = read t q' s) → q = q'

variable {I J : Type} [Finite I] [Finite J]
variable {x : I → EdgeColor P} {y : J → EdgeColor P} {c : EdgeColor P}

namespace OperationSyntax

variable (D : OperationSyntax P)

abbrev DisjointInputs (w : ∀ i, D.expr y (x i)) :=
  ∀ ⦃i i' j⦄, j ∈ D.atSet (w i) → j ∈ D.atSet (w i') → i = i'

def select (x : I → EdgeColor P) (i : I) (e : x i = c) : D.expr x c :=
  e ▸ D.var x i

lemma atSet_select (i : I) (e : x i = c) :
    D.atSet (D.select x i e) = {i} := by
  subst c; exact D.atSet_var ..

omit [Finite I] in
lemma disjointInputs_pre (y : J → EdgeColor P) (i : I → J) (h : Function.Injective i)
    (e : ∀ k, y (i k) = x k) :
    D.DisjointInputs (fun k => D.select y (i k) (e k)) := by
  intro k l j
  simp only [D.atSet_select, Set.mem_singleton_iff]
  exact fun u v => h (u.symm.trans v)

lemma read_select (t : D.test) (i : I) (e : x i = c)
    (s : ∀ i, D.val t (x i)) :
    D.read t (D.select x i e) s = e ▸ s i := by
  subst c; exact D.read_var ..

structure PullbackMap (D' : OperationSyntax Q) (r : Q ⟶ P) where
  relates {I : Type} [Finite I] {x : I → EdgeColor P} {c : EdgeColor P} :
    D.expr x c → D'.expr (BaseChangeMap.pulls r x) (c.pull r) → Prop
  var {I : Type} [Finite I] (x : I → EdgeColor P) (i : I) :
    relates (D.var x i) (D'.var _ i)
  sub {I J : Type} [Finite I] [Finite J] {x : I → EdgeColor P} {y : J → EdgeColor P}
    {c : EdgeColor P} {q : D.expr x c} {q' : D'.expr (BaseChangeMap.pulls r x) (c.pull r)}
    {w : ∀ i, D.expr y (x i)} {w' : ∀ i, D'.expr (BaseChangeMap.pulls r y) ((x i).pull r)}
    {a : D.DisjointInputs w} {b : D'.DisjointInputs w'} (h : relates q q') (g : ∀ i, relates (w i) (w' i)) :
    relates (D.sub q w a) (D'.sub q' w' b)

lemma PullbackMap.select {D} {D' : OperationSyntax Q} {r : Q ⟶ P} (L : PullbackMap D D' r)
    (i : I) (e : x i = c) :
    L.relates (D.select x i e) (D'.select _ i (congrArg (·.pull r) e)) := by
  subst c
  exact L.var x i

end OperationSyntax

namespace GeometricSyntax

/-- Mark name or detected leg. -/
inductive Test (P : Topology.Prism) where
  | name
  | foot (p : P)

abbrev ModelObject := Leg (Rectangles .plain) () ()

def trace (p : P) (z : Operation x c)
    (s : ∀ _ : I, Set ModelObject) : Set ModelObject :=
  {m | ∃ i, ∃ hi : i ∈ z.used, ∃ k ∈ s i, k.seq (z.leg p hi) = m}

omit [Finite I] in
lemma trace_var (p : P) (x : I → EdgeColor P) (i : I) (s : I → Set ModelObject) :
    trace p (.var x i) s = s i := by
  ext m
  constructor
  · rintro ⟨j, h, k, w, rfl⟩
    obtain rfl : j = i := h
    exact (Leg.seq_id k).symm ▸ w
  · exact fun w => ⟨i, rfl, m, w, Leg.seq_id _⟩

omit [Finite J] in
lemma trace_sub (p : P) (z : Operation x c) (w : ∀ i, Operation y (x i))
    (a : DisjointUses w) (s : J → Set ModelObject) :
    trace p (z.sub w a) s = trace p z (fun i => trace p (w i) s) := by
  ext m
  constructor
  · rintro ⟨j, ⟨⟨i, hi⟩, hj⟩, k, hk, rfl⟩
    exact ⟨i, hi, _, ⟨j, hj, k, hk, rfl⟩, by rw [z.leg_sub w a p hi hj, Leg.assoc]⟩
  · rintro ⟨i, hi, _, ⟨j, hj, k, hk, rfl⟩, rfl⟩
    exact ⟨j, ⟨⟨i, hi⟩, hj⟩, k, hk, by rw [z.leg_sub w a p hi hj, Leg.assoc]⟩

omit [Finite I] in
lemma reveal {z z' : Operation x c} (p : P)
    (h : ∀ s, trace p z s = trace p z' s)
    (i : I) (a : i ∈ z.used) :
    ∃ b : i ∈ z'.used, z.leg p a = z'.leg p b := by
  let s := fun j => {k : ModelObject | j = i ∧ k = Leg.id _ _}
  have hi : z.leg p a ∈ trace p z s :=
    ⟨i, a, _, ⟨rfl, rfl⟩, Leg.id_seq _⟩
  rw [h] at hi
  obtain ⟨_, b, _, ⟨rfl, rfl⟩, e⟩ := hi
  exact ⟨b, e.symm.trans (Leg.id_seq _)⟩

lemma ext_placement_evaluate {z z' : Operation x c} (s : ∀ i, ObjectFamily (x i))
    (k : z.used = z'.used)
    (e : ∀ p i (a : i ∈ z.used) (b : i ∈ z'.used), z.placement p a = z'.placement p b)
    (n : z.evaluate s = z'.evaluate s) :
    z = z' := by
  cases z; cases z'; cases k
  congr 1
  refine OperationFamily.ext (fun p => ?_) (funext fun _ => funext fun _ => Subsingleton.elim
      (α := Unit) ..)
  exact Insertion.insertionSample_ext (funext fun i => e p i i.prop i.prop)
    (fun i => (s i).get p) (congrArg (fun w => w.get p) n)

lemma detect (v : ArrayAction) {z z' : Operation x c}
    (h : ∀ s, z.evaluate s = z'.evaluate s)
    (k : ∀ p s, trace p z s = trace p z' s) :
    z = z' := by
  refine ext_placement_evaluate (fun i => (v.available (x i)).some) ?_
    (fun p i a _ => congrArg Leg.embedding (reveal p (k p) i a).choose_spec) (h _)
  ext i
  exact ⟨fun a => (reveal P.point (k _) i a).choose,
    fun b => (reveal P.point (fun s => (k _ s).symm) i b).choose⟩

def val (t : Test P) (c : EdgeColor P) : Type :=
  match t with
  | .name => ObjectFamily c
  | .foot _ => Set ModelObject

def read (t : Test P) (z : Operation x c) :
    (∀ i, val t (x i)) → val t c :=
  match t with
  | .name => z.evaluate
  | .foot p => trace p z

end GeometricSyntax

def ordinarySyntax (v : ArrayAction) (P : Topology.Prism) : OperationSyntax.{0} P where
  expr := Operation
  atSet := Operation.used
  var := Operation.var
  atSet_var _ _ := rfl
  sub := Operation.sub
  atSet_sub := Operation.used_sub
  test := ULift (GeometricSyntax.Test P)
  val t := GeometricSyntax.val t.down
  read t := GeometricSyntax.read t.down
  read_var _ t i s := by
    obtain ⟨t⟩ := t
    cases t with
    | name => rfl
    | foot p => exact GeometricSyntax.trace_var p _ i s
  read_sub t q w a s := by
    obtain ⟨t⟩ := t
    cases t with
    | name => rfl
    | foot p => exact GeometricSyntax.trace_sub p q w a s
  detect h := GeometricSyntax.detect v (h ⟨.name⟩) (fun p => h ⟨.foot p⟩)

def ordinaryPullback (v : ArrayAction) (r : Q ⟶ P) :
    (ordinarySyntax v P).PullbackMap (ordinarySyntax v Q) r where
  relates q q' := Operation.pull q r = q'
  var x i := Operation.pull_var x i r
  sub := by
    intro I J _ _ x y c q q' w w' a b h g
    subst q'; cases funext g; exact Operation.pull_sub q w a r

variable [IntervalOperations] {C : CylinderAlgebra .bare} {o : PrismExtension C}
  {X Y : VerticalEvaluation o}

omit [Finite I] in
lemma eapart {w : ∀ i, X.supportedMap y (x i)}
    (a : ∀ ⦃i i' j⦄, j ∈ (w i).support → j ∈ (w i').support → i = i') :
    SupportedMap.DisjointSupports w :=
  fun _ _ h => Set.disjoint_left.mpr fun _ p q => h (a p q)

def enhancedSyntax (X : VerticalEvaluation o) (P : Topology.Prism) : OperationSyntax.{1} P where
  expr x c := X.supportedMap x c
  atSet := SupportedMap.support
  var x i := (X.tensorFamily x).var i
  atSet_var _ _ := rfl
  sub q w a := (X.tensorFamily _).substitute w (eapart a) q
  atSet_sub q w a := by
    ext
    rw [IndexedTensor.substitute_support]
    simp
  test := LaxLabels.{1} MarkedDG
  val t c := t.obj (X.cat c)
  read t q := q.evalLabels t
  read_var _ t i := SupportedMap.var_evalLabels i t
  read_sub t q w _ := SupportedMap.sub_evalLabels w _ q t
  detect := SupportedMap.ext_evalLabels

def realizationRelation (v : ArrayAction) (X : VerticalEvaluation o) (P : Topology.Prism) :
    (ordinarySyntax v P).PullbackMap (enhancedSyntax X P) (𝟙 P) where
  relates q q' := DiskEnhancement.Realizes X q q'
  var x i := Realizes.var X x i
  sub := by
    intro I J _ _ x y c q q' w w' a b h g
    exact Realizes.sub h g (a := a) (d := eapart b)

open BaseChangeMap in
lemma BaseChangeMap.fits_sub {r : Q ⟶ P} (l : BaseChangeMap X Y r)
    {q : X.supportedMap x c} {q' : Y.supportedMap (pulls r x) (c.pull r)}
    {w : ∀ i, X.supportedMap y (x i)} {w' : ∀ i, Y.supportedMap (pulls r y) (pulls r x i)}
    {a : SupportedMap.DisjointSupports w} {b : SupportedMap.DisjointSupports w'}
    (h : l.Fits q q') (g : ∀ i, l.Fits (w i) (w' i)) :
    l.Fits ((X.tensorFamily x).substitute w a q)
      ((Y.tensorFamily (pulls r x)).substitute w' b q') := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro t s
  rw [SupportedMap.sub_evalLabels, SupportedMap.sub_evalLabels, h.evalLabels]
  exact congrArg _ (funext fun i => (g i).evalLabels t s)

def compatibleMap {r : Q ⟶ P} (l : BaseChangeMap X Y r) :
    (enhancedSyntax X P).PullbackMap (enhancedSyntax Y Q) r where
  relates q q' := l.Fits q q'
  var x i := by
    change l.Fits ((X.tensorFamily x).var i) ((Y.tensorFamily _).var i)
    apply SupportedMap.CommSquare.of_evalLabels
    intro t s
    rw [SupportedMap.var_evalLabels, SupportedMap.var_evalLabels]
  sub := by
    intro I J _ _ x y c q q' w w' a b h g
    exact l.fits_sub h g (a := eapart a) (b := eapart b)

end

end OAI.Geometry.Skein.DiskEnhancement
