import OAI.Geometry.Skein.PhasedTangle.Plots

/-!
Operations over a prism carry placements, phases and decorations for their used inputs. Substitution
composes these data.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function
universe u v

variable {h : PhaseMode}

structure Signatures (h : PhaseMode) where
  index : Type u
  chamber : index → Manifold.Collars.CollaredPiece 2
  allow (i : index) : Set (Background h (chamber i))

abbrev Emb (U : Signatures h) (i j : U.index) :=
  Manifold.Collars.OrientedEmbedding (U.chamber i).inside (U.chamber j).inside

variable {U : Signatures h}

structure Decorations (U : Signatures h) where
  Tag : Type
  one : Tag
  composeTags {i j : U.index} (e : Emb U i j) (x y : Tag) : Tag

  composeTags_one {i j : U.index} (e : Emb U i j) (x) : composeTags e x one = x
  one_composeTags (i : U.index) (x) : composeTags (i := i) (j := i) (.refl _) one x = x
  composeTags_assoc {i j k : U.index} (e : Emb U i j) (f : Emb U j k) (x y z) :
    composeTags e x (composeTags f y z) = composeTags (e.comp f) (composeTags e x y) z

  Ok {P : Topology.Prism} {i j : U.index} (e : P → Emb U i j) (x : P → Tag) : Prop
  ok_one (P : Topology.Prism) (i : U.index) :
    Ok (i := i) (j := i) (fun _ : P => .refl _) (fun _ => one)
  ok_composeTags {P : Topology.Prism} {i j k : U.index} {e : P → Emb U i j} {f : P → Emb U j k} {x y} :
    Ok e x → Ok f y →
    Ok (i := i) (j := k) (fun p => (e p).comp (f p)) (fun p => composeTags (e p) (x p) (y p))
  ok_pull {P Q : Topology.Prism} {i j : U.index} {e : P → Emb U i j} {x} :
    Ok e x → ∀ r : Q ⟶ P, Ok (fun q => e (r q)) (fun q => x (r q))

def plain (U : Signatures h) : Decorations U where
  Tag := Unit
  one := ()
  composeTags _ _ _ := ()
  composeTags_one _ _ := rfl
  one_composeTags _ _ := rfl
  composeTags_assoc _ _ _ _ _ := rfl
  Ok _ _ := True
  ok_one _ _ := trivial
  ok_composeTags _ _ := trivial
  ok_pull _ _ := trivial

structure Color (T : Decorations U) (P : Topology.Prism) where
  i : U.index
  signature : P → Background h (U.chamber i)
  allowed : ∀ p, signature p ∈ U.allow i
  pp : BackgroundPlot signature

variable {T : Decorations U} {P Q : Topology.Prism}

abbrev Color.chamber (c : Color T P) := U.chamber c.i

def Color.pull (c : Color T P) (r : Q ⟶ P) : Color T Q :=
  ⟨c.i, fun q => c.signature (r q), fun _ => c.allowed _, c.pp.reindex
      (Topology.Prism.piecewiseLinear r)⟩

structure ObjectFamily (c : Color T P) where
  get : ∀ p, DecoratedTangle (c.signature p)
  pp : DecoratedTanglePlot get

def ObjectFamily.pull {c : Color T P} (a : ObjectFamily c) (r : Q ⟶ P) : ObjectFamily (c.pull r) :=
  ⟨fun q => a.get (r q), a.pp.reindex (Topology.Prism.piecewiseLinear r)⟩

lemma ObjectFamily.ext {c : Color T P} {a b : ObjectFamily c} (e : ∀ p, a.get p = b.get p) :
    a = b := by
  cases a; cases b; cases funext e; rfl

variable {ι κ : Type}

structure OperationFamily (b : ι → Color T P) (c : Color T P) where
  op : ∀ p, Insertion (fun i => (b i).signature p) (c.signature p)
  pp : InsertionPlot op
  tag : ι → P → T.Tag
  admissible : ∀ i, T.Ok (i := (b i).i) (j := c.i) (fun p => (op p).placements i) (tag i)

def plainOperationFamily {b : ι → Color (plain U) P} {c : Color (plain U) P}
    (o : ∀ p, Insertion (fun i => (b i).signature p) (c.signature p)) (ho : InsertionPlot o) :
      OperationFamily b c :=
  ⟨o, ho, fun _ _ => (), fun _ => trivial⟩

namespace OperationFamily
variable {b : ι → Color T P} {c : Color T P}

def pull (z : OperationFamily b c) (r : Q ⟶ P) :
    OperationFamily (fun i => (b i).pull r) (c.pull r) where
  op p := z.op (r p)
  pp := z.pp.reindex (Topology.Prism.piecewiseLinear r)
  tag i p := z.tag i (r p)
  admissible i := T.ok_pull (z.admissible i) r

lemma ext {z w : OperationFamily b c} (e : ∀ p, z.op p = w.op p) (d : z.tag = w.tag) :
    z = w := by
  cases z; cases w; cases funext e; cases d; rfl

def unit [Subsingleton ι] (b : ι → Color T P) (i : ι) : OperationFamily b (b i) where
  op p := .unit _ i
  pp := .unit _ (b i).pp
  tag _ _ := T.one
  admissible j := by
    cases Subsingleton.elim j i
    exact T.ok_one P _

def null [IsEmpty ι] (b : ι → Color T P) (n : ObjectFamily c) : OperationFamily b c where
  op p := .null _ (n.get p)
  pp := .null _ n.pp
  tag _ _ := T.one
  admissible i := isEmptyElim i

def evaluate [Finite ι] (z : OperationFamily b c) (n : ∀ i, ObjectFamily (b i)) : ObjectFamily c :=
  ⟨fun p => (z.op p).insert (fun i => (n i).get p), z.pp.insert_plot _ (fun i => (n i).pp)⟩

variable [Finite ι] {J : ι → Type} {r : ∀ i, J i → κ}

def subst (z : OperationFamily b c) (d : κ → Color T P) (hr : InputPartition r)
    (w : ∀ i, OperationFamily (fun j => d (r i j)) (b i)) :
    OperationFamily d c where
  op p := (z.op p).subst _ hr (fun i => (w i).op p)
  pp := z.pp.subst _ hr _ (fun i => (w i).pp)
  tag := hr.assembleFamily (fun _ => _) (fun i j p => T.composeTags (i := (d (r i j)).i) (j := (b i).i)
      (((w i).op p).placements j) ((w i).tag j p) (z.tag i p))
  admissible k := by
    obtain ⟨i, j, rfl⟩ := hr.cover k
    simp only [Insertion.placements_subst, hr.pack_apply]
    exact T.ok_composeTags ((w i).admissible j) (z.admissible i)

lemma tag_subst (z : OperationFamily b c) (d : κ → Color T P) (hr : InputPartition r)
    (w : ∀ i, OperationFamily (fun j => d (r i j)) (b i)) (i : ι) (j : J i) :
    (z.subst d hr w).tag (r i j) = fun p => T.composeTags
      (i := (d (r i j)).i) (j := (b i).i)
      (((w i).op p).placements j) ((w i).tag j p) (z.tag i p) := by unfold subst; simp only [hr.pack_apply]

end OperationFamily

structure Operation (b : ι → Color T P) (c : Color T P) where
  used : Set ι
  operationFamily : OperationFamily (fun i : used => b i) c

namespace Operation
variable {b : ι → Color T P} {c : Color T P}

abbrev op (z : Operation b c) := z.operationFamily.op

abbrev placement (z : Operation b c) (p : P) {i : ι} (h : i ∈ z.used) :
    Emb U (b i).i c.i := (z.op p).placements ⟨i, h⟩

abbrev phase (z : Operation b c) (p : P) {i : ι} (h : i ∈ z.used) :
    (b i).chamber.inside.X → Circle := (z.op p).gauges ⟨i, h⟩

abbrev tag (z : Operation b c) (p : P) {i : ι} (h : i ∈ z.used) :=
  z.operationFamily.tag ⟨i, h⟩ p

lemma ext_coord {z w : Operation b c} (u : z.used = w.used)
    (eraw : ∀ p a a', (∀ i h k, a ⟨i, h⟩ = a' ⟨i, k⟩) →
      (z.op p).insertRaw a = (w.op p).insertRaw a')
    (eact : ∀ p a a', (∀ i h k, a ⟨i, h⟩ = a' ⟨i, k⟩) →
      (z.op p).insert a = (w.op p).insert a')
    (coords : ∀ p (i : ι) (h : i ∈ z.used) (k : i ∈ w.used),
      z.placement p h = w.placement p k ∧ z.phase p h = w.phase p k ∧ z.tag p h = w.tag p k) :
    z = w := by
  cases z; cases w; cases u
  congr 1
  refine OperationFamily.ext (fun p => Insertion.ext ?_ ?_ ?_ ?_) ?_
  · exact fun i => congrArg Manifold.Collars.OrientedEmbedding.f (coords p i i.prop i.prop).1
  · exact funext fun i => (coords p i i.prop i.prop).2.1
  · exact funext fun a => eraw p a a (fun _ _ _ => rfl)
  · exact funext fun a => eact p a a (fun _ _ _ => rfl)
  · exact funext fun i => funext fun p => (coords p i i.prop i.prop).2.2

def var (b : ι → Color T P) (i : ι) : Operation b (b i) :=
  ⟨{i}, .unit (fun (j : ({i} : Set ι)) => b j) ⟨i, rfl⟩⟩

def null (b : ι → Color T P) (a : ObjectFamily c) : Operation b c :=
  ⟨∅, .null _ a⟩

def pull (z : Operation b c) (r : Q ⟶ P) : Operation (fun i => (b i).pull r) (c.pull r) :=
  ⟨z.used, z.operationFamily.pull r⟩

def evaluate [Finite ι] (z : Operation b c) (n : ∀ i, ObjectFamily (b i)) : ObjectFamily c :=
  z.operationFamily.evaluate fun i => n i

lemma null_evaluate [IsEmpty ι] (z : Operation b c) (n : ∀ i, ObjectFamily (b i)) :
    null b (z.evaluate n) = z := by
  refine ext_coord (Set.ext fun i => isEmptyElim i) (fun p _ _ _ => ?_)
    (fun p _ _ _ => ?_) (fun _ i => isEmptyElim i)
  · exact ((z.op p).underlying_insert (fun i => (n i).get p)).trans
      (congrArg _ (funext fun i => (isEmptyElim i.val : False).elim))
  · exact congrArg (z.op p).insert (funext fun i => (isEmptyElim i.val : False).elim)

end Operation

structure Leg (T : Decorations U) (i j : U.index) where
  embedding : Emb U i j
  gauge : (U.chamber i).inside.X → Circle
  tag : T.Tag

namespace Leg

variable {i j k l : U.index}

lemma ext {x y : Leg T i j} (e : x.embedding = y.embedding) (g : x.gauge = y.gauge)
    (d : x.tag = y.tag) :
    x = y := by
  cases x; cases y; cases e; cases g; cases d; rfl

def id (T : Decorations U) (i : U.index) : Leg T i i := ⟨.refl _, 1, T.one⟩

def seq (x : Leg T i j) (y : Leg T j k) : Leg T i k :=
  ⟨x.embedding.comp y.embedding, (y.gauge ∘ x.embedding.f) * x.gauge,
      T.composeTags x.embedding x.tag y.tag⟩

lemma id_seq (x : Leg T i j) : (id T i).seq x = x :=
  ext rfl (mul_one _) (T.one_composeTags ..)

lemma seq_id (x : Leg T i j) : x.seq (id T j) = x :=
  ext rfl (one_mul _) (T.composeTags_one ..)

lemma assoc (x : Leg T i j) (y : Leg T j k) (z : Leg T k l) :
    (x.seq y).seq z = x.seq (y.seq z) :=
  ext rfl (funext fun _ => (mul_assoc ..).symm) (T.composeTags_assoc ..).symm

end Leg

variable {b : ι → Color T P} {c : Color T P} {d : κ → Color T P}

def OperationFamily.leg (z : OperationFamily b c) (p : P) (i : ι) : Leg T (b i).i c.i :=
  ⟨(z.op p).placements i, (z.op p).gauges i, z.tag i p⟩

abbrev Operation.leg (z : Operation b c) (p : P) {i : ι} (h : i ∈ z.used) : Leg T (b i).i c.i :=
  z.operationFamily.leg p ⟨i, h⟩

lemma Operation.leg_var (b : ι → Color T P) (i : ι) (p : P) :
    (var b i).leg p (Set.mem_singleton i) = .id T (b i).i := rfl

lemma Operation.ext {z w : Operation b c} (u : z.used = w.used)
    (eraw : ∀ p a a', (∀ i h k, a ⟨i, h⟩ = a' ⟨i, k⟩) →
      (z.op p).insertRaw a = (w.op p).insertRaw a')
    (eact : ∀ p a a', (∀ i h k, a ⟨i, h⟩ = a' ⟨i, k⟩) →
      (z.op p).insert a = (w.op p).insert a')
    (leg : ∀ p (i : ι) (h : i ∈ z.used) (k : i ∈ w.used),
      z.leg p h = w.leg p k) : z = w :=
  ext_coord u eraw eact fun p i h k =>
    ⟨congrArg Leg.embedding (leg p i h k), congrArg Leg.gauge (leg p i h k),
        congrArg Leg.tag (leg p i h k)⟩

lemma OperationFamily.leg_subst [Finite ι] {J : ι → Type} {r : ∀ i, J i → κ}
    (z : OperationFamily b c)
    (d : κ → Color T P) (hr : InputPartition r) (w : ∀ i, OperationFamily (fun j => d (r i j))
        (b i))
    (p : P) (i : ι) (j : J i) :
    (z.subst d hr w).leg p (r i j) = ((w i).leg p j).seq (z.leg p i) :=
  Leg.ext (Insertion.placements_subst (z.op p) (fun i => (d i).signature p) hr
      (fun i => (w i).op p) i j) (Insertion.gauges_subst (z.op p) (fun i => (d i).signature p) hr
      (fun i => (w i).op p) i j)
    (congrFun (z.tag_subst _ hr w i j) p)

abbrev DisjointUses (w : ∀ i, Operation d (b i)) : Prop :=
  ∀ ⦃i i' j⦄, j ∈ (w i).used → j ∈ (w i').used → i = i'

namespace OperationFamily

private abbrev usedUnion (w : ∀ i, Operation d (b i)) : Set κ :=
  {j | ∃ i, j ∈ (w i).used}

private abbrev rear (w : ∀ i, Operation d (b i)) (i : ι) (j : (w i).used) : usedUnion w :=
  ⟨j, i, j.prop⟩

private lemma rear_splitter (w : ∀ i, Operation d (b i)) (a : DisjointUses w) :
    InputPartition (rear w) := by
  constructor
  · rintro ⟨i, j, h⟩ ⟨i', j', k⟩ e
    have p : j = j' := congrArg Subtype.val e
    subst j'
    cases a h k
    rfl
  · rintro ⟨j, i, h⟩
    exact ⟨⟨i, j, h⟩, rfl⟩

variable [Finite ι]

/-- `OperationFamily` applied to notes. Raw and act definitions compute. -/
def useOperations (z : OperationFamily b c) (w : ∀ i, Operation d (b i)) (a : DisjointUses w) :
    Operation d c :=
  ⟨usedUnion w, z.subst _ (rear_splitter w a) (fun i => (w i).operationFamily)⟩

lemma used_useOperations (z : OperationFamily b c) (w : ∀ i, Operation d (b i))
    (a : DisjointUses w) :
    (z.useOperations w a).used = {j | ∃ i, j ∈ (w i).used} := rfl

lemma leg_useOperations (z : OperationFamily b c) (w : ∀ i, Operation d (b i)) (a : DisjointUses w)
    (p : P)
    (i : ι) {j : κ} (h : j ∈ (w i).used) :
    (z.useOperations w a).leg p ⟨i, h⟩ = ((w i).leg p h).seq (z.leg p i) :=
  z.leg_subst _ (rear_splitter w a) _ p i ⟨j, h⟩

end OperationFamily

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function
universe u v

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U} {P Q : Topology.Prism}
variable {ι κ μ : Type} {b : ι → Color T P} {c : Color T P} {d : κ → Color T P} {d' : μ → Color T P}

lemma disjointUses_var (b : ι → Color T P) : DisjointUses (Operation.var b) := by
  intro i i' j h h'
  exact (mem_singleton_iff.mp h).symm.trans (mem_singleton_iff.mp h')

lemma DisjointUses.pre {w : ∀ i, Operation d (b i)} (a : DisjointUses w) {r : μ → ι}
    (hr : Injective r) :
    DisjointUses (fun i => w (r i)) :=
  fun _ _ _ h k => hr (a h k)

namespace Operation

variable [Finite ι] (z : Operation b c)

def part (w : ∀ i : z.used, Operation d (b i)) (a : DisjointUses w) : Operation d c :=
  z.operationFamily.useOperations w a

def sub (w : ∀ i, Operation d (b i)) (a : DisjointUses w) : Operation d c :=
  z.part (fun i => w i) (a.pre Subtype.val_injective)

lemma used_part (w : ∀ i : z.used, Operation d (b i)) (a : DisjointUses w) :
    (z.part w a).used = {j | ∃ i, j ∈ (w i).used} := rfl

lemma used_sub (w : ∀ i, Operation d (b i)) (a : DisjointUses w) :
    (z.sub w a).used = {j | ∃ i ∈ z.used, j ∈ (w i).used} := by
  ext; simp [sub, used_part]

lemma leg_part (w : ∀ i : z.used, Operation d (b i)) (a : DisjointUses w) (p : P) (i : z.used)
    {j : κ} (h : j ∈ (w i).used) :
    (z.part w a).leg p ⟨i, h⟩ = ((w i).leg p h).seq (z.leg p i.prop) :=
  z.operationFamily.leg_useOperations w a p i h

lemma leg_sub (w : ∀ i, Operation d (b i)) (a : DisjointUses w) (p : P) {i : ι} (hi : i ∈ z.used)
    {j : κ} (hj : j ∈ (w i).used) :
    (z.sub w a).leg p ⟨⟨i, hi⟩, hj⟩ = ((w i).leg p hj).seq (z.leg p hi) :=
  z.leg_part _ _ p ⟨i, hi⟩ hj

lemma var_part (i : ι) (w : ∀ j : (var b i).used, Operation d (b j)) (a : DisjointUses w) :
    (var b i).part w a = w ⟨i, rfl⟩ := by
  let s : (var b i).used := ⟨i, rfl⟩
  apply ext
  · ext j
    refine ⟨?_, fun h => ⟨s, h⟩⟩
    rintro ⟨k, h⟩
    have : k = s := Subtype.ext k.prop
    subst k; exact h
  · intro p _ _ e
    exact congrArg ((w s).op p).insertRaw (funext fun j => e j _ _)
  · intro p _ _ e
    exact congrArg ((w s).op p).insert (funext fun j => e j _ _)
  · intro p j _ hj
    exact ((var b i).leg_part w a p s hj).trans (Leg.seq_id _)

lemma var_sub (i : ι) (w : ∀ i, Operation d (b i)) (a : DisjointUses w) :
    (var b i).sub w a = w i :=
  var_part _ _ _

lemma sub_var : z.sub (var b) (disjointUses_var b) = z := by
  apply ext
  · rw [used_sub]
    ext j
    change (∃ i ∈ z.used, j = i) ↔ _
    simp
  · intro p _ _ e
    exact congrArg (z.op p).insertRaw (funext fun i => e i _ _)
  · intro p _ _ e
    exact congrArg (z.op p).insert (funext fun i => e i _ _)
  · intro p i _ hi
    exact (z.leg_sub _ _ p hi rfl).trans (Leg.id_seq _)

private abbrev reach (w : ∀ i : z.used, Operation d (b i)) (a : DisjointUses w)
    (i : z.used) : (w i).used → (z.part w a).used :=
  fun j => ⟨j, i, j.prop⟩

section assoc
variable [Finite κ] (w : ∀ i : z.used, Operation d (b i)) (a : DisjointUses w)
  (v : ∀ j : (z.part w a).used, Operation d' (d j)) (a' : DisjointUses v)

private abbrev substAt (i : z.used) : Operation d' (b i) :=
  (w i).part (fun j => v (reach z w a i j))
    (a'.pre (r := reach z w a i) (fun _ _ e => Subtype.ext
      (congrArg (Subtype.val (p := (z.part w a).used)) e)))

private lemma disjointUses_substAt : DisjointUses (z.substAt w a v a') := by
  rintro i i' k ⟨⟨j, hj⟩, hk⟩ ⟨⟨j', hj'⟩, hk'⟩
  have : j = j' := congrArg Subtype.val (a' hk hk')
  subst j'
  exact a hj hj'

private lemma part_assoc : (z.part w a).part v a' =
    z.part (z.substAt w a v a') (z.disjointUses_substAt w a v a') := by
  apply ext
  · ext k
    constructor
    · rintro ⟨⟨j, i, hj⟩, hk⟩
      exact ⟨i, ⟨j, hj⟩, hk⟩
    · rintro ⟨i, j, hk⟩
      exact ⟨_, hk⟩
  · intro p _ _ e
    exact congrArg (z.op p).insertRaw (funext fun i =>
      congrArg ((w i).op p).insertRaw (funext fun j =>
      congrArg ((v _).op p).insertRaw (funext fun k => e k _ _)))
  · intro p _ _ e
    exact congrArg (z.op p).insert (funext fun i =>
      congrArg ((w i).op p).insert (funext fun j =>
      congrArg ((v _).op p).insert (funext fun k => e k _ _)))
  · rintro p k _ ⟨i, j, hk⟩
    let d := z.substAt w a v a'
    rw [leg_part _ v _ p (reach z w a i j) hk, leg_part z w _ p i j.prop,
      leg_part z d _ p i ⟨j, hk⟩]
    unfold d substAt
    rw [leg_part _ _ _ p j hk, Leg.assoc]

private lemma part_assoc_cancel (w' : ∀ i : z.used, Operation d' (b i)) (a'' : DisjointUses w')
    (e : ∀ i, z.substAt w a v a' i = w' i) :
    (z.part w a).part v a' = z.part w' a'' := by
  cases funext e
  exact part_assoc ..

end assoc

lemma sub_sub [Finite κ] (w : ∀ i, Operation d (b i)) (a : DisjointUses w)
    (v : ∀ j, Operation d' (d j)) (a' : DisjointUses v) (a'') :
    (z.sub w a).sub v a' = z.sub (fun i => (w i).sub v a') a'' :=
  part_assoc ..

lemma pull_sub (w : ∀ i, Operation d (b i)) (a : DisjointUses w) (r : Q ⟶ P) :
    (z.sub w a).pull r = (z.pull r).sub (fun i => (w i).pull r) a := by
  refine ext rfl ?_ ?_ ?_
  · intro _ x y e
    have : x = y := funext fun i => e i i.prop i.prop
    subst y
    rfl
  · intro _ x y e
    have : x = y := funext fun i => e i i.prop i.prop
    subst y
    rfl
  · rintro p j h ⟨⟨i, hi⟩, hj⟩
    exact (z.leg_sub w a (r p) hi hj).trans
      ((z.pull r).leg_sub (fun i => (w i).pull r) a p hi hj).symm

omit [Finite ι] in
lemma pull_var (b : ι → Color T P) (i : ι) (r : Q ⟶ P) :
    (var b i).pull r = var (fun i => (b i).pull r) i := by
  refine ext rfl (fun p _ _ e => e i rfl rfl) (fun p _ _ e => e i rfl rfl) ?_
  intro p j _ h
  cases (mem_singleton_iff.mp h)
  rfl

variable (b) (r : κ → ι) (hr : Injective r)

private def inv (i : ι) (p : i ∈ range r) : Operation (fun j => b (r j)) (b i) :=
  p.choose_spec ▸ var (fun j => b (r j)) p.choose

omit [Finite ι] in
include hr in
private theorem inv_eq (j : κ) :
    inv b r (r j) ⟨j, rfl⟩ = var (fun j => b (r j)) j := by
  have e (k : κ) (e : r k = r j) :
      (e ▸ var (fun j => b (r j)) k : Operation _ (b (r j))) = var (fun j => b (r j)) j := by
    cases hr e
    rfl
  exact e _ _

variable {b}

omit [Finite ι] in
include hr in
private theorem disjointUses_inv (h : z.used ⊆ range r) :
    DisjointUses (fun i : z.used => inv b r i (h i.prop)) := by
  rintro ⟨i, hi⟩ ⟨i', hi'⟩ j
  obtain ⟨k, rfl⟩ := h hi
  obtain ⟨l, rfl⟩ := h hi'
  simp only [inv_eq b r hr]
  intro p q
  cases disjointUses_var (fun j => b (r j)) p q
  rfl

/-- Pull term back along injection containing all used slots. -/
def unshift (h : z.used ⊆ range r) : Operation (fun j => b (r j)) c :=
  z.part _ (z.disjointUses_inv r hr h)

variable [Finite κ] (y : Operation (fun j => b (r j)) c)

def shift (b : ι → Color T P) (r : κ → ι) (hr : Injective r)
    (y : Operation (fun j => b (r j)) c) : Operation b c :=
  y.sub _ ((disjointUses_var b).pre hr)

theorem shift_unshift (h : z.used ⊆ range r) :
    (z.unshift r hr h).shift b r hr = z := by
  unfold unshift shift sub
  refine Eq.trans ?_ z.sub_var
  unfold sub
  apply part_assoc_cancel
  rintro ⟨i, hi⟩
  obtain ⟨j, rfl⟩ := h hi
  change (inv b r (r j) _).sub _ ((disjointUses_var b).pre hr) = var b _
  rw [inv_eq b r hr, var_sub]

theorem unshift_shift (h) :
    (y.shift b r hr).unshift r hr h = y := by
  unfold unshift shift sub
  refine Eq.trans ?_ y.sub_var
  unfold sub
  apply part_assoc_cancel
  intro j
  unfold substAt
  rw [var_part]
  exact inv_eq b r hr _

omit [Finite ι] in
lemma used_shift : (y.shift b r hr).used = r '' y.used := by
  ext; simp [shift, used_sub, var, eq_comm]

lemma focus (h : z.used ⊆ range r) :
    ∃! y, shift b r hr y = z := by
  refine ⟨z.unshift r hr h, z.shift_unshift r hr h, ?_⟩
  rintro y (e : shift _ _ _ y = z)
  subst z
  exact (y.unshift_shift r hr h).symm

end Operation

namespace OperationFamily
variable [Finite ι] (d) (r : ι → κ) (hr : Injective r) (w : OperationFamily (fun i => d (r i)) c)

def operation : Operation d c :=
  w.useOperations _ ((disjointUses_var d).pre hr)

lemma used_operation :
    (w.operation d r hr).used = range r := by
  ext; simp [operation, used_useOperations, Operation.var, eq_comm]

lemma leg_operation (p : P) (i : ι) :
    (w.operation d r hr).leg p ⟨i, rfl⟩ = w.leg p i := by
  unfold operation
  rw [leg_useOperations _ _ _ _ i rfl]
  exact Leg.id_seq _

end OperationFamily

end

end OAI.Geometry.Skein.SpatialAlgebra
