import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope

/-!
Unary operations over a prism act on individual colors and commute with changes of decoration.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function
universe u

variable {h : PhaseMode} {U : Signatures h} {T T' T'' : Decorations U} {P : Topology.Prism}
variable {ι κ : Type} {b : ι → Color T P} {c : Color T P} {d : κ → Color T P}
open OAI.CategoryTheory.DG Opposite Index

structure DecorationMap (T T' : Decorations U) where
  mapTag {i j} : Emb U i j → T.Tag → T'.Tag
  map_admissible {P : Topology.Prism} {i j} {e : P → Emb U i j} {x} :
    T.Ok e x → T'.Ok e (fun p => mapTag (e p) (x p))
  one (i : U.index) :
    mapTag (i := i) (j := i) (.refl _) T.one = T'.one
  mapComposition {P : Topology.Prism} {i j k} {e : P → Emb U i j} {f : P → Emb U j k} {x y} :
    T.Ok e x → T.Ok f y → ∀ p,
      mapTag (i := i) (j := k) ((e p).comp (f p)) (T.composeTags (e p) (x p) (y p)) =
        T'.composeTags (e p) (mapTag (e p) (x p)) (mapTag (f p) (y p))

def forgetDecoration (T : Decorations U) : DecorationMap T (plain U) where
  mapTag _ _ := ()
  map_admissible _ := trivial
  one _ := rfl
  mapComposition _ _ _ := rfl

namespace DecorationMap

def id (T : Decorations U) : DecorationMap T T where
  mapTag _ x := x
  map_admissible a := a
  one _ := rfl
  mapComposition _ _ _ := rfl

variable (r : DecorationMap T T')

def seq (s : DecorationMap T' T'') : DecorationMap T T'' where
  mapTag e x := s.mapTag e (r.mapTag e x)
  map_admissible a := s.map_admissible (r.map_admissible a)
  one i := by rw [r.one, s.one]
  mapComposition a b p := by rw [r.mapComposition a b, s.mapComposition (r.map_admissible a) (r.map_admissible b)]

def colorEquiv (T T' : Decorations U) (P : Topology.Prism) : Color T P ≃ Color T' P where
  toFun x := ⟨x.i, x.signature, x.allowed, x.pp⟩
  invFun x := ⟨x.i, x.signature, x.allowed, x.pp⟩
  left_inv _ := rfl
  right_inv _ := rfl

def color (_ : DecorationMap T T') := colorEquiv T T' P

def objectFamily : ObjectFamily c ≃ ObjectFamily (r.color c) where
  toFun n := ⟨n.get, n.pp⟩
  invFun n := ⟨n.get, n.pp⟩
  left_inv _ := rfl
  right_inv _ := rfl

def operationFamily (z : OperationFamily b c) : OperationFamily (r.color ∘ b) (r.color c) where
  op := z.op
  pp := z.pp
  tag i p := r.mapTag (i := (b i).i) (j := c.i) ((z.op p).placements i) (z.tag i p)
  admissible i := r.map_admissible (z.admissible i)

def operation (z : Operation b c) : Operation (r.color ∘ b) (r.color c) :=
  ⟨_, r.operationFamily z.operationFamily⟩

lemma var (b : ι → Color T P) (i : ι) :
    r.operation (Operation.var b i) = Operation.var (r.color ∘ b) i := by
  unfold operation Operation.var
  congr 1
  refine OperationFamily.ext (fun _ => rfl) ?_
  funext ⟨j, hj⟩ p
  obtain rfl : j = i := hj
  exact r.one _

def leg {i j} (l : Leg T i j) : Leg T' i j :=
  ⟨l.embedding, l.gauge, r.mapTag l.embedding l.tag⟩

lemma sub [Finite ι] (z : Operation b c) (w : ∀ i, Operation d (b i)) (a : DisjointUses w) :
    r.operation (z.sub w a) = (r.operation z).sub (fun i => r.operation (w i)) a := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p x y e
    have k : x = y := funext fun i => e _ _ _
    subst y; rfl
  · intro p x y e
    have k : x = y := funext fun i => e _ _ _
    subst y; rfl
  · rintro p j _ ⟨⟨i, hi⟩, hj⟩
    refine (congrArg r.leg (z.leg_sub w a p hi hj)).trans (Eq.trans ?_
      ((r.operation z).leg_sub (fun i => r.operation (w i)) a p hi hj).symm)
    exact Leg.ext rfl rfl (r.mapComposition ((w i).operationFamily.admissible ⟨_, hj⟩)
        (z.operationFamily.admissible ⟨_, hi⟩) p)

def syntaxMap : SyntaxMap T T' where
  send _ := r.color
  map _ := {
    term := r.operation
    support _ := rfl
    variable_eq _ _ := r.var ..
    substitution z w a _ := r.sub z w a
  }
  nat _ := rfl

def change : Index T ⥤ Index T' := r.syntaxMap.totalMap

lemma tight : PreservesSlots r.change := r.syntaxMap.strictOnSlots.preservesSlots

lemma change_id : (id T).change = 𝟭 _ := rfl

lemma change_seq (s : DecorationMap T' T'') :
    (r.seq s).change = r.change ⋙ s.change := rfl

def objectEquiv (T T' : Decorations U) : Index T ≃ Index T' where
  toFun x := ⟨_, x.fiber.post (colorEquiv T T' _)⟩
  invFun x := ⟨_, x.fiber.post (colorEquiv T' T _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma obj_bij : Bijective r.change.obj := (objectEquiv _ _).bijective

variable {x y : Index T}

def objectTuple : ObjectTuple x ≃ ObjectTuple (r.change.obj x) where
  toFun n i := r.objectFamily (n i)
  invFun n i := (r.objectFamily (c := x.colors i)).symm (n i)
  left_inv _ := rfl
  right_inv _ := rfl

lemma actOnObjects (f : x ⟶ y) (n : ObjectTuple x) :
    SpatialAlgebra.actOnObjects (r.change.map f) (r.objectTuple n) = r.objectTuple
      (SpatialAlgebra.actOnObjects f n) := rfl

lemma step (s : P ⟶ x.cell) :
    r.change.map (x.step s) = (r.change.obj x).step s :=
  Index.ext rfl fun i => r.var _ i

end DecorationMap

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function OAI.CategoryTheory.DG Index
universe u v

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c d : Color T P}
variable {ι κ : Type} {u : ι → Color T P}

lemma OperationFamily.ext' {w z : OperationFamily u c}
    (leg : ∀ p i, w.leg p i = z.leg p i)
    (raw : ∀ p a, (w.op p).insertRaw a = (z.op p).insertRaw a)
    (act : ∀ p a, (w.op p).insert a = (z.op p).insert a) : w = z := by
  refine OperationFamily.ext (fun p => Insertion.ext ?_ ?_ (funext (raw p)) (funext (act p))) ?_
  · exact fun i => congrArg Manifold.Collars.OrientedEmbedding.f (congrArg Leg.embedding (leg p i))
  · exact funext fun i => congrArg Leg.gauge (leg p i)
  · exact funext fun i => funext fun p => congrArg Leg.tag (leg p i)

/-- A unary placement over a prism. -/
abbrev Unary (a b : Color T P) :=
  OperationFamily (fun _ : Unit => a) b

namespace Unary

def id (a : Color T P) : Unary a a := OperationFamily.unit _ ()

lemma splitter : InputPartition (fun _ _ : Unit => ()) :=
  ⟨by rintro ⟨⟩ ⟨⟩ _; rfl, fun _ => ⟨⟨(), ()⟩, rfl⟩⟩

def seq (f : Unary a b) (g : Unary b c) : Unary a c :=
  g.subst _ splitter (fun _ => f)

abbrev legAt (f : Unary a b) (p : P) : Leg T a.i b.i := f.leg p ()

abbrev embedding (f : Unary a b) (p : P) : Emb U a.i b.i := (f.op p).placements ()

lemma ext {f g : Unary a b}
    (leg : ∀ p, f.legAt p = g.legAt p)
    (raw : ∀ p x, (f.op p).insertRaw x = (g.op p).insertRaw x)
    (act : ∀ p x, (f.op p).insert x = (g.op p).insert x) : f = g :=
  OperationFamily.ext' (fun p _ => leg p) raw act

lemma legAt_id (a : Color T P) (p : P) : (id a).legAt p = .id T _ := rfl

lemma legAt_seq (f : Unary a b) (g : Unary b c) (p : P) :
    (f.seq g).legAt p = (f.legAt p).seq (g.legAt p) := by
  exact g.leg_subst (fun _ => a) splitter (fun _ => f) p () ()

lemma embedding_seq (f : Unary a b) (g : Unary b c) (p : P) :
    (f.seq g).embedding p = (f.embedding p).comp (g.embedding p) :=
  congrArg Leg.embedding (legAt_seq ..)

lemma id_seq (f : Unary a b) : (id a).seq f = f :=
  Unary.ext (fun _ => by rw [legAt_seq, legAt_id, Leg.id_seq]) (fun _ _ => rfl) (fun _ _ => rfl)

lemma seq_id (f : Unary a b) : f.seq (id b) = f :=
  Unary.ext (fun _ => by rw [legAt_seq, legAt_id, Leg.seq_id]) (fun _ _ => rfl) (fun _ _ => rfl)

lemma assoc (f : Unary a b) (g : Unary b c) (h' : Unary c d) :
    (f.seq g).seq h' = f.seq (g.seq h') :=
  Unary.ext (fun _ => by simp only [legAt_seq, Leg.assoc]) (fun _ _ => rfl) (fun _ _ => rfl)

def pull (f : Unary a b) (r : Q ⟶ P) : Unary (a.pull r) (b.pull r) :=
  OperationFamily.pull f r

lemma pull_id (a : Color T P) (r : Q ⟶ P) : (id a).pull r = id _ :=
  Unary.ext (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def apply (f : Unary a b) (n : ObjectFamily a) : ObjectFamily b := f.evaluate (fun _ => n)

lemma apply_id (n : ObjectFamily a) : (id a).apply n = n := rfl

lemma apply_seq (f : Unary a b) (g : Unary b c) (n : ObjectFamily a) :
    (f.seq g).apply n = g.apply (f.apply n) := rfl

def atInput (u : ι → Color T P) (i : ι) (f : Unary (u i) b) : Operation u b :=
  f.operation _ (fun _ => i) (injective_of_subsingleton _)

lemma mem_atInput (i : ι) (f : Unary (u i) b) : i ∈ (f.atInput u i).used := ⟨(), rfl⟩

lemma used_atInput (i : ι) (f : Unary (u i) b) : (f.atInput u i).used = {i} := by
  unfold atInput; rw [OperationFamily.used_operation, range_const]

lemma leg_atInput (i : ι) (f : Unary (u i) b) (p : P) :
    (f.atInput u i).leg p (mem_atInput i f) = f.legAt p :=
  f.leg_operation u (fun _ => i) _ p ()

lemma atInput_id (u : ι → Color T P) (i : ι) : (id (u i)).atInput u i = Operation.var u i := by
  refine Operation.ext (used_atInput ..) (fun _ _ _ e => e i (mem_atInput ..) rfl)
    (fun _ _ _ e => e i (mem_atInput ..) rfl) ?_
  intro p j _ e
  cases mem_singleton_iff.mp e
  exact leg_atInput ..

lemma pull_atInput (i : ι) (f : Unary (u i) b) (r : Q ⟶ P) :
    (f.atInput u i).pull r = (f.pull r).atInput (fun j => (u j).pull r) i := by
  refine Operation.ext ((used_atInput i f).trans (used_atInput ..).symm) ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg (f.op (r p)).insertRaw (funext fun _ => e i (mem_atInput i f) (mem_atInput ..))
  · intro p _ _ e
    exact congrArg (f.op (r p)).insert (funext fun _ => e i (mem_atInput i f) (mem_atInput ..))
  · intro p j _ h
    have ji : j = i := by rwa [used_atInput,mem_singleton_iff] at h
    subst j
    rw [leg_atInput i (u := fun j => (u j).pull r)]
    exact leg_atInput i f (r p)

def post (g : Unary a b) (w : Operation u a) : Operation u b :=
  OperationFamily.useOperations g (fun _ => w) (fun {_ _ _} _ _ => rfl)

lemma used_post (g : Unary a b) (w : Operation u a) :
    (g.post w).used = w.used := by
  unfold post; ext; simp [OperationFamily.used_useOperations]

lemma leg_post (g : Unary a b) (w : Operation u a) (p : P) {i : ι} (hi : i ∈ w.used) :
    (g.post w).leg p ⟨(), hi⟩ = (w.leg p hi).seq (g.legAt p) :=
  OperationFamily.leg_useOperations g (fun _ => w) _ p () hi

lemma post_atInput (i : ι) (f : Unary (u i) a) (g : Unary a b) :
    g.post (f.atInput u i) = (f.seq g).atInput u i := by
  refine Operation.ext (by rw [used_post, used_atInput, used_atInput]) ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg ((f.seq g).op p).insertRaw (funext fun _ => e i ⟨(), mem_atInput ..⟩
        (mem_atInput ..))
  · intro p _ _ e
    exact congrArg ((f.seq g).op p).insert (funext fun _ => e i ⟨(), mem_atInput ..⟩
        (mem_atInput ..))
  · intro p j _ h
    cases (show j = i by simpa [used_atInput] using h)
    rw [leg_post _ _ _ (mem_atInput ..), leg_atInput, leg_atInput, legAt_seq]

lemma sub_atInput [Finite ι] {v : κ → Color T P} (i : ι) (g : Unary (u i) b)
    (w : ∀ i, Operation v (u i)) (hw : DisjointUses w) :
    (g.atInput u i).sub w hw = g.post (w i) := by
  refine Operation.ext (by ext; simp [Operation.used_sub, used_atInput, used_post]) ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg (g.op p).insertRaw (funext fun _ =>
      congrArg ((w i).op p).insertRaw (funext fun j =>
        e j ⟨⟨_, mem_atInput ..⟩, j.prop⟩ ⟨(), j.prop⟩))
  · intro p _ _ e
    exact congrArg (g.op p).insert (funext fun _ =>
      congrArg ((w i).op p).insert (funext fun j =>
        e j ⟨⟨_, mem_atInput ..⟩, j.prop⟩ ⟨(), j.prop⟩))
  · rintro p j _ ⟨_, hj⟩
    rw [leg_post _ _ _ hj, Operation.leg_sub _ _ _ _ (mem_atInput ..) hj, leg_atInput]

end Unary

namespace Index

variable {x : Index T}

abbrev recolor (x : Index T) (v : x.Pos → Color T x.cell) : Index T :=
  atCell ⟨_, v⟩

variable {v w : x.Pos → Color T x.cell} (f : ∀ i, Unary (x.colors i) (v i))

lemma unary_disjointUses :
    DisjointUses (fun i => (f i).atInput x.colors i) := by
  simp [DisjointUses, Unary.used_atInput]

def unaryTuple : x ⟶ x.recolor v :=
  event (𝟙 _) _ (unary_disjointUses f)

lemma active_unaryTuple : Active (unaryTuple f) :=
  (active_iff _).mpr fun i => ⟨i, Unary.mem_atInput ..⟩

lemma unaryTuple_id (x : Index T) :
    unaryTuple (x := x) (fun i => Unary.id (x.colors i)) = 𝟙 _ :=
  Index.ext rfl fun i => Unary.atInput_id x.colors i

lemma unaryTuple_seq (g : ∀ i, Unary (v i) (w i)) :
    unaryTuple (x := x) (fun i => (f i).seq (g i)) =
      unaryTuple f ≫ unaryTuple (x := x.recolor v) g :=
  Index.ext rfl fun i =>
    (Unary.post_atInput (u := x.colors) i (f i) (g i)).symm.trans ((g i).sub_atInput i _
        (unary_disjointUses f)).symm

lemma unaryTuple_step (r : P ⟶ x.cell) :
    unaryTuple f ≫ (x.recolor v).step r =
      x.step r ≫ unaryTuple (x := x.pull r) (fun i => (f i).pull r) := by
  refine Index.ext rfl ?_
  intro i
  rw [operations_comp_step, operations_step_comp]
  exact Unary.pull_atInput ..

end Index

namespace Unary

/-- Unary action as active arrow. -/
def toArrow (f : Unary a b) : singleton a ⟶ singleton b :=
  unaryTuple (x := singleton a) (v := fun _ => b) (fun _ => f)

lemma active_toArrow (f : Unary a b) : Active f.toArrow := active_unaryTuple _

lemma toArrow_id (a : Color T P) : (id a).toArrow = 𝟙 _ := unaryTuple_id (singleton a)

lemma toArrow_seq (f : Unary a b) (g : Unary b c) :
    (f.seq g).toArrow = f.toArrow ≫ g.toArrow :=
  unaryTuple_seq (x := singleton a) (v := fun _ => b) (w := fun _ => c) (fun _ => f) (fun _ => g)

lemma toArrow_step (f : Unary a b) (r : Q ⟶ P) :
    f.toArrow ≫ (singleton b).step r = (singleton a).step r ≫ (f.pull r).toArrow :=
  unaryTuple_step (x := singleton a) (v := fun _ => b) (fun _ => f) r

end Unary

def OperationFamily.forward [Finite ι] (v : κ → Color T P) (r : ι → κ) (hr : Bijective r)
    (w : OperationFamily (fun i => v (r i)) b) : OperationFamily v b :=
  w.subst v (J := fun _ => Unit) (r := fun i _ => r i) (by
    refine ⟨?_, fun j => ?_⟩
    · rintro ⟨i, _⟩ ⟨k, _⟩ e
      cases hr.1 e; rfl
    · obtain ⟨i, rfl⟩ := hr.2 j; exact ⟨⟨i, ()⟩, rfl⟩)
    (fun i => OperationFamily.unit _ ())

lemma OperationFamily.leg_forward [Finite ι] (v : κ → Color T P) (r : ι → κ) (hr : Bijective r)
    (w : OperationFamily (fun i => v (r i)) b) (p : P) (i : ι) :
    (w.forward v r hr).leg p (r i) = w.leg p i := by
  unfold forward

  rw [OperationFamily.leg_subst _ _ _ _ _ i ()]
  exact Leg.id_seq _

/-- Normal form for notes using all inputs. -/
lemma Operation.exists_operationFamily [Finite ι] (w : Operation u b) (hw : w.used = univ) :
    ∃ f : OperationFamily u b, f.operation u id injective_id = w := by
  have bi : Bijective (Subtype.val : w.used → ι) :=
    ⟨Subtype.val_injective, fun i => ⟨⟨i, hw ▸ mem_univ _⟩, rfl⟩⟩
  refine ⟨w.operationFamily.forward u Subtype.val bi, Operation.ext
      (by rw [OperationFamily.used_operation, range_id, hw])
    ?_ ?_ ?_⟩
  · intro p _ _ e
    exact congrArg (w.op p).insertRaw (funext fun i => e i ⟨i, rfl⟩ i.prop)
  · intro p _ _ e
    exact congrArg (w.op p).insert (funext fun i => e i ⟨i, rfl⟩ i.prop)
  · intro p i _ hi
    exact ((w.operationFamily.forward u _ bi).leg_operation u id _ p i).trans
      (w.operationFamily.leg_forward u _ bi p ⟨i, hi⟩)

lemma Operation.exists_unary [Finite ι] (w : Operation u b) (i : ι) (hw : w.used = {i}) :
    ∃ f : Unary (u i) b, f.atInput u i = w := by
  obtain ⟨y,rfl,_⟩ := w.focus (fun _ : Unit => i) (injective_of_subsingleton _)
    (by rw [range_const, hw])
  rw [Operation.used_shift] at hw
  have all : y.used = univ := by
    have : i ∈ (fun _ : Unit => i) '' y.used := by rw [hw]; exact mem_singleton _
    obtain ⟨_, k, _⟩ := this
    exact eq_univ_of_forall (fun _ => k)
  obtain ⟨f, e⟩ := y.exists_operationFamily all
  change Unary.atInput (fun _ => u i) () f = y at e
  subst y
  refine ⟨f, ?_⟩
  unfold shift
  rw [Unary.sub_atInput, ← Unary.atInput_id, Unary.post_atInput, Unary.id_seq]

lemma Operation.leg_congr {z w : Operation u b} (e : z = w) (p : P) {i : ι}
    (hi : i ∈ z.used) (ki : i ∈ w.used) :
    z.leg p hi = w.leg p ki := by cases e; rfl

lemma Operation.raw_congr {z w : Operation u b} (e : z = w) (p : P) {x y}
    (xy : ∀ i h k, x ⟨i, h⟩ = y ⟨i, k⟩) :
    (z.op p).insertRaw x = (w.op p).insertRaw y := by
  cases e; exact congrArg _ (funext fun i => xy i _ _)

lemma Operation.act_congr {z w : Operation u b} (e : z = w) (p : P) {x y}
    (xy : ∀ i h k, x ⟨i, h⟩ = y ⟨i, k⟩) :
    (z.op p).insert x = (w.op p).insert y := by
  cases e; exact congrArg _ (funext fun i => xy i _ _)

lemma OperationFamily.operation_injective [Finite ι] (u : ι → Color T P) (b : Color T P) :
    Injective (fun f : OperationFamily u b => f.operation u id injective_id) := by
  intro f g e
  refine OperationFamily.ext' ?_ ?_ ?_
  · intro p i
    rw [← f.leg_operation u id injective_id p i, ← g.leg_operation u id injective_id p i]
    exact Operation.leg_congr e _ _ _
  · intro p x
    exact Operation.raw_congr e p (x := fun i => x i) (y := fun i => x i) (by intros; rfl)
  · intro p x
    exact Operation.act_congr e p (x := fun i => x i) (y := fun i => x i) (by intros; rfl)

lemma Unary.atInput_injective [Finite ι] (u : ι → Color T P) (i : ι) :
    Injective (Unary.atInput u i : Unary (u i) b → _) := by
  intro f g e
  obtain ⟨y,_,k⟩ := ((Unary.atInput u i g).focus (fun _ : Unit => i) (injective_of_subsingleton _)
    (by rw [range_const, Unary.used_atInput]))
  refine OperationFamily.operation_injective (fun _ : Unit => u i) b
    ((k (Unary.atInput _ () f) ?_).trans (k (Unary.atInput _ () g) ?_).symm)
  all_goals
    dsimp only [Operation.shift]
    rw [Unary.sub_atInput, ← Unary.atInput_id, Unary.post_atInput, Unary.id_seq]
  exact e

lemma Index.exists_unary {c : Color T Q} (f : singleton a ⟶ singleton c) (hf : Active f) :
    ∃ v : Unary (a.pull f.base.unop) c, (singleton a).step f.base.unop ≫ v.toArrow = f := by
  obtain ⟨i, h⟩ := (Index.active_iff f).mp hf 0
  have i0 : i = 0 := Subsingleton.elim ..
  subst i
  obtain ⟨v, e⟩ := Operation.exists_unary (operations f 0) 0
    (Set.ext (fun j => by have : j = 0 := Subsingleton.elim ..; simp [this, h]))
  refine ⟨v, Index.ext rfl ?_⟩
  intro j
  rw [operations_step_comp]
  have : j = 0 := Subsingleton.elim ..
  subst j; exact e

namespace DecorationMap
variable {T' : Decorations U} (r : DecorationMap T T')

def unary (f : Unary a b) : Unary (r.color a) (r.color b) := r.operationFamily f

lemma operation_atInput (i : ι) (f : Unary (u i) b) :
    r.operation (f.atInput u i) = (r.unary f).atInput (r.color ∘ u) i := by
  refine Operation.ext ((Unary.used_atInput i f).trans (Unary.used_atInput ..).symm) ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg ((r.unary f).op p).insertRaw (funext fun _ =>
      e i (Unary.mem_atInput i f) (Unary.mem_atInput ..))
  · intro p _ _ e
    exact congrArg ((r.unary f).op p).insert (funext fun _ =>
      e i (Unary.mem_atInput i f) (Unary.mem_atInput ..))
  · intro p j _ h
    cases (show j = i by simpa [Unary.used_atInput] using h)
    rw [Unary.leg_atInput]
    exact congrArg r.leg (f.leg_atInput ..)

lemma map_toArrow (f : Unary a b) : r.change.map f.toArrow = (r.unary f).toArrow :=
  Index.ext rfl fun _ => operation_atInput ..

end DecorationMap

def Unary.minus {a b : Color (allSignatures h) P} (f : Unary a b) : Unary a.minus b.minus :=
  OperationFamily.minus f

section minus
variable {u : ι → Color (allSignatures h) P} {a b : Color (allSignatures h) P}

lemma minus_atInput (i : ι) (f : Unary (u i) b) :
    Operation.minus (f.atInput u i) = f.minus.atInput (Color.minus ∘ u) i := by
  refine Operation.ext ((Unary.used_atInput i f).trans (Unary.used_atInput ..).symm) ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg (f.minus.op p).insertRaw (funext fun _ =>
      e i (Unary.mem_atInput i f) (Unary.mem_atInput ..))
  · intro p _ _ e
    exact congrArg (f.minus.op p).insert (funext fun _ =>
      e i (Unary.mem_atInput i f) (Unary.mem_atInput ..))
  · intro p j _ h
    cases (show j = i by simpa [Unary.used_atInput] using h)
    rw [Unary.leg_atInput]
    exact congrArg Leg.minus (f.leg_atInput ..)

lemma minus_toArrow (f : Unary a b) : (minus h).map f.toArrow = f.minus.toArrow :=
  Index.ext rfl fun _ => minus_atInput ..

end minus

namespace ForgetfulDomain
variable (r : ForgetfulDomain U)

def unary (f : Unary a b) : Unary (r.color a) (r.color b) := r.operationFamily f

lemma operation_atInput (i : ι) (f : Unary (u i) b) :
    r.operation (f.atInput u i) = (r.unary f).atInput (r.color ∘ u) i := by
  refine Operation.ext ((Unary.used_atInput i f).trans (Unary.used_atInput ..).symm) ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg ((r.unary f).op p).insertRaw (funext fun _ =>
      e i (Unary.mem_atInput i f) (Unary.mem_atInput ..))
  · intro p _ _ e
    apply DecoratedTangle.unphased_ext
    rw [Insertion.underlying_insert, Insertion.underlying_insert]
    exact congrArg ((r.unary f).op p).insertRaw (funext fun _ =>
      congrArg DecoratedTangle.tangle (e i (Unary.mem_atInput i f) (Unary.mem_atInput ..)))
  · intro p j _ h
    cases (show j = i by simpa [Unary.used_atInput] using h)
    rw [Unary.leg_atInput]
    exact congrArg r.leg (f.leg_atInput ..)

lemma map_toArrow (f : Unary a b) : (r.syntaxMap T).totalMap.map f.toArrow = (r.unary f).toArrow :=
  Index.ext rfl fun _ => operation_atInput ..

end ForgetfulDomain

lemma step_minus {x : Index (allSignatures h)} (r : P ⟶ x.cell) :
    (minus h).map (x.step r) = ((minus h).obj x).step r :=
  Index.ext rfl fun i => Operation.minus_var _ i

lemma ForgetfulDomain.map_step (s : ForgetfulDomain U) {x : Index T} (r : P ⟶ x.cell) :
    (s.syntaxMap T).totalMap.map (x.step r) = Index.step ((s.syntaxMap T).totalMap.obj x) r :=
  Index.ext rfl fun i => s.var _ i

end

end OAI.Geometry.Skein.SpatialAlgebra
