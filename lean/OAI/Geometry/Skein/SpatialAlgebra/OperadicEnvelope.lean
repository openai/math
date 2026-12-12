import OAI.CategoryTheory.DG.IndexedSubstitution
import OAI.Geometry.Skein.SpatialAlgebra.Operations

/-!
Prism families of spatial operations form an operadic envelope. The realizable box colors include
into the full color system.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function
universe u v

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U} {P Q : Topology.Prism}
variable {ι κ μ : Type} {b : ι → Color T P} {c : Color T P} {d : κ → Color T P} {d' : μ → Color T P}
open OAI.CategoryTheory.DG Opposite

instance : SubstitutionSystem.{0} (Color T P) where
  Term x := Operation x.color
  used := Operation.used
  var x := Operation.var x.color
  sub := Operation.sub
  used_var _ _ := rfl
  used_sub := Operation.used_sub
  var_sub := Operation.var_sub
  sub_vars z _ := Operation.sub_var z
  sub_sub t := Operation.sub_sub t
  restrictSupport _ {_} r hr _ t ht _ := Operation.focus t r hr ht

abbrev ColorsOverPrism (T : Decorations U) : Topology.Prismᵒᵖ → Type _ := fun J => Color T J.unop

instance : IndexedSubstitution (ColorsOverPrism T) where
  carry f c := c.pull f.unop
  rename f := {
    term t := Operation.pull t f.unop
    support _ := rfl
    variable_eq _ _ := Operation.pull_var ..
    substitution t w a _ := Operation.pull_sub t w a _
  }
  id_act _ := rfl
  comp_act _ _ := rfl

abbrev Index (T : Decorations U) := TotalContext (ColorsOverPrism T)

namespace Index
variable {x y z : Index T}

/-- Convenient object constructor at a prism. -/
abbrev atCell {P : Topology.Prism} (a : TermContext (Color T P)) : Index T := ⟨op P, a⟩

abbrev Pos (x : Index T) := x.fiber.Pos

abbrev cell (x : Index T) := x.base.unop

abbrev colors (x : Index T) : x.Pos → Color T x.cell := x.fiber.color

/-- Object pullback. -/
abbrev pull (x : Index T) (r : P ⟶ x.cell) : Index T :=
  atCell (x.fiber.post (fun c => Color.pull c r))

/-- Arrow constructor. -/
def event (r : y.cell ⟶ x.cell)
    (w : ∀ i, Operation (x.pull r).colors (y.colors i)) (a : DisjointUses w) :
    x ⟶ y :=
  ⟨r.op, w, a⟩

abbrev operations (f : x ⟶ y) (i : y.Pos) : Operation (x.pull f.base.unop).colors (y.colors i) :=
  f.fiber.term i

lemma disjointUses (f : x ⟶ y) : DisjointUses (operations f) := f.fiber.apart

lemma operations_comp (f : x ⟶ y) (g : y ⟶ z) (i : z.Pos) :
    operations (f ≫ g) i = (operations g i).sub (fun j => (operations f j).pull g.base.unop)
      (disjointUses f) := rfl

lemma routes (f : x ⟶ y) (i : x.Pos) (j : y.Pos) :
    slotMap f i = some j ↔ i ∈ (operations f j).used :=
  TermContext.slotMap_some_iff f.fiber i j

lemma active_iff (f : x ⟶ y) : Active f ↔ ∀ i, ∃ j, i ∈ (operations f j).used :=
  TermContext.active_iff f.fiber

lemma ext {f g : x ⟶ y} (e : f.base = g.base)
    (k : ∀ i, (e ▸ operations f i :
      Operation (x.pull g.base.unop).colors (y.colors i)) = operations g i) : f = g := by
  cases f; cases g; cases e
  exact Grothendieck.ext rfl (by simpa using TermContext.hom_ext k)

/-- Base change arrow. -/
abbrev step (x : Index T) (r : P ⟶ x.cell) : x ⟶ x.pull r :=
  Grothendieck.lift _ r.op _

lemma active_step (x : Index T) (r : P ⟶ x.cell) :
    Active (x.step r) :=
  (active_iff _).mpr fun i => ⟨i, rfl⟩

lemma operations_comp_step (f : x ⟶ y) (r : P ⟶ y.cell) (i : y.Pos) :
    operations (f ≫ y.step r) i = (operations f i).pull r :=
  Operation.var_sub i (fun j => (operations f j).pull r) (disjointUses f)

lemma operations_step_comp (r : P ⟶ x.cell) (g : x.pull r ⟶ y) (i : y.Pos) :
    operations (x.step r ≫ g) i = operations g i := by
  have e : (fun j => (operations (x.step r) j).pull g.base.unop) = Operation.var _ :=
    funext (fun _ => Operation.pull_var ..)
  have aux (w : ∀ i, Operation _ _) (a : DisjointUses w)
      (ew : w = Operation.var ((x.pull r).pull g.base.unop).colors) :
      (operations g i).sub w a = operations g i := by
    subst w
    exact Operation.sub_var _
  rw [operations_comp]
  exact aux _ _ e

lemma step_comp (x : Index T) (r : P ⟶ x.cell) (s : Q ⟶ P) :
    x.step (s ≫ r) = x.step r ≫ (x.pull r).step s :=
  ext rfl fun i => (operations_step_comp r ((x.pull r).step s) i).symm

end Index

open Index
variable {x y z : Index T}

abbrev ObjectTuple (x : Index T) := ∀ i, ObjectFamily (x.colors i)

/-- Strict label action. -/
def actOnObjects (f : x ⟶ y) (n : ObjectTuple x) : ObjectTuple y :=
  fun i => (operations f i).evaluate (fun j => (n j).pull f.base.unop)

lemma actOnObjects_id (n : ObjectTuple x) : actOnObjects (𝟙 x) n = n := rfl

lemma actOnObjects_comp (f : x ⟶ y) (g : y ⟶ z) (n : ObjectTuple x) :
    actOnObjects (f ≫ g) n = actOnObjects g (actOnObjects f n) := rfl

def origin (T : Decorations U) : Index T :=
  ⟨op Topology.Prism.unit, TermContext.nil⟩

lemma empty_origin (T : Decorations U) : IsEmpty (Slot (origin T)) :=
  inferInstanceAs (IsEmpty (Fin 0))

def ofObjects (n : ObjectTuple x) : origin T ⟶ x :=
  event (Topology.Prism.const _ (Topology.Prism.point Topology.Prism.unit))
    (fun i => Operation.null _ (n i))
    (fun _ _ _ h _ => h.elim)

lemma active_ofObjects (n : ObjectTuple x) : Active (ofObjects n) :=
  fun e => ((empty_origin T).false e).elim

def assigned (f : origin T ⟶ x) : ObjectTuple x :=
  actOnObjects f (fun i => Fin.elim0 i)

lemma assigned_ofObjects (n : ObjectTuple x) : assigned (ofObjects n) = n := rfl

lemma ofObjects_assigned (f : origin T ⟶ x) : ofObjects (assigned f) = f := by
  rcases f with ⟨r, f⟩
  have e : r = (Topology.Prism.const x.cell (Topology.Prism.point Topology.Prism.unit)).op :=
    Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq _ _)
  subst r
  refine Index.ext rfl fun i => ?_
  let : IsEmpty (origin T).Pos := empty_origin T
  let N : ObjectTuple (origin T) := fun i => Fin.elim0 i
  exact Operation.null_evaluate (ι := (origin T).Pos) (f.term i)
    (fun j => (N j).pull (Topology.Prism.const x.cell (Topology.Prism.point Topology.Prism.unit)))

lemma ofObjects_actOnObjects (f : x ⟶ y) (n : ObjectTuple x) :
    ofObjects (actOnObjects f n) = ofObjects n ≫ f :=
  ofObjects_assigned (ofObjects n ≫ f)

def objectsEquiv (x : Index T) : ObjectTuple x ≃ (origin T ⟶ x) :=
  ⟨ofObjects, assigned, assigned_ofObjects, ofObjects_assigned⟩

lemma unique_objectTuple (e : IsEmpty (Slot x)) : Nonempty (Unique (ObjectTuple x)) := by
  let : IsEmpty x.Pos := e
  exact ⟨inferInstance⟩

namespace Index
variable {m : ℕ}

abbrev pickTo (x : Index T) (r : Fin m → x.Pos) : Index T :=
  ⟨x.base, x.fiber.pre r⟩

abbrev pick (x : Index T) (r : Fin m → x.Pos) (hr : Injective r) : x ⟶ x.pickTo r :=
  (Grothendieck.fiberInclusion _ _).map (x.fiber.pick r hr)

lemma hasField_pick (x : Index T) (r : Fin m → x.Pos) (hr : Injective r) :
    live (x.pick r hr) = range r :=
  (Grothendieck.live_fiberInclusion ..).trans (TermContext.pick_live ..)

lemma projects_pick (x : Index T) (r : Fin m → x.Pos) (hr : StrictMono r) :
    Projects (x.pick r hr.injective) := Grothendieck.Proj.mk _ (TermContext.projects_pick r hr)

@[elab_as_elim]
lemma projections {motive : ∀ (y : Index T) (f : x ⟶ y), Projects f → Prop}
    (pick : ∀ {m} (r : Fin m → x.Pos) (hr : StrictMono r),
      motive _ _ (projects_pick x r hr)) {f : x ⟶ y} (hf : Projects f) :
    motive y f hf := by
  rcases hf with ⟨_, ⟨_, hr⟩⟩
  exact pick _ hr

end Index

/-- Label sets split strictly into products. -/
lemma actOnObjects_split {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    Bijective (fun n => (actOnObjects p n, actOnObjects q n)) := by
  obtain ⟨hp, hq, e⟩ := c
  induction hp using projections with | pick r hr =>
  induction hq using projections with | pick s hs =>
  rw [hasField_pick, hasField_pick] at e
  let L := Sum.elim r s
  have cross i j : r i ≠ s j := by
    have a : s j ∈ range s := ⟨_, rfl⟩
    rw [e] at a
    exact fun h => a ⟨i, h⟩
  have bi : Bijective L := by
    constructor
    · rintro (i|i) (j|j) h
      · cases hr.injective h; rfl
      · exact (cross _ _ h).elim
      · exact (cross _ _ h.symm).elim
      · cases hs.injective h; rfl
    · intro i
      by_cases hi : i ∈ range r
      · obtain ⟨j, rfl⟩ := hi
        exact ⟨.inl j, rfl⟩
      · have hi' : i ∈ range s := by rw [e]; exact hi
        obtain ⟨j, rfl⟩ := hi'
        exact ⟨.inr j, rfl⟩
  exact ((Equiv.piCongrLeft' (fun i => ObjectFamily (x.colors i))
      (Equiv.ofBijective L bi).symm).trans (Equiv.sumPiEquivProdPi _)).bijective

abbrev singleton (c : Color T P) : Index T := atCell ⟨1, fun _ => c⟩

def ObjectFamily.singleton {c : Color T P} (n : ObjectFamily c) :
    ObjectTuple (singleton c) := fun _ => n

def projectComponent (x : Index T) (i : x.Pos) : x ⟶ singleton (x.colors i) :=
  x.pick (fun _ => i) (fun _ _ _ => Subsingleton.elim ..)

lemma projects_projectComponent (x : Index T) (i : x.Pos) :
    Projects (projectComponent x i) :=
  x.projects_pick (fun _ : Fin 1 => i) (fun a b h => ((ne_of_lt h) (Subsingleton.elim a b)).elim)

lemma hasField_projectComponent (x : Index T) (i : x.Pos) :
    live (projectComponent x i) = {i} := by
  unfold projectComponent
  rw [hasField_pick]
  exact range_const

lemma actOnObjects_projectComponent (x : Index T) (i : x.Pos) (n : ObjectTuple x) :
    actOnObjects (projectComponent x i) n = (n i).singleton := rfl

def intoSingleton (x : Index T) {c : Color T P} (r : P ⟶ x.cell)
    (w : Operation (x.pull r).colors c) : x ⟶ singleton c :=
  event r (fun _ => w) (fun (_ _ : Fin 1) _ _ _ => Subsingleton.elim ..)

lemma active_intoSingleton (x : Index T) {c : Color T P} (r : P ⟶ x.cell)
    (w : Operation (x.pull r).colors c) (hw : w.used = univ) : Active (intoSingleton x r w) :=
  (active_iff _).mpr fun i => ⟨(0 : Fin 1), show i ∈ w.used from hw ▸ mem_univ _⟩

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
open OAI.CategoryTheory.DG Opposite Index

def all (h : PhaseMode) {I : Type u} (R : I → Manifold.Collars.CollaredPiece 2) : Signatures h :=
  ⟨I, R, fun _ => univ⟩

/-- All chambers, all signatures. -/
abbrev ambient (h : PhaseMode) := all h (id : Manifold.Collars.CollaredPiece 2 → _)

abbrev allSignatures (h : PhaseMode) := plain (ambient h)

def realizableColors (h : PhaseMode) {I : Type u} (R : I → Manifold.Collars.CollaredPiece 2) :
    Signatures h :=
  ⟨I,R,fun _ => {c | Nonempty (DecoratedTangle c)}⟩

abbrev diskCylinder : Manifold.Collars.CollaredPiece 2 := Manifold.Collars.planeDisk.cylinder

abbrev diskCylinderSignatures (h : PhaseMode) := realizableColors h (fun _ : Unit => diskCylinder)

abbrev diskSignatures (h : PhaseMode) := plain (diskCylinderSignatures h)

variable {h' : PhaseMode} {V : Signatures h'}

abbrev SyntaxMap (T : Decorations U) (S : Decorations V) :=
  IndexedSubstitution.Map (ColorsOverPrism T) (ColorsOverPrism S) (𝟭 _)

section widen

structure SignatureInclusion (U : Signatures h) where
  K : Type v
  indexMap : K → U.index
  admissible (i : K) : Set (Background h (U.chamber (indexMap i)))
  ok (i : K) : admissible i ⊆ U.allow (indexMap i)

namespace SignatureInclusion
variable (s : SignatureInclusion U)

abbrev small : Signatures h :=
  ⟨s.K, U.chamber ∘ s.indexMap, s.admissible⟩

def color (c : Color (plain s.small) P) : Color (plain U) P :=
  ⟨s.indexMap c.i, c.signature, fun _ => s.ok _ (c.allowed _), c.pp⟩

variable {a : ι → Color (plain s.small) P} {u : Color (plain s.small) P}

def operation (z : Operation a u) : Operation (s.color ∘ a) (s.color u) :=
  ⟨z.used, plainOperationFamily z.op z.operationFamily.pp⟩

def widen : SyntaxMap (plain s.small) (plain U) where
  send _ := s.color
  map _ := {
    term z := s.operation z
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

def up : Index (plain s.small) ⥤ Index (plain U) := s.widen.totalMap

lemma tight : PreservesSlots s.up := s.widen.strictOnSlots.preservesSlots

def downOperation (z : Operation (s.color ∘ a) (s.color u)) : Operation a u :=
  ⟨z.used, plainOperationFamily z.op z.operationFamily.pp⟩

def ff : s.up.FullyFaithful where
  preimage f :=
    ⟨f.base, ⟨fun i => s.downOperation (operations f i), disjointUses f⟩⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end SignatureInclusion

def ambientSignatures (U : Signatures h) : SignatureInclusion (ambient h) where
  K := U.index
  indexMap := U.chamber
  admissible := U.allow
  ok _ := subset_univ _

def enter (U : Signatures h) : Index (plain U) ⥤ Index (allSignatures h) :=
  (ambientSignatures U).up

def addDiskCylinder {K : Type v} (R : K → Manifold.Collars.CollaredPiece 2) :
    SignatureInclusion (all h (Option.elim · diskCylinder R)) where
  K := Unit
  indexMap _ := none
  admissible := (diskCylinderSignatures h).allow
  ok _ := subset_univ _

end widen

section minus
variable {b : ι → Color (allSignatures h) P} {c : Color (allSignatures h) P}
  {d : κ → Color (allSignatures h) P}

/-- Reverse spatial orientation. -/
def Color.minus (c : Color (allSignatures h) P) : Color (allSignatures h) P :=
  ⟨c.chamber.neg, fun p => (c.signature p).opposite, fun _ => trivial, c.pp.opposite⟩

def ObjectFamily.minus (n : ObjectFamily c) : ObjectFamily c.minus :=
  ⟨fun p => (n.get p).opposite, n.pp.opposite⟩

def OperationFamily.minus (z : OperationFamily b c) :
    OperationFamily (fun i => (b i).minus) c.minus :=
  plainOperationFamily _ z.pp.opposite

def Operation.minus (z : Operation b c) : Operation (fun i => (b i).minus) c.minus :=
  ⟨z.used, z.operationFamily.minus⟩

lemma Operation.minus_var (b : ι → Color (allSignatures h) P) (i : ι) :
    (var b i).minus = var _ i := by
  refine Operation.ext rfl (fun _ _ _ e => e i rfl rfl) (fun _ _ _ e => e i rfl rfl) ?_
  intro p j _ k; cases (mem_singleton_iff.mp k); rfl

def Leg.minus {i j : Manifold.Collars.CollaredPiece 2} (x : Leg (allSignatures h) i j) :
    Leg (allSignatures h) i.neg j.neg :=
  ⟨x.embedding.neg, x.gauge, ()⟩

lemma Operation.minus_sub [Finite ι] (z : Operation b c) (w : ∀ i, Operation d (b i))
    (a : DisjointUses w) :
    (z.sub w a).minus = z.minus.sub (fun i => (w i).minus) a := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p x y e
    have k : x = y := funext fun i => e _ _ _
    subst y; rfl
  · intro p x y e
    have k : x = y := funext fun i => e _ _ _
    subst y; rfl
  · rintro p j _ ⟨⟨i, hi⟩, hj⟩
    exact (congrArg Leg.minus (z.leg_sub w a p hi hj)).trans
      (z.minus.leg_sub (fun i => (w i).minus) a p hi hj).symm

def negative (h : PhaseMode) : SyntaxMap (allSignatures h) (allSignatures h) where
  send _ := Color.minus
  map _ := {
    term := Operation.minus
    support _ := rfl
    variable_eq _ _ := Operation.minus_var ..
    substitution z w a _ := Operation.minus_sub z w a
  }
  nat _ := rfl

/-- Strict spatial orientation reversal. -/
def minus (h : PhaseMode) : Index (allSignatures h) ⥤ Index (allSignatures h) :=
  (negative h).totalMap

lemma tight_minus (h : PhaseMode) : PreservesSlots (minus h) :=
  (negative h).strictOnSlots.preservesSlots

end minus

structure ForgetfulDomain (U : Signatures h) where
  allow (i : U.index) : Set (Background .bare (U.chamber i))
  ok (i : U.index) : ∀ c ∈ U.allow i, (c : Background h (U.chamber i)).forget ∈ allow i

namespace ForgetfulDomain
variable (s : ForgetfulDomain U)

def erased : Signatures .bare := ⟨_, _, s.allow⟩

def color (c : Color T P) : Color (plain s.erased) P :=
  ⟨c.i, fun p => (c.signature p).forget, fun _ => s.ok _ _ (c.allowed _), c.pp.forget⟩

def objectFamily (n : ObjectFamily c) : ObjectFamily (s.color c) :=
  ⟨fun p => (n.get p).forget, n.pp.forget⟩

def operationFamily (z : OperationFamily b c) : OperationFamily (s.color ∘ b) (s.color c) :=
  plainOperationFamily _ z.pp.forget

def operation (z : Operation b c) : Operation (s.color ∘ b) (s.color c) :=
  ⟨_, s.operationFamily z.operationFamily⟩

lemma var (b : ι → Color T P) (i : ι) : s.operation (Operation.var b i) = Operation.var _ i := by
  refine Operation.ext rfl (fun _ _ _ e => e i rfl rfl) (fun _ _ _ e => ?_) ?_
  · have l := congrArg DecoratedTangle.tangle (e i rfl rfl)
    exact DecoratedTangle.unphased_ext l
  · intro p j _ k; cases (mem_singleton_iff.mp k); rfl

def leg {i j : U.index} (x : Leg T i j) : Leg (plain s.erased) i j :=
  ⟨x.embedding, 1, ()⟩

lemma leg_seq {i j k : U.index} (x : Leg T i j) (y : Leg T j k) :
    s.leg (x.seq y) = (s.leg x).seq (s.leg y) :=
  Leg.ext rfl (one_mul _).symm rfl

lemma sub [Finite ι] (z : Operation b c) (w : ∀ i, Operation d (b i)) (a : DisjointUses w) :
    s.operation (z.sub w a) = (s.operation z).sub (fun i => s.operation (w i)) a := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p x y e
    have k : x = y := funext fun i => e _ _ _
    subst y; rfl
  · intro p x y e
    have k : x = y := funext fun i => e _ _ _
    subst y
    exact DecoratedTangle.unphased_ext (by rw [Insertion.underlying_insert, Insertion.underlying_insert]; rfl)
  · rintro p j _ ⟨⟨i, hi⟩, hj⟩
    exact ((congrArg s.leg (z.leg_sub w a p hi hj)).trans (s.leg_seq ..)).trans
      ((s.operation z).leg_sub (fun i => s.operation (w i)) a p hi hj).symm

def syntaxMap (T : Decorations U) : SyntaxMap T (plain s.erased) where
  send _ := s.color
  map _ := {
    term := s.operation
    support _ := rfl
    variable_eq _ _ := s.var ..
    substitution z w a _ := s.sub z w a
  }
  nat _ := rfl

def objectTuple {x : Index T} (n : ObjectTuple x) : ObjectTuple ((s.syntaxMap T).totalMap.obj x) :=
  fun i => s.objectFamily (n i)

lemma actOnObjects {x y : Index T} (f : x ⟶ y) (n : ObjectTuple x) :
    SpatialAlgebra.actOnObjects ((s.syntaxMap T).totalMap.map f) (s.objectTuple n) =
      s.objectTuple (SpatialAlgebra.actOnObjects f n) :=
  funext fun i => ObjectFamily.ext fun p => ((operations f i).op p).forget_decoratedTangle _

def all (U : Signatures h) : ForgetfulDomain U where
  allow _ := univ
  ok _ _ _ := trivial

end ForgetfulDomain

def dim (h : PhaseMode) : Index (allSignatures h) ⥤ Index (allSignatures .bare) :=
  ((ForgetfulDomain.all _).syntaxMap _).totalMap

lemma tight_dim (h : PhaseMode) : PreservesSlots (dim h) :=
  ((ForgetfulDomain.all _).syntaxMap _).strictOnSlots.preservesSlots

lemma dim_minus (h : PhaseMode) : minus h ⋙ dim h = dim h ⋙ minus .bare :=
  rfl

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

open PhasedTangle (InputPartition)
open Function (Injective)
open Set

variable {I K S : Type} [Finite I] {u : I → Color T P} {v : K → Color T P}
  {d : S → Color T P}

namespace OperationFamily

lemma unit_useOperations [Subsingleton I] (i : I)
    (w : ∀ i, Operation v (u i)) (h : DisjointUses w) :
    (unit u i).useOperations w h = w i := by
  apply Operation.ext
  · ext k
    rw [used_useOperations]
    refine ⟨?_, fun hk => ⟨i, hk⟩⟩
    rintro ⟨j, hj⟩
    exact Subsingleton.elim j i ▸ hj
  · intro p _ _ e
    exact congrArg ((w i).op p).insertRaw (funext fun k => e k _ _)
  · intro p _ _ e
    exact congrArg ((w i).op p).insert (funext fun k => e k _ _)
  · intro p k _ hk
    exact ((unit u i).leg_useOperations w h p i hk).trans (Leg.seq_id _)

lemma operation_pull (v : K → Color T P) (r : I → K) (hr : Injective r)
    (m : OperationFamily (fun i => v (r i)) c) (s : Q ⟶ P) :
    (m.operation v r hr).pull s =
      (m.pull s).operation (fun k => (v k).pull s) r hr := by
  let d := fun k => (v k).pull s
  apply Operation.ext
  · exact (m.used_operation v r hr).trans ((m.pull s).used_operation d r hr).symm
  · intro q _ _ e
    exact congrArg (m.op (s q)).insertRaw (funext fun i => e (r i) _ _)
  · intro q _ _ e
    exact congrArg (m.op (s q)).insert (funext fun i => e (r i) _ _)
  · intro q k h h'
    obtain ⟨i, rfl⟩ := (m.used_operation v r hr).le h
    exact (m.leg_operation v r hr (s q) i).trans ((m.pull s).leg_operation d r hr q i).symm

lemma operation_sub [Finite K] (v : K → Color T P) (r : I → K) (hr : Injective r)
    (m : OperationFamily (fun i => v (r i)) c) (w : ∀ k, Operation d (v k)) (h : DisjointUses w) :
    (m.operation v r hr).sub w h = m.useOperations _ (h.pre hr) := by
  apply Operation.ext
  · rw [Operation.used_sub, used_operation, used_useOperations]
    ext; simp
  · intro p _ _ e
    exact congrArg (m.op p).insertRaw (funext fun i =>
      congrArg ((w (r i)).op p).insertRaw (funext fun j => e j _ _))
  · intro p _ _ e
    exact congrArg (m.op p).insert (funext fun i =>
      congrArg ((w (r i)).op p).insert (funext fun j => e j _ _))
  · rintro p j _ ⟨i, hj⟩
    rw [(m.operation v r hr).leg_sub w h p ⟨i, rfl⟩ hj,
      m.leg_operation v r hr p i, m.leg_useOperations _ _ p i hj]

variable [Finite K] {L : I → Type} [∀ i, Finite (L i)]
  {r : ∀ i, L i → K}

omit [Finite I] [Finite K] [∀ i, Finite (L i)] in
lemma leg_inj (hr : InputPartition r) (i : I) : Injective (r i) := by
  intro a b e
  exact eq_of_heq (Sigma.mk.inj (hr.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨i, b⟩) e)).2

variable (d : S → Color T P) (s : K → S) (hs : Injective s)
  (hr : InputPartition r) (w : ∀ i, OperationFamily (fun j => d (s (r i j))) (u i))

omit [Finite I] [Finite K] in
lemma disjointUses_leg :
    DisjointUses (fun i => (w i).operation d (fun j => s (r i j)) (hs.comp (leg_inj hr i))) := by
  intro i j k h h'
  rw [used_operation] at h h'
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, e⟩ := h'
  exact congrArg Sigma.fst (hr.1 (a₁ := ⟨i, a⟩) (a₂ := ⟨j, b⟩) (hs e.symm))

lemma subst_operation (m : OperationFamily u c) :
    (m.subst (fun k => d (s k)) hr w).operation d s hs =
      m.useOperations _ (disjointUses_leg d s hs hr w) := by
  apply Operation.ext
  · rw [used_operation, used_useOperations]
    ext j
    simp only [mem_range, mem_ofPred_eq, used_operation]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨i, a, rfl⟩ := hr.cover k
      exact ⟨i, a, rfl⟩
    · rintro ⟨i, a, rfl⟩
      exact ⟨_, rfl⟩
  · intro p _ _ e
    exact congrArg (m.op p).insertRaw (funext fun i =>
      congrArg ((w i).op p).insertRaw (funext fun a => e (s (r i a)) _ _))
  · intro p _ _ e
    exact congrArg (m.op p).insert (funext fun i =>
      congrArg ((w i).op p).insert (funext fun a => e (s (r i a)) _ _))
  · intro p j h h'
    obtain ⟨k, rfl⟩ := (used_operation ..).le h
    obtain ⟨i, a, rfl⟩ := hr.cover k
    rw [leg_operation, leg_subst, m.leg_useOperations _ (disjointUses_leg d s hs hr w) p i ⟨a, rfl⟩]
    rw [(w i).leg_operation d (fun j => s (r i j)) (hs.comp (leg_inj hr i)) p a]

end OperationFamily

end

end OAI.Geometry.Skein.SpatialAlgebra
