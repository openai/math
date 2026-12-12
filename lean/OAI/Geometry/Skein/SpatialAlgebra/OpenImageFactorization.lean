import OAI.CategoryTheory.DG.SplitPrismAction
import OAI.Geometry.Skein.DiskDensity.Layouts
import OAI.Geometry.Skein.SpatialAlgebra.OperadicEnvelope
import OAI.Geometry.Skein.WeightedSamples

/-!
Restricting to the disjoint open images of the used inputs recovers the components of a spatial
operation.
-/

/-!
## Open image factorization of notes

A note reads its used terms back on disjoint open images (legs).
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Set Function Filter _root_.Topology
open TangleCategory (pullFrame)

variable {P : Topology.Prism}

namespace Cylinder

variable {n : ℕ} {A B C : Manifold.Collars.OrientedManifold n}
open Manifold.Gluing

lemma PlacementPiecewiseSmooth.of_comp {f : P → Manifold.Collars.OrientedEmbedding A B}
    {g : P → Manifold.Collars.OrientedEmbedding B C}
    (hg : PlacementPiecewiseSmooth g) (hk : PlacementPiecewiseSmooth (fun p => (f p).comp (g p))) :
    PlacementPiecewiseSmooth f := by
  filter_upwards [hg, hk] with q G K
  intro z hz
  let x := (z.1, (f (q.r z.1)).f z.2)
  obtain ⟨u, U, _, r⟩ := (G.fiber (z := x) hz).inverse
  have a := K.fiber (z := z) hz
  refine (a.comp U).smoothGermWithin.congr ?_
  filter_upwards [a.tendsto_fiberNhds.eventually r] with y e
  exact (g (q.r y.1)).inj (congrArg Prod.snd e)

lemma PlacementPiecewiseSmooth.factor {k : P → Manifold.Collars.OrientedEmbedding A C}
    {g : P → Manifold.Collars.OrientedEmbedding B C}
    (hk : PlacementPiecewiseSmooth k) (hg : PlacementPiecewiseSmooth g)
    (h : ∀ p, range (k p).f ⊆ range (g p).f) :
    ∃ f : P → Manifold.Collars.OrientedEmbedding A B, PlacementPiecewiseSmooth f ∧ ∀ p,
      (f p).comp (g p) = k p := by
  choose w e using fun p x => h p (mem_range_self x)
  have d (p) : (g p).f ∘ w p = (k p).f := funext (e p)
  let f (p) : Manifold.Collars.OrientedEmbedding A B := ⟨w p,
    (g p).preservesOrientation.of_comp_left (g p).inj ((d p).symm ▸ (k p).preservesOrientation),
    Injective.of_comp ((d p).symm ▸ (k p).inj)⟩
  have t (p) : (f p).comp (g p) = k p := Manifold.Collars.OrientedEmbedding.ext_fun (d p)
  exact ⟨f, hg.of_comp (by rw [funext t]; exact hk), t⟩

end Cylinder

namespace SpatialAlgebra.Operation

open Cylinder

universe u
variable {h : PhaseMode} {U : Signatures.{u} h} {ι κ : Type}
variable {T : Decorations U} {a : κ → Color T P} {b : ι → Color T P} {c : Color T P}

/-- All open locations at a parameter. -/
def supportRegion (z : Operation b c) (p : P) :=
  ⋃ i : z.used, range (z.placement p i.prop).f

lemma supportRegion_range (z : Operation b c) {i} (hi : i ∈ z.used) (p : P) :
    range (z.placement p hi).f ⊆ z.supportRegion p :=
  subset_iUnion (fun j : z.used => range (z.placement p j.prop).f) ⟨i, hi⟩

lemma same_slot (z : Operation b c) {i i'} (hi : i ∈ z.used) (hi' : i' ∈ z.used)
    {p : P} {x}
    (e : x ∈ range (z.placement p hi).f) (e' : x ∈ range (z.placement p hi').f) :
    i = i' := by
  by_contra ne
  exact disjoint_left.mp
    ((z.op p).disjoint_ranges (show (⟨i, hi⟩ : z.used) ≠ ⟨i', hi'⟩ from
      fun d => ne (congrArg Subtype.val d))) e e'

lemma placePP (z : Operation b c) {i} (hi : i ∈ z.used) :
    PlacementPiecewiseSmooth (fun p => z.placement p hi) :=
  z.operationFamily.pp.slot ⟨i, hi⟩

section
variable [Finite ι] (z : Operation b c)

lemma evaluate_read (n : ∀ i, ObjectFamily (b i)) {i} (hi : i ∈ z.used) (p : P) :
    gaugePull (Inner _) (z.placement p hi).f (z.phase p hi) ((z.evaluate n).get p).field =
      ((n i).get p).field :=
  (z.op p).pull_insert _ ⟨i, hi⟩

lemma evaluate_frame (n : ∀ i, ObjectFamily (b i)) {i} (hi : i ∈ z.used) (p : P) :
    pullFrame (Inner _) (z.placement p hi).f ((z.evaluate n).get p).tangle.w =
      ((n i).get p).tangle.w :=
  congrArg Field.frame (z.evaluate_read n hi p)

lemma e_sub (w : ∀ i, Operation a (b i)) (d : DisjointUses w)
    {i} (hi : i ∈ z.used) {j} (hj : j ∈ (w i).used) (p : P) :
    (z.sub w d).placement p ⟨⟨i, hi⟩, hj⟩ = ((w i).placement p hj).comp (z.placement p hi) :=
  congrArg Leg.embedding (z.leg_sub w d p hi hj)

lemma sub_supportRegion (w : ∀ i, Operation a (b i)) (d : DisjointUses w) (p : P) :
    (z.sub w d).supportRegion p ⊆ z.supportRegion p := by
  apply iUnion_subset
  rintro ⟨j, ⟨i, hi⟩, hj⟩
  erw [z.e_sub w d hi hj]
  rintro _ ⟨x, rfl⟩
  exact z.supportRegion_range hi p ⟨_, rfl⟩

end

variable {a : κ → Color (plain U) P}
  {b : ι → Color (plain U) P} {c : Color (plain U) P}
variable [Finite ι]

lemma ext_seed (n : ∀ i, ObjectFamily (b i)) {z z' : Operation b c}
    (k : z.used = z'.used)
    (s : z.evaluate n = z'.evaluate n)
    (e : ∀ i (hi : i ∈ z.used) (hi' : i ∈ z'.used) p, z.placement p hi = z'.placement p hi') :
    z = z' := by
  cases z; cases z'; cases k
  congr 1
  refine OperationFamily.ext (fun p => ?_) (funext fun _ => funext fun _ => rfl)
  exact Insertion.insertionSample_ext (funext fun i => e _ i.prop i.prop p)
    (fun i => (n i).get p)
    (congrArg (fun m => m.get p) s)

structure Presentation (n : ∀ i, ObjectFamily (b i)) (m : ObjectFamily c) where
  used : Set ι
  placement (p : P) {i : ι} (hi : i ∈ used) : Emb U (b i).i c.i
  pp {i} (hi : i ∈ used) : PlacementPiecewiseSmooth (fun p => placement p hi)
  evaluate {i} (hi : i ∈ used) (p : P) :
    pullFrame (Inner _) (placement p hi).f (m.get p).tangle.w = ((n i).get p).tangle.w
  disjoint_ranges (p : P) : Pairwise fun i j : used =>
    Disjoint (range (placement p i.prop).f) (range (placement p j.prop).f)

namespace Presentation

variable {n : ∀ i, ObjectFamily (b i)} {m : ObjectFamily c} (S : Presentation n m)

omit [Finite ι] in
def seed (p : P) :
    InsertionSample (fun i : S.used => (b i).signature p) (c.signature p) :=
  ⟨fun i => S.placement p i.prop, S.disjoint_ranges p, fun i => (n i).get p, m.get p,
      fun i => S.evaluate i.prop p⟩

def operation : Operation b c :=
  ⟨S.used, plainOperationFamily (fun p => (S.seed p).insertion)
    (InsertionSample.plot (fun i => S.pp i.prop) (fun i => (n i).pp) m.pp)⟩

lemma operation_evaluate : S.operation.evaluate n = m :=
  ObjectFamily.ext (fun p => (S.seed p).insert_inputs)

end Presentation

def alter (z : Operation b c) (n : ∀ i, ObjectFamily (b i)) (m : ObjectFamily c)
    (g : ∀ i (hi : i ∈ z.used) p,
      pullFrame (Inner _) (z.placement p hi).f (m.get p).tangle.w = ((n i).get p).tangle.w) :
    Presentation n m :=
  ⟨z.used, fun p _ hi => z.placement p hi, fun hi => z.placePP hi, fun hi => g _ hi,
    fun p => (z.op p).disjoint_ranges⟩

variable (z : Operation b c)

omit [Finite ι] in

def inputsInside (q : Operation a c) (i : z.used) : Set κ :=
  {j | ∃ hj : j ∈ q.used, ∀ p, range (q.placement p hj).f ⊆ range (z.placement p i.prop).f}

lemma inputsInside_sub (w : ∀ i, Operation a (b i)) (d : DisjointUses w)
    (ne : ∀ j, Nonempty (a j).chamber.inside.X) (i : z.used) :
    z.inputsInside (z.sub w d) i = (w i).used := by
  ext j
  constructor
  · rintro ⟨hj, u⟩
    obtain ⟨i', hj⟩ := hj
    specialize u P.point
    erw [z.e_sub w d i'.prop hj] at u
    obtain ⟨x⟩ := ne j
    have eq : i' = i := Subtype.ext (z.same_slot i'.prop i.prop
      ⟨_, rfl⟩ (u (mem_range_self x)))
    subst i'; exact hj
  · intro hj
    refine ⟨⟨i, hj⟩, fun p => ?_⟩
    rw [z.e_sub w d i.prop hj]
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩

lemma cancel_sub_at [Finite κ] (n : ∀ j, ObjectFamily (a j))
    (ne : ∀ j, Nonempty (a j).chamber.inside.X)
    {w w' : ∀ i, Operation a (b i)} {d : DisjointUses w} {d' : DisjointUses w'}
    (e : z.sub w d = z.sub w' d') (i) (k : i ∈ z.used) :
    w i = w' i := by
  have s : z.evaluate (fun i => (w i).evaluate n) = z.evaluate (fun i => (w' i).evaluate n) :=
    congrArg (fun q => q.evaluate n) e
  refine ext_seed n ?_ ?_ ?_
  · erw [← z.inputsInside_sub w d ne ⟨i, k⟩,
      ← z.inputsInside_sub w' d' ne ⟨i, k⟩, e]
  · refine ObjectFamily.ext fun p => DecoratedTangle.ext ?_
    have a := z.evaluate_read (fun i => (w i).evaluate n) k p
    rw [s, z.evaluate_read] at a
    exact a.symm
  intro j hj hj' p
  have a : (z.sub w d).placement p ⟨⟨i, k⟩, hj⟩ =
      (z.sub w' d').placement p ⟨⟨i, k⟩, hj'⟩ := by
    congr 1
  rw [z.e_sub w d k hj, z.e_sub w' d' k hj'] at a
  exact Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x =>
    (z.placement p k).inj (congrArg (fun b => b.f x) a))

omit [Finite ι] in
lemma inputsInside_of_supportRegion {q : Operation a c}
    (h : ∀ p, q.supportRegion p ⊆ z.supportRegion p)
    (j : κ) (C : ConnectedSpace (a j).chamber.inside.X) (hj : j ∈ q.used) :
    ∃ i : z.used, j ∈ z.inputsInside q i := by
  let enc (x : P × (a j).chamber.inside.X) := (q.placement x.1 hj).f x.2
  choose σ hσ using show ∀ x, ∃ i : z.used, enc x ∈ range (z.placement x.1 i.prop).f from
    fun x => mem_iUnion.mp (h _ (q.supportRegion_range hj _ ⟨_, rfl⟩))
  have c : IsLocallyConstant σ := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
    obtain ⟨v, k⟩ := hσ x
    have ct : Continuous enc := DiskDensity.place_ct (q.placePP hj)
    filter_upwards [
      (continuous_fst.prodMk ct).continuousAt
        ((DiskDensity.place_embedding (z.placePP (σ x).prop)).isOpen_range.mem_nhds
          (show (x.1, enc x) ∈ _ from ⟨(x.1, v), Prod.ext rfl k⟩))]
      with y hy
    obtain ⟨⟨p, b⟩, e⟩ := hy
    have eq : p = y.1 := congrArg Prod.fst e
    subst p
    exact Subtype.ext (z.same_slot (σ y).prop (σ x).prop
      (hσ y) ⟨b, congrArg Prod.snd e⟩)
  have : PreconnectedSpace P := Subtype.preconnectedSpace P.cell.convex.isPreconnected
  refine ⟨σ (P.point, Classical.ofNonempty), hj, fun p => ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [c.apply_eq_of_preconnectedSpace _ (p, x)]
  exact hσ (p, x)

variable [Finite κ]

/-- One input note, on exactly the detected slots. -/
lemma lift_inputsInside
    {n : ∀ j, ObjectFamily (a j)} {m : ∀ i, ObjectFamily (b i)}
    {q : Operation a c} (e : z.evaluate m = q.evaluate n) (i : z.used) :
    ∃ w : Operation a (b i),
      w.used = z.inputsInside q i ∧
      w.evaluate n = m i ∧
      ∀ j (hj : j ∈ w.used) (hj' : j ∈ q.used) (p),
        (w.placement p hj).comp (z.placement p i.prop) = q.placement p hj' := by
  choose f hf d using fun j : z.inputsInside q i =>
    (q.placePP j.prop.choose).factor (z.placePP i.prop) j.prop.choose_spec
  let s : Presentation n (m i) :=
    { used := z.inputsInside q i
      placement := fun p j h => f ⟨j, h⟩ p
      pp := fun h => hf ⟨_, h⟩
      disjoint_ranges := fun p j j' ne => disjoint_left.mpr (by
        rintro _ ⟨x, rfl⟩ ⟨y, k⟩
        refine ne (Subtype.ext (q.same_slot j.prop.choose j'.prop.choose
          (p := p) (x := (z.placement p i.prop).f ((f j p).f x)) ?_ ?_))
        · rw [← d j p]; exact ⟨x, rfl⟩
        · rw [← d j' p]; exact ⟨y, congrArg _ k⟩)
      evaluate := fun {j} h p => by
        rw [← z.evaluate_frame m i.prop, e, ← q.evaluate_frame n h.choose]
        rw [← d ⟨j, h⟩ p]
        exact funext fun x => (place_here _ x).smoothAt.pullFrame_comp (place_here _ _).smoothAt _ }
  exact ⟨s.operation, rfl, s.operation_evaluate, fun j h _ => d ⟨j, h⟩⟩

lemma factor
    {L : Type} {c : L → Color (plain U) P}
    {z : ∀ l, Operation b (c l)} {q : ∀ l, Operation a (c l)}
    (C : ∀ j, ConnectedSpace (a j).chamber.inside.X)
    (dz : DisjointUses z) (k : ∀ i, ∃ l, i ∈ (z l).used) (dq : DisjointUses q)
    {n : ∀ j, ObjectFamily (a j)} {m : ∀ i, ObjectFamily (b i)}
    (e : ∀ l, (z l).evaluate m = (q l).evaluate n)
    (h : ∀ l p, (q l).supportRegion p ⊆ (z l).supportRegion p) :
    ∃ w : ∀ i, Operation a (b i), ∃ d : DisjointUses w, ∀ l, (z l).sub w d = q l := by
  have k' (i) : ∃ w : Operation a (b i), w.evaluate n = m i ∧
      ∀ l (hi : i ∈ (z l).used),
        w.used = (z l).inputsInside (q l) ⟨i, hi⟩ ∧
        ∀ j (hj : j ∈ w.used) (hj' : j ∈ (q l).used) p,
          (w.placement p hj).comp ((z l).placement p hi) = (q l).placement p hj' := by
    obtain ⟨l, hi⟩ := k i
    obtain ⟨w, u, s, t⟩ := (z l).lift_inputsInside (e l) ⟨i, hi⟩
    exact ⟨w, s, fun l' hi' => by cases dz hi hi'; exact ⟨u, t⟩⟩
  choose w s u using k'
  have d : DisjointUses w := by
    intro i i' j
    obtain ⟨l, hi⟩ := k i
    obtain ⟨l', hi'⟩ := k i'
    rw [(u i l hi).1, (u i' l' hi').1]
    rintro ⟨hj, a⟩ ⟨hj', b⟩
    cases dq hj hj'
    have := C j
    exact (z l).same_slot hi hi'
      (a P.point (mem_range_self Classical.ofNonempty))
      (b P.point (mem_range_self _))
  refine ⟨w, d, fun l => ext_seed n ?_ ?_ ?_⟩
  · ext j
    constructor
    · rintro ⟨⟨i, hi⟩, hj⟩
      rw [(u i l hi).1] at hj
      exact hj.choose
    · intro hj
      obtain ⟨i, hi⟩ := (z l).inputsInside_of_supportRegion (h l) j (C j) hj
      exact ⟨i, (u i l i.prop).1.symm ▸ hi⟩
  · change (z l).evaluate (fun i => (w i).evaluate n) = _
    rw [funext s, e]
  · rintro j ⟨⟨i, hi⟩, hj⟩ hj' p
    rw [(z l).e_sub w d hi hj]
    exact (u i l hi).2 j hj hj' p

end SpatialAlgebra.Operation

open _root_.CategoryTheory OAI.CategoryTheory.DG

namespace SpatialAlgebra.ReflectedTrace

/-!
## Criterion for closing arrows

In the active envelope. Closing read over a fixed prism. Source arbitrary.
-/

universe u
variable {h : PhaseMode} {U : Signatures.{u} h} {T : Decorations U} {X Y Z : ActiveCat (Index T)}

abbrev pull (n : ObjectTuple X.underlying) (r : P ⟶ X.underlying.cell) :
    ObjectTuple (X.underlying.pull r) :=
  fun i => (n i).pull r

abbrev envelopeObj (y : TermContext (Color T P)) : ActiveCat (Index T) := ⟨Index.atCell y⟩

def vertical (Z : ActiveCat (Index T)) {y : TermContext (Color T Z.underlying.cell)}
    (z : ∀ i, Operation y.color (Z.underlying.colors i)) (d : DisjointUses z)
    (k : ∀ j, ∃ i, j ∈ (z i).used) : envelopeObj y ⟶ Z :=
  ⟨Index.event (𝟙 _) z d, (Index.active_iff _).mpr k⟩

lemma term_eq {f g : X ⟶ Y} (e : f = g) (h : f.underlying.base = g.underlying.base) (i) :
    (h ▸ Index.operations f.underlying i :
      Operation (X.underlying.pull g.underlying.base.unop).colors (Y.underlying.colors i)) =
      Index.operations g.underlying i := by
  subst g; rfl

lemma subfield (f : X ⟶ Y) (g : Y ⟶ Z) (i) (p : Z.underlying.cell) :
    (Index.operations (f ≫ g).underlying i).supportRegion p ⊆
      (Index.operations g.underlying i).supportRegion p :=
  (Index.operations g.underlying i).sub_supportRegion _ (Index.disjointUses f.underlying) p

lemma operations_vertical {y : TermContext (Color T Z.underlying.cell)}
    (z : ∀ i, Operation y.color (Z.underlying.colors i)) (d : DisjointUses z)
    (k : ∀ j, ∃ i, j ∈ (z i).used)
    (g : X ⟶ envelopeObj y) (i) :
    Index.operations (g ≫ vertical Z z d k).underlying i =
      (z i).sub (Index.operations g.underlying) (Index.disjointUses g.underlying) :=
  rfl

section
variable {X Z : ActiveCat (Index (plain U))} {y : TermContext (Color (plain U) Z.underlying.cell)}
    (z : ∀ i, Operation y.color (Z.underlying.colors i)) (d : DisjointUses z)
    (k : ∀ j, ∃ i, j ∈ (z i).used)

lemma cancel_vertical (n : ObjectTuple X.underlying)
    (ne : ∀ j, Nonempty (X.underlying.colors j).chamber.inside.X)
    {g g' : X ⟶ envelopeObj y}
    (e : g ≫ vertical Z z d k = g' ≫ vertical Z z d k) :
    g = g' := by
  have h : g.underlying.base = g'.underlying.base :=
    congrArg (fun f => f.underlying.base) e
  rcases g with ⟨⟨r, b⟩, i⟩
  rcases g' with ⟨⟨r', b'⟩, i'⟩
  cases h
  refine ActiveCat.Hom.ext (Index.ext rfl fun j => ?_)
  obtain ⟨l, hj⟩ := k j
  have q := term_eq e rfl l
  change (z l).sub b.term b.apart = (z l).sub b'.term b'.apart at q
  exact (z l).cancel_sub_at (pull (X := X) n r.unop) ne q j hj

lemma vertical_factors_iff
    (n : ObjectTuple X.underlying) (C : ∀ j, ConnectedSpace
        (X.underlying.colors j).chamber.inside.X) (f : X ⟶ Z) :
    (∃ g, g ≫ vertical Z z d k = f) ↔
    (∀ i p, (Index.operations f.underlying i).supportRegion p ⊆ (z i).supportRegion p) ∧
      ∃ m, ∀ i, (z i).evaluate m = actOnObjects f.underlying n i := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨subfield g (vertical Z z d k), actOnObjects g.underlying n, fun _ => rfl⟩
  · rintro ⟨h, m, e⟩
    obtain ⟨w, dw, b⟩ := Operation.factor (z := z) (q := Index.operations f.underlying)
      (n := pull (X := X) n f.underlying.base.unop) C d k (Index.disjointUses f.underlying) e h
    let g :=
      Index.event (x := X.underlying) (y := (envelopeObj y).underlying) f.underlying.base.unop w dw
    have a : Active g := by
      rw [Index.active_iff]
      intro j
      obtain ⟨l, q⟩ := (Index.active_iff _).mp f.active j
      rw [← b] at q
      obtain ⟨i, v⟩ := q
      exact ⟨i, v⟩
    refine ⟨⟨g, a⟩, ActiveCat.Hom.ext (Index.ext (Eq.refl f.underlying.base) fun i => ?_)⟩
    erw [operations_vertical]
    exact b i

end

/-- First factor of an arrow, over its own base. -/
abbrev lift (z : Y ⟶ Z) :
    Y ⟶ envelopeObj (Y.underlying.pull z.underlying.base.unop).fiber :=
  ⟨_, Y.underlying.active_step z.underlying.base.unop⟩

lemma iso_lift (z : Y ⟶ Z) [e : IsIso z.underlying.base] : IsIso (lift z) :=
  (ActiveCat.embed_iso_iff _).mp
    ((Grothendieck.lift_cocart (IndexedSubstitution.indexedCat (ColorsOverPrism T))
          z.underlying.base Y.underlying.fiber).isIso e)

abbrev down (z : Y ⟶ Z) :=
  vertical Z (y := (Y.underlying.pull z.underlying.base.unop).fiber)
    (Index.operations z.underlying) (Index.disjointUses z.underlying)
    ((Index.active_iff _).mp z.active)

lemma lift_down (z : Y ⟶ Z) :
    lift z ≫ down z = z :=
  ActiveCat.Hom.ext (Grothendieck.factor _ z.underlying)

variable {X Y Z : ActiveCat (Index (plain U))}

/-- Cancellation against an active arrow over a base iso. -/
lemma cancel (n : ObjectTuple X.underlying)
    (ne : ∀ j, Nonempty (X.underlying.colors j).chamber.inside.X)
    (z : Y ⟶ Z) [IsIso z.underlying.base] {g g' : X ⟶ Y} (e : g ≫ z = g' ≫ z) :
    g = g' := by
  have := iso_lift z
  apply (cancel_mono (lift z)).mp
  apply cancel_vertical (Index.operations z.underlying) (Index.disjointUses z.underlying)
    ((Index.active_iff _).mp z.active) n ne
  erw [Category.assoc, Category.assoc, lift_down]
  exact e

/-- Criterion for factorization through an active arrow over a base iso. -/
lemma factors_iff
    (n : ObjectTuple X.underlying) (C : ∀ j, ConnectedSpace
        (X.underlying.colors j).chamber.inside.X)
    (z : Y ⟶ Z) [IsIso z.underlying.base] (f : X ⟶ Z) :
    (∃ g, g ≫ z = f) ↔
    (∀ i p, (Index.operations f.underlying i).supportRegion p ⊆
        (Index.operations z.underlying i).supportRegion p) ∧
      actOnObjects f.underlying n ∈ range (actOnObjects z.underlying) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨subfield g z, actOnObjects g.underlying n, rfl⟩
  · rintro ⟨h, m, e⟩
    obtain ⟨g, b⟩ :=
      (vertical_factors_iff (Index.operations z.underlying) (Index.disjointUses z.underlying)
        ((Index.active_iff _).mp z.active) n C f).mpr
        ⟨h, pull (X := Y) m z.underlying.base.unop, congrFun e⟩
    have := iso_lift z
    have d : inv (lift z) ≫ z = down z := by
      rw [← cancel_epi (lift z), IsIso.hom_inv_id_assoc, lift_down]
    exact ⟨g ≫ inv (lift z), by
      rw [Category.assoc, d]
      exact b⟩

end SpatialAlgebra.ReflectedTrace

end

end OAI.Geometry.Skein
