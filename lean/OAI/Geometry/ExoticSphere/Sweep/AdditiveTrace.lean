import OAI.Geometry.ExoticSphere.Sweep.ColoredLink
import OAI.Geometry.ExoticSphere.Sweep.GapSliding

/-!
Prove additivity of the trace with an insertion at fixed position and evaluate the empty wire.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

lemma RawSupport.footprint_le {X V : Type} [TopologicalSpace X] [AddCommMonoid V]
    {a b : RawSupport X V}
    (hole : a.hole ⊆ b.hole)
    (wire : ∀ c, _root_.Function.support (a.w c) ⊆ b.hole ∪ _root_.Function.support (b.w c)) :
    a.footprint g ≤ b.footprint g := by
  have hi : a.nonblackSupport ⊆ b.nonblackSupport := by
    rintro x (r|⟨c,k,r⟩)
    · exact .inl (hole r)
    exact (wire c r).imp_right (fun h => ⟨c, k, h⟩)
  unfold RawSupport.footprint
  split
  · exact ⟨hi, union_subset (hi.trans RawSupport.nonblackSupport_active)
      ((wire 0).trans (union_subset RawSupport.hole_active subset_union_right))⟩
  · exact ⟨hi, union_subset ((wire 0).trans (union_subset RawSupport.hole_reducedSupport
            subset_union_left))
      ((inter_subset_inter hi (closure_mono hole)).trans subset_union_right)⟩

lemma allowedSupport_le_of_insertion (g : Prop)
    (x : Context X True u s) (p : MarkedWire X N) (z : Term X True sites s)
    (e : markedWire z = markedWire x + p.push (x.placements ()))
    (h : slotImages z.placements ⊆ (framedSupport x).hole) :
    allowedSupport g z ≤ allowedSupport g x := by
  have a := MarkedWire.push_inside (x.placements ()) p
  apply RawSupport.footprint_le
  · refine union_subset ?_ h
    rw [e, MarkedWire.framedSupport_add, RawSupport.add_hole]
    refine union_subset subset_union_left (a.hole.trans ?_)
    rintro _ ⟨_, _, rfl⟩
    exact hole_variable x _ _

  · intro c
    change _root_.Function.support ((markedWire z).framedSupport.w c) ⊆ _
    rw [e, MarkedWire.framedSupport_add]
    intro _ k
    rcases RawSupport.sum_hit k with k|k
    · exact .inr k
    obtain ⟨_, _, rfl⟩ := a.wire c k
    exact .inl (hole_variable x _ _)

namespace AdmissibleSweepTerm
variable {c : Sweep.Slots U M} {V : SupportPair M.inside.X}
    {x : Context X True u (vacuumStrip U)}

lemma fill (h : AdmissibleSweepTerm c V g x) (y : ClosedTerm X True u) :
    AdmissibleSweepTerm c V g (x.fill y) :=
  h.safe.mono (allowedSupport_le_of_insertion g x _ _ (markedWire_fill x y)
    (by rw [slotImages,iUnion_of_empty]; exact empty_subset _))

end AdmissibleSweepTerm

abbrev SweepRegion.E (B : SweepRegion X U s) (C : Interpretation X) :=
  Morita.CohomologyEnd (C.category s).underlying (C.eval B.background)

abbrev SweepRegion.endStroke (B : SweepRegion X U s) {C : Interpretation X}
    (a : B.E C) : Arrow C s :=
  C.arrow B.background B.background a

section
omit [Nonempty U.X]
lemma SweepRegion.endStroke_injective (B : SweepRegion X U s) (C : Interpretation X) :
    Injective (B.endStroke (C := C)) := C.arrow_injective ..

lemma SweepRegion.endStroke_mul (B : SweepRegion X U s) (a b : B.E C) :
    B.endStroke (a*b) = B.endStroke a * B.endStroke b := Interpretation.arrow_mul a.val b.val

lemma SweepRegion.endStroke_one (B : SweepRegion X U s) (C : Interpretation X) :
    B.endStroke (1 : B.E C) = C.idArrow B.background := rfl

lemma SweepRegion.endStroke_smul (B : SweepRegion X U s) (k : ℂ) (a : B.E C) :
    B.endStroke (k • a) = k • B.endStroke a := rfl

end

abbrev SweepRegion.Allows (B : SweepRegion X U s) (g : Prop)
    (x : Term X True sites (vacuumStrip U)) :=
  AdmissibleSweepTerm B.slots B.regionSupport g x

structure TraceExists (D : Transport W g) (B : SweepRegion X U s) : Prop where
  hasDuals : HasDuals D U
  has : ∃ i, B.admissibleInterval i

variable {D : Transport W g} {B : SweepRegion X U s} {z : ClosedTerm X True (vacuumStrip U)}

lemma TraceExists.exists_gap (v : TraceExists D B) : ∃ t : OrderedTriple, B.CanEnlarge t.hull :=
  let ⟨_, h⟩ := v.has
  let ⟨_, e, _⟩ := SweepRegion.has_orderedTriple h
  ⟨_, e⟩

lemma SweepRegion.CanEnlarge.next (h : B.CanEnlarge i) :
    ∃ t : OrderedTriple, B.CanEnlarge t.hull ∧ i.Pair t.hull := by
  obtain ⟨j, a, p⟩ := B.network.next h
  obtain ⟨t, rfl⟩ := OrderedTriple.onto j
  exact ⟨t, a, p⟩

lemma gap_scale {S : OrderedTriple}
    (hz : B.Allows g z)
    (hs : B.admissibleInterval S.hull) (ht : B.admissibleInterval t.hull)
    (sep : S.hull.Pair t.hull)
    {A : DualPair C S z} {E : DualPair C t z} {a}
    (w : A.ScaledSnake D a) (n : E.SnakeIdentity D) :
    A.traceStroke D B hs hz = a • E.traceStroke D B ht hz := by
  have p := transportable_point D B.portless hz
  have r := gap_slide (B := B) hs ht sep w ((E.scaledSnake_one _).mpr n) p p
    (C.grade_idArrow z) (C.grade_idArrow z)
  rwa [Arrow.one_action, koszulSign_zero, Arrow.one_action,
    (C.route_idArrow z).after, DualPair.traceWithInsertion_point, DualPair.traceWithInsertion_point] at r

private def RealizesTrace (D : Transport W g) (B : SweepRegion X U s)
    (z : ClosedTerm X True (vacuumStrip U)) (i : Interval) (a : B.E C) :=
  ∃ (hz : B.Allows g z) (t : OrderedTriple) (h : B.admissibleInterval t.hull) (A : DualPair C t z),
    t.hull = i ∧ A.SnakeIdentity D ∧ A.traceStroke D B h hz = B.endStroke a

def sweepTrace (D : Transport W g) (B : SweepRegion X U s)
    (z : ClosedTerm X True (vacuumStrip U)) : B.E C :=
  Classical.epsilon fun a => ∃ i, B.CanEnlarge i ∧ RealizesTrace D B z i a

namespace TraceExists
variable (v : TraceExists D B)
include v

private lemma realizesTrace (hz : B.Allows g z) (i) (h : B.CanEnlarge i) :
    ∃ a, RealizesTrace D B z i a := by
  obtain ⟨t, rfl⟩ := OrderedTriple.onto i
  obtain ⟨A, n⟩ := v.hasDuals t z
  obtain ⟨a, r⟩ := (A.traceStroke_route D B h.admissibleInterval hz).write
  exact ⟨a, hz, t, h.admissibleInterval, A, rfl, n, r.symm⟩

private lemma exists_trace (hz : B.Allows g z) :
    ∃ i, B.CanEnlarge i ∧ RealizesTrace D B z i (sweepTrace D B z) := by
  obtain ⟨_, h⟩ := v.exists_gap
  obtain ⟨_, p⟩ := v.realizesTrace hz _ h
  exact Classical.epsilon_spec
    (p := fun a => ∃ i, B.CanEnlarge i ∧ RealizesTrace D B z i a)
    ⟨_, _, h, p⟩

lemma traceStroke (hz : B.Allows g z) (h : B.CanEnlarge t.hull)
    {A : DualPair C t z} (n : A.SnakeIdentity D) :
    A.traceStroke D B h.admissibleInterval hz = B.endStroke (sweepTrace D B z) := by
  obtain ⟨_, k, p⟩ := v.exists_trace hz
  obtain ⟨b, r⟩ := (A.traceStroke_route D B h.admissibleInterval hz).write
  refine r.symm.trans (congrArg B.endStroke <| B.network.unique
    (RealizesTrace D B z) (v.realizesTrace hz) ?_ h k ⟨hz, t, h.admissibleInterval, A, rfl, n, r.symm⟩ p)
  rintro _ _ _ _ _ _ sep ⟨_, _, s, a, rfl, m, r⟩ ⟨_, _, t, b, rfl, n, p⟩
  apply B.endStroke_injective C
  rw [← r, ← p, gap_scale hz s t sep ((a.scaledSnake_one _).mpr m) n, Arrow.one_action]

lemma scale (hz : B.Allows g z) (h : B.CanEnlarge t.hull)
    {A : DualPair C t z} {a : ℂ} (n : A.ScaledSnake D a) :
    A.traceStroke D B h.admissibleInterval hz = a • B.endStroke (sweepTrace D B z) := by
  obtain ⟨T, k, p⟩ := h.next
  obtain ⟨E, m⟩ := v.hasDuals T z
  rw [gap_scale hz h.admissibleInterval k.admissibleInterval p n m, v.traceStroke hz k m]

lemma grade (hz : B.Allows g z) :
    Morita.Homogeneous 0 (sweepTrace D B z).val := by
  obtain ⟨t, h⟩ := v.exists_gap
  obtain ⟨A, n⟩ := v.hasDuals t z
  have m := A.traceStroke_grade D B h.admissibleInterval hz
  rw [v.traceStroke hz h n] at m
  exact m

/-- Travel invariance. -/
lemma move {p q : P} {x : ClosedPath X g (fun _ => vacuumStrip U) p q}
    (hx : AdmissiblePath B.slots B.regionSupport x) :
    sweepTrace D B x.lo = sweepTrace D B x.hi := by
  obtain ⟨t, h⟩ := v.exists_gap
  obtain ⟨r, k, sep⟩ := h.next
  obtain ⟨A, m⟩ := v.hasDuals t x.lo
  obtain ⟨E, n⟩ := v.hasDuals r x.hi
  have eq := gap_slide (B := B) h.admissibleInterval k.admissibleInterval sep
    ((A.scaledSnake_one _).mpr m) ((E.scaledSnake_one _).mpr n)
    (hx.transportable D B.portless) (hx.symm.transportable D B.portless)
    (D.grade_transportId x) (D.grade_transportId x.symm)
  rw [D.transportId_cancel, D.transportId_cancel', DualPair.traceWithInsertion_point,
      DualPair.traceWithInsertion_point,
    koszulSign_zero, Arrow.one_action, Arrow.one_action, Arrow.one_action,
    v.traceStroke hx.lo h m, v.traceStroke hx.hi k n] at eq
  exact B.endStroke_injective C eq

end TraceExists

omit [Nonempty U.X] in
private lemma retract_trace {x : ClosedTerm X True s}
    {f g : Arrow C s} (hf : f.Route B.background x) (hg : g.Route x B.background) :
    ∃ L : C.homology x x →ₗ[ℂ] B.E C, ∀ a,
      g * C.arrow x x a * f = B.endStroke (L a) := by
  obtain ⟨u, rfl⟩ := hf.write
  obtain ⟨v, rfl⟩ := hg.write
  let A := (C.category s).underlying
  refine ⟨(A.mul.flip u).comp (A.mul v), fun a => ?_⟩
  rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul]
  rfl

lemma DualPair.linear (A : DualPair C t z) (D : Transport W g) (B : SweepRegion X U s)
    (h : B.admissibleInterval t.hull) (hz : B.Allows g z) :
    ∃ L : C.homology z z →ₗ[ℂ] B.E C, ∀ a,
      A.traceWithInsertion D B h hz (C.arrow z z a) = B.endStroke (L a) := by
  obtain ⟨L, l⟩ := retract_trace (A.enter_route W (B.backgroundSlot h))
    ((A.exit_route W (B.backgroundSlot h)).mul (A.sweepArrow_route D B h hz))
  let pos := ((B.backgroundSlot h).left A.spectator).slot
  refine ⟨L.comp (W.act pos).toLinearMap, fun a => ?_⟩
  rw [traceWithInsertion, ← mul_assoc (A.exit ..)]
  exact l (W.act pos a)

/-- A term invariant that transforms additively under graded decompositions. -/
def AdditiveTrace (C : Interpretation X)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : ClosedTerm X True u → V) :=
  ∀ x, ∃ L : C.homology x x →ₗ[ℂ] V, L (C.one x) = T x ∧
    ∀ (y) (f : C.homology x y) (g : C.homology y x) (i j),
      Morita.Homogeneous i f → Morita.Homogeneous j g → f ⋄ g = C.one y →
      L (g ⋄ f) = koszulSign j i • T y

lemma TraceExists.additiveTrace (v : TraceExists D B)
    {a : Context X True u (vacuumStrip U)} (ha : B.Allows g a) :
    AdditiveTrace C (fun x => sweepTrace D B (a.fill x)) := by
  intro x
  obtain ⟨t, h⟩ := v.exists_gap
  obtain ⟨S, k, sep⟩ := h.next
  obtain ⟨A, m⟩ := v.hasDuals t (a.fill x)
  have hx := ha.fill x
  obtain ⟨L, l⟩ := A.linear D B h.admissibleInterval hx
  refine ⟨L.comp (W.act a).toLinearMap, ?_, ?_⟩
  · apply B.endStroke_injective
    change B.endStroke (L (W.act a (C.one x))) = _
    rw [W.act_one, ← l]
    exact (A.traceWithInsertion_point D B h.admissibleInterval hx).trans (v.traceStroke hx h m)
  intro y f g' i j gf gg e
  obtain ⟨E, n⟩ := v.hasDuals S (a.fill y)
  have hy := ha.fill y
  have pf := transportable_draw D B.portless ha (C.arrow x y f) hx hy
  have pg := transportable_draw D B.portless ha (C.arrow y x g') hy hx
  have w := gap_slide (B := B) h.admissibleInterval k.admissibleInterval sep
    ((A.scaledSnake_one _).mpr m) ((E.scaledSnake_one _).mpr n)
    pf pg (W.grade_applyContext a gf) (W.grade_applyContext a gg)
  rw [Arrow.one_action, Arrow.one_action, ← W.applyContext_mul _ _ _ rfl,
    ← W.applyContext_mul _ _ _ rfl, ← Interpretation.arrow_mul, ← Interpretation.arrow_mul, e,
    show C.arrow y y (C.one y) = C.idArrow y from rfl, W.applyContext_idArrow,
      DualPair.traceWithInsertion_point,
    v.traceStroke hy k n] at w
  apply B.endStroke_injective
  change B.endStroke (L (W.act a (g' ⋄ f))) = _
  rw [← l, B.endStroke_smul]
  exact w

namespace AdditiveTrace
variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z] [Module ℂ V] [Module ℂ Z]
    {T : ClosedTerm X True u → V} {x y : ClosedTerm X True u}

lemma like (t : AdditiveTrace C T) (h : Nonempty (C.iso x y)) : T x = T y := by
  obtain ⟨v⟩ := h
  obtain ⟨_, e, h⟩ := t x
  have m := h y v.val v.inv _ _ v.degree v.inv_degree v.inverse_laws.1
  rwa [v.inverse_laws.2, e, koszulSign_zero, one_smul] at m

end AdditiveTrace

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

lemma OrderedTriple.directPath_empty (t : OrderedTriple) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X]
    (X : Labels) (g : Prop) :
    t.directPath g (empty X True U.cylinder) = TermPath.const _ _ (empty X True U.cylinder) := by
  refine TermPath.ext (funext fun p => markedWire_ext ?_)
  rw [OrderedTriple.directPath, movingWindowPath_markedWire, markedWire_empty, MarkedWire.push_zero]
  exact (markedWire_empty X g U.cylinder).symm

def vacuumDuals (C : Interpretation X) (t : OrderedTriple) (U : Manifold.Collars.OrientedManifold 2)
    [Nonempty U.X] :
    DualPair C t (empty X True U.cylinder) where
  spectator := empty X True U.cylinder
  eta := C.idArrow (empty X True U.cylinder)
  eps := C.idArrow (empty X True U.cylinder)
  birth := by rw [WindowPair.pair_empty]; exact C.route_idArrow _
  death := by rw [WindowPair.pair_empty]; exact C.route_idArrow _
  degree := 0
  homDegree_zero := rfl
  grade_eta := C.grade_idArrow _
  grade_eps := by rw [neg_zero]; exact C.grade_idArrow _

lemma vacuum_snake_identity (D : Transport W g) (t : OrderedTriple)
    (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    (vacuumDuals C t U).SnakeIdentity D := by
  rw [DualPair.SnakeIdentity, OrderedTriple.directPath_empty, D.transportId_const, DualPair.snake,
      OrderedTriple.zigzag]
  change W.applyContext _ (C.idArrow _) * W.applyContext _ (C.idArrow _) = _
  rw [W.applyContext_idArrow, W.applyContext_idArrow, t.after_empty, t.before_empty,
      Window.up_empty, Window.up_empty]
  exact (C.route_idArrow _).after

lemma SweepRegion.sweepPath_empty (B : SweepRegion X U s) (g : Prop)
    (h : B.admissibleInterval t.hull) :
    B.sweepPath h (empty X True U.cylinder) (AdmissibleSweepTerm.empty (g := g)) =
      TermPath.const _ _ B.background := by
  refine TermPath.ext (funext fun p => markedWire_ext ?_)
  rw [sweepPath_markedWire, Window.up_empty, markedWire_empty, markedWire_empty, MarkedWire.push_zero,
      add_zero, add_zero]
  rfl

lemma BackgroundSlot.fill_empty {c : Sweep.Slots U M} {b}
    (p : BackgroundSlot (X := X) (s := s) c b i) :
    p.slot.fill (empty X True _) = b := p.add_empty

lemma vacuum_trace (D : Transport W g) (B : SweepRegion X U s) (h : B.admissibleInterval t.hull) :
    (vacuumDuals C t U).traceStroke D B h AdmissibleSweepTerm.empty = C.idArrow B.background := by
  rw [DualPair.traceStroke, DualPair.enter, DualPair.sweepArrow, DualPair.exit]
  change W.applyContext _ (C.idArrow _) * D.transportId (B.sweepPath h (empty ..) _) *
    W.applyContext _ (C.idArrow _) = _
  rw [W.applyContext_idArrow, W.applyContext_idArrow, BackgroundSlot.fill_empty,
      BackgroundSlot.fill_empty, B.sweepPath_empty,
    D.transportId_const, (C.route_idArrow _).after, (C.route_idArrow _).after]

variable {B : SweepRegion X U s} {D : Transport W g}

lemma TraceExists.empty (v : TraceExists D B) :
    sweepTrace D B (empty X True U.cylinder) = 1 := by
  obtain ⟨t, h⟩ := v.exists_gap
  apply B.endStroke_injective
  rw [← v.traceStroke AdmissibleSweepTerm.empty h (vacuum_snake_identity D t U), vacuum_trace,
      B.endStroke_one]

lemma SweepRegion.region (B : SweepRegion X U s) (i) :
    (B.slots.window i).support ≤ diagonalSupport (range B.annularChart.f) :=
  diagonalSupport_mono (B.annularChart.subset i)

lemma TraceExists.admissibleStep (v : TraceExists D B)
    {z : ClosedTerm X True (vacuumStrip U)} (hz : B.Allows g z) :
    ∃ a, AdmissibleStep D B.portless (diagonalSupport (range B.annularChart.f)) 0 a ∧
      B.endStroke (sweepTrace D B z) ∈ a := by
  obtain ⟨t, h⟩ := v.exists_gap
  obtain ⟨A, m⟩ := v.hasDuals t z
  rw [← v.traceStroke hz h m]
  let G := B.stepContext D
  have a := (G.start_admissibleStep A).mono (B.region _)
  have b := (G.transportStep_admissible h.admissibleInterval.long.span z).mono (B.region _)
  have c := (G.stop_admissibleStep A).mono (B.region _)
  exact ⟨_, (c.left b).left a, A.traceStroke_mem ..⟩

/-- Distinct strips commute. -/
lemma TraceExists.apart {V : Manifold.Collars.OrientedManifold 2} [Nonempty V.X]
    {F : SweepRegion X V s}
    (v : TraceExists D B) (w : TraceExists D F) (e : B.background = F.background)
    (d : Disjoint (range B.annularChart.f) (range F.annularChart.f))
    {z : ClosedTerm X True (vacuumStrip U)} (hz : B.Allows g z)
    {y : ClosedTerm X True (vacuumStrip V)} (hy : F.Allows g y) :
    B.endStroke (sweepTrace D B z) * F.endStroke (sweepTrace D F y) =
      F.endStroke (sweepTrace D F y) * B.endStroke (sweepTrace D B z) := by
  obtain ⟨_, a, m⟩ := v.admissibleStep hz
  obtain ⟨_, b, n⟩ := w.admissibleStep hy
  refine Step.unique _ (Step.mul_mem m n e) ?_ e.symm
  rw [(a.commutesUpTo_left b (Separated.boxes B.annularChart.pos.regular.isOpenMap.isOpen_range
    F.annularChart.pos.regular.isOpenMap.isOpen_range d)).comm]
  exact Step.mul_mem n m e.symm

end Sweep

end

end OAI.Geometry.ExoticSphere
