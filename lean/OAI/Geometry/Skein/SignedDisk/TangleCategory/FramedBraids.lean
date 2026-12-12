import OAI.Geometry.Skein.SignedDisk.TangleCategory.ElementaryCrossings
import OAI.Geometry.Skein.WeightedTangle.BraidRelations
import OAI.Geometry.Skein.WeightedTangle.Crossing.Endpoints
import OAI.Geometry.Skein.WeightedTangle.DiskEquivalence

/-!
Regular braid diagrams compute the shifted objects for crossings, connectors and twists.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open WeightedTangle WeightedTangle.Crossing WeightedTangle.DiskComparison PhasedTangle
open Set Function Manifold.Gluing
open _root_.OAI.Geometry.Skein.Projection.Braid (Diagram Crossing Realizes)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open _root_.OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}
variable {A : OrdinaryTheory} {ι : Type}

lemma tilt_vert :
    0 < (standardFrame vertical) 0 ∧ (standardFrame vertical) 1 = 0 := by
  change 0 < vertical 1 ∧ -(vertical 0) = 0
  simp [vertical]

theorem keys_exist [Finite ι] {r : Crossing.EndpointConfig ι} (h : r.InStandardPosition) :
    Nonempty (Ordered r.spots) := by
  let y := yc ∘ r.pt
  obtain ⟨k, z, hz, eq⟩ : ∃ (k : ℕ) (z : Fin k → ℝ), StrictMono z ∧ range z = range y :=
    ⟨_, _, ((Set.finite_range y).toFinset.orderEmbOfFin rfl).strictMono, by simp⟩
  choose g hg using fun i => eq.subset (mem_range_self i)
  have s : Surjective g := by
    intro i
    obtain ⟨j, e⟩ := eq.symm.subset (mem_range_self i)
    exact ⟨j, h.sep ((hg j).trans e)⟩
  refine ⟨⟨_, r.pt ∘ g, ?_, ?_, ?_⟩⟩

  · intro x
    rw [range_comp, s.range_eq, image_univ]
    exact (Set.finite_range _).mem_toFinset
  · rw [show yc ∘ r.pt ∘ g = z from funext hg]
    exact hz
  · intro x m
    let b := (Set.finite_range _).mem_toFinset.mp m
    change 0 < ((r.points b.choose).frame vertical) 0 ∧ ((r.points b.choose).frame vertical) 1 = 0
    rw [show _ = standardFrame from h.standard b.choose]
    exact tilt_vert

def keys [Finite ι] {r : Crossing.EndpointConfig ι} (h : r.InStandardPosition) : OrderedConfig :=
  ⟨r.spots, (keys_exist h).some⟩

abbrev wayOf (x : DecoratedTangle (BoundaryData p q)) : DiskTangle p q := x.tangle

lemma shows_tracks {x : DecoratedTangle (BoundaryData p q)} {a : Crossing.Braid ι}
    (h : Crossing.Realizes x a) : WayTracks (wayOf x) a.plot := by
  intro t
  ext y
  constructor
  · rintro ⟨v, m, rfl⟩
    obtain ⟨i, rfl⟩ := (h.support t v).mp m
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, (h.support t _).mpr ⟨i, rfl⟩, rfl⟩

lemma upright_of_blackboardFraming {x : DecoratedTangle (BoundaryData p q)} {a : Crossing.Braid ι}
    (h : Crossing.Realizes x a) (b : a.Standard) :
    (tangleEquiv (wayOf x)).toTangle.BlackboardFramed := by
  apply upright
  rintro ⟨y, t⟩ m
  obtain ⟨i, rfl⟩ := (h.support t y).mp m
  change 0 < (frame x _ (vertical, 0)) 0
  rw [h.eval]
  change 0 < ((a.strands i).jet t.val (vertical, 0)) 0
  rw [Strand.jet_transverse, show _ = standardFrame from b i _]
  exact tilt_vert.1

section
variable {P Q : Lee.Diagram.OrientedBoundary} {w : Word P Q}

lemma width_nil (h : Projection.Braid.Realizes w []) : ResolutionCube.width w = 0 := by
  cases h; rfl

lemma word_single {k e} (h : Projection.Braid.Realizes w [(k, e)]) :
    ∃ s, w = Word.cons s (.nil _) ∧ kind s = .inr e ∧ offset s = k := by
  generalize eq : [(k, e)] = l at h
  cases h with
  | nil => cases eq
  | cross _ _ _ _ _ n =>
    cases eq
    cases n
    exact ⟨_, rfl, rfl, rfl⟩

end

variable {k : ℕ} {x y z : DecoratedTangle (BoundaryData p q)}

def triple (x y z : DecoratedTangle (BoundaryData p q)) :
    Option Bool → DecoratedTangle (BoundaryData p q)
  | none => z
  | some false => x
  | some true => y

abbrev tangleTriple (x y z : DecoratedTangle (BoundaryData p q)) : Option Bool → DiskTangle p q :=
  wayOf ∘ triple x y z

private lemma branches (h : Crossing.CrossingTriple ι k x y z) (e : Option Bool) :
    HasCrossing ι k e (triple x y z e) := by
  rcases e with (_|(_|_))
  · exact h.nil
  · exact h.neg
  · exact h.pos

theorem crossingTriple (h : Crossing.CrossingTriple ι k x y z) :
    TangleCategory.CrossingTriple (tangleTriple x y z) k where
  upright e := by
    obtain ⟨_, i, j, _⟩ := branches h e
    exact upright_of_blackboardFraming i j
  braid e := by
    obtain ⟨_, i, _, r⟩ := branches h e
    exact crossingList_way_braid r (shows_tracks i)
  flat := by
    obtain ⟨_, i, _, r⟩ := h.nil
    obtain ⟨w, n, l⟩ := crossingList_way r (shows_tracks i)
    exact ⟨w, n, width_nil l⟩
  exists_singleCrossing e := by
    obtain ⟨_, i, _, r⟩ := branches h (some e)
    obtain ⟨w, n, l⟩ := crossingList_way r (shows_tracks i)
    obtain ⟨s, rfl, d⟩ := word_single (k := k) (e := e) l
    exact ⟨s, n, d⟩

variable (H : DiskEquivalence V A)

lemma realization_like (x : DecoratedTangle (BoundaryData p q)) :
    (A.tangleCategory x).Isomorphic ((H.comparison ⟨x⟩).obj (V.obj (wayOf x))) (A.tangleObj x) := by
  have h := H.actual (wayOf x)
  unfold tangleTerm at h
  rw [show unphasedDecoratedTangle _ (wayOf x) = x from DecoratedTangle.unphased_ext rfl] at h
  exact h

variable [FramingLaws] [BraidsAreBricks]
variable (G : FramingComparison V)
include H G

lemma tree (h : Crossing.CrossingTriple ι k x y z) :
    (A.tangleCategory x).AdmitsCrossing (A.tangleObj x) (A.tangleObj y) (A.tangleObj z) := by
  have b := crossingTriple h
  obtain ⟨u⟩ := b.smoothings
  obtain ⟨c⟩ := b.crossingTriangle G u
  have d := c.map (H.comparison ⟨x⟩) (H.ff _)
  exact ⟨_, ⟨d.iso (realization_like H x).some (realization_like H y).some
        (realization_like H z).some
    (.refl ..)⟩⟩

theorem has_ordered_connectors : A.CrossingTriangles :=
  fun _ s _ _ _ _ h =>
    tree (p := keys (s false)) (q := keys (s true)) H G h

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open WeightedTangle WeightedTangle.Crossing WeightedTangle.DiskComparison PhasedTangle
open Set Function Manifold.Gluing
open _root_.OAI.Geometry.Skein.Projection.Braid (Diagram Crossing Realizes)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open _root_.OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

lemma standardCrossing_crossingTriple : TangleCategory.CrossingTriple
    (fun e => ((resolution e).tangle : standardEnds.DiskTangle)) 0 := by
  have h : (fun e => ((resolution e).tangle : standardEnds.DiskTangle)) =
      tangleTriple (resolution (some false)) (resolution (some true)) (resolution none) := by
    funext e
    rcases e with (_|(_|_)) <;> rfl
  rw [h]
  exact crossingTriple (crossingTriple_standardFraming minus plus minus_neg plus_pos)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open WeightedTangle WeightedTangle.Crossing WeightedTangle.DiskComparison PhasedTangle
open Set Function Manifold.Gluing
open _root_.OAI.Geometry.Skein.Projection.Braid (Diagram Crossing Realizes)
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open _root_.OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}
variable {A : OrdinaryTheory} {ι : Type}

variable [FramingLaws]
variable {x y : DecoratedTangle (BoundaryData p p)} {a : Crossing.Braid ι}

lemma tangleValue_unit (G : FramingComparison V) (H : DiskEquivalence V A)
    (h : Crossing.Realizes x a)
    (r : Projection.Braid.Diagram a.plot []) (b : a.Standard) :
    (A.tangleCategory x).Isomorphic ((H.comparison ⟨x⟩).obj (unitComplex _ _)) (A.tangleObj x) := by
  obtain ⟨_, n, l⟩ := crossingList_way r (shows_tracks h)
  have i :=
    G.flatIso (upright_of_blackboardFraming h b) n (width_nil l) (hasSmoothingType_through 0 _)
  exact CategoryTheory.BigradedDG.Morita.BundledCategory.Isomorphic.trans
    ⟨i.map (H.comparison ⟨x⟩).underlying⟩ (realization_like H x)

omit [FramingLaws] in
lemma tangleValue_regrade (G : FramingComparison V) (H : DiskEquivalence V A)
    (u : (A.tangleCategory x).Isomorphic ((H.comparison ⟨x⟩).obj (unitComplex _ _)) (A.tangleObj x))
    (h : Crossing.Realizes y a) (r : Projection.Braid.Diagram a.plot []) :
    ∃ q : ℤ, Nonempty ((A.tangleCategory x).ShiftedIso (A.tangleObj x) (A.tangleObj y) (0, q)) := by
  obtain ⟨_, n, l⟩ := crossingList_way r (shows_tracks h)
  have t := G.flat n (width_nil l) (hasSmoothingType_through 0 _)
  let w := (u.some.symm.change.trans (t.map (H.comparison ⟨x⟩))).trans
    (realization_like H y).some.change
  refine ⟨-(tangleEquiv (wayOf y)).framingIndex, ⟨?_⟩⟩
  simpa only [add_zero, zero_add] using w

omit [FramingLaws] in
lemma tangleValue_pure [BraidsAreBricks] (G : FramingComparison V) (H : DiskEquivalence V A)
    {cs} (h : Crossing.Realizes x a) (r : Projection.Braid.Diagram a.plot cs) :
    CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd
      (A.tangleObj x) := by
  have b := G.braid_pure (crossingList_way_braid r (shows_tracks h))
  have c :=
    (CategoryTheory.BigradedDG.Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd.map_iff
        (H.comparison ⟨x⟩) (H.ff _ _ _)).mpr b
  exact c.iso (realization_like H x).some

theorem twistRelation [BraidsAreBricks] (G : FramingComparison V) (H : DiskEquivalence V A) :
    A.TwistRelation where
  through := tangleValue_pure (p := keys SingleStrand.inStandardPosition) G H (.through _) (row_free SingleStrand.inStandardPosition)
  shiftedByTwist t :=
    tangleValue_regrade G H
      (tangleValue_unit (p := keys SingleStrand.inStandardPosition) G H
        (.through _) (row_free SingleStrand.inStandardPosition) (row_standard SingleStrand.inStandardPosition))
      (SingleStrand.realizes t) ((SingleStrand.twistedBraid t).crossingList_free (fun _ _ _ _ => Subsingleton.elim _ _))

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
