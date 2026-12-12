import OAI.Geometry.Skein.SignedDisk.MovieMap.Endpoints
import OAI.Geometry.Skein.SignedMovie.PushOff

/-!
The blackboard condition at the ends of a tangle defines the boundary convention for the framing
index.
-/

namespace OAI.Geometry.Skein.SignedDisk.Framing

noncomputable section

open Projection
open Set
variable (L : FramedCurve)

def under : Set (Space × Space) :=
  {p | p.1 ∈ L.support ∧ p.2 ∈ L.support ∧ p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.1 ∧
    p.2.2.2 < p.1.2.2}

def crossing (p : Space × Space) : ℤ :=
  let x := tangent (L.conormal p.1)
  let y := tangent (L.conormal p.2)
  if 0 < x.1*y.2.1-y.1*x.2.1 then 1 else -1

def writhe : ℤ := ∑ᶠ p : under L, crossing L p.val

structure Track where
  path : ℝ → Space
  cont : ContinuousOn path (Icc 0 1)
  inj : InjOn path (Ico 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, path t ≠ path 1)
  comp : ∃ x ∈ L.support, path '' Icc 0 1 = connectedComponentIn L.support x
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
    HasDerivAt path (a • tangent (L.conormal (path t))) t
  angle : ℝ → ℝ
  liftCont : ContinuousOn angle (Icc 0 1)
  lift : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
    L.conormal (path t) e₃ = (r * Real.cos (angle t), r * Real.sin (angle t))
  windingNumber : ℤ
  diff : angle 0 - angle 1 = 2*Real.pi*windingNumber

structure Tracks where
  n : ℕ
  track : Fin n → Track L
  range : L.support = ⋃ i, (track i).path '' Icc 0 1
  disjoint_paths : Pairwise (fun i j =>
    Disjoint ((track i).path '' Icc 0 1) ((track j).path '' Icc 0 1))

def spin {L : FramedCurve} (t : Tracks L) := writhe L + ∑ i, (t.track i).windingNumber

open scoped Classical in
def omega : ℤ :=
  if h : Nonempty (Tracks L) then spin (Classical.choice h) else 0

end

end OAI.Geometry.Skein.SignedDisk.Framing

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

open Projection
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}

/-- Blue condition on framed points. -/
def BlackboardEnds (s : ConormalField TransversePlane) := ∀ p ∈ support s, Blackboard (s p)

def Tangle.HasBlackboardEnds (X : Tangle A B) :=
  BlackboardEnds X.leftEnd ∧ BlackboardEnds X.rightEnd

def Movie.HasBlackboardEnds (m : Movie X Y) :=
  (∀ t, BlackboardEnds (restrict m.leftEdge t)) ∧ ∀ t, BlackboardEnds (restrict m.rightEdge t)

/-- Leaf between and including feet at x = -1,1 (retain frame function everywhere, not blank in
general). -/
def Tangle.diagramLink (X : Tangle A B) : FramedCurve :=
  ⟨{p | p ∈ support X.field ∧ p.1 ∈ Icc (-1) 1},X.field⟩

open Framing

open _root_.OAI.Geometry.Skein.SignedMovie.Framing (xy det)

structure RegularProjection (L : FramedCurve) : Prop where
  vertical_ne_zero : ∀ p ∈ L.support, L.conormal p e₃ ≠ 0
  cross : ∀ p ∈ L.support, ∀ q ∈ L.support, xy p = xy q → p ≠ q →
    SignedMovie.Framing.det (xy (tangent (L.conormal p))) (xy (tangent (L.conormal q))) ≠ 0

abbrev Tangle.Diagram (X : Tangle A B) :=
  RegularProjection ⟨support X.field, X.field⟩

def Tangle.HasFramingIndex (X : Tangle A B) (n : ℤ) : Prop :=
  ∃ (Y : Tangle A B) (m : Movie X Y),
    m.HasBlackboardEnds ∧ Y.Diagram ∧ omega Y.diagramLink = n

def Tangle.framingIndex (X : Tangle A B) : ℤ :=
  if h : ∃ n, X.HasFramingIndex n then h.choose else 0

class FramingLaws : Prop where
  stable : ∀ {A B} {X Y : Tangle A B} (m : Movie X Y), m.HasBlackboardEnds → X.framingIndex = Y.framingIndex
  diagram : ∀ {A B} {X : Tangle A B}, X.HasBlackboardEnds → X.Diagram →
    Nonempty (Tracks X.diagramLink) ∧ ∀ t : Tracks X.diagramLink, spin t = X.framingIndex
  blackboardFramed : ∀ {A B} {X : Tangle A B}, X.HasBlackboardEnds → X.Diagram →
    (∀ p ∈ support X.field, 0 < (X.field p e₃).1) → X.framingIndex = writhe X.diagramLink
  closed : ∀ X : Tangle nil nil, X.framingIndex = (FramedCurve.mk (support X.field) X.field).framingNumber
  overlays : ∀ {A B C} {X : Tangle A B} {Y : Tangle B C}, X.HasBlackboardEnds → Y.HasBlackboardEnds →
    ∀ e a, (X.stack Y e a).framingIndex = X.framingIndex + Y.framingIndex
  beside : ∀ {A B A' B'} {X : Tangle A B} {Y : Tangle A' B'}, X.HasBlackboardEnds → Y.HasBlackboardEnds →
    ∀ d, (X.pair Y d).framingIndex = X.framingIndex + Y.framingIndex

lemma BlackboardEnds.dot {s : ConormalField TransversePlane} (h : BlackboardEnds s)
    (a : PlanarRescaling) :
    BlackboardEnds (a.dot s) := by
  intro p m
  have f := h _ (a.support_dot.mp m)
  have d : a.inv.D (0, 1) = a.inv.z.radius • ((0, 1) : TransversePlane) := by
    change (a.inv.y.radius * 0, a.inv.z.radius * 1) = _
    rw [mul_zero]
    exact Prod.ext (mul_zero _).symm rfl
  unfold Blackboard
  change 0 < (s (a.read p) (a.inv.D (0, 1))).1 ∧
    (s (a.read p) (a.inv.D (0, 1))).2 = 0
  rw [d, map_smul]
  exact ⟨mul_pos a.inv.z.pos f.1, mul_eq_zero_of_right _ f.2⟩

lemma BlackboardEnds.add {s t : ConormalField TransversePlane} (h : BlackboardEnds s)
    (k : BlackboardEnds t)
    (a : Apart s t) : BlackboardEnds (s+t) := by
  intro p m
  rw [a.union] at m
  rcases m with m|m
  · rw [a.fst m]; exact h _ m
  · rw [a.snd m]; exact k _ m

lemma HasBoundary.blackboardEnds_nil {s : ConormalField TransversePlane} (h : HasBoundary s nil) :
    BlackboardEnds s := by
  intro p m
  obtain ⟨_, h, _⟩ := h; rw [h] at m
  obtain ⟨i, _⟩ := m
  exact Fin.elim0 i

lemma BasedTangle.hasBlackboardEnds {p q} (X : BasedTangle p q) : X.toTangle.HasBlackboardEnds := by
  rw [Tangle.HasBlackboardEnds, X.lhs, X.rhs]
  exact ⟨p.hasBlackboardEnds, q.hasBlackboardEnds⟩

lemma BasedMovie.hasBlackboardEnds {p q} {X Y : BasedTangle p q} (m : BasedMovie X Y) :
    m.toMovie.HasBlackboardEnds := by
  rw [Movie.HasBlackboardEnds, m.lhs, m.rhs]
  exact ⟨fun _ => p.hasBlackboardEnds, fun _ => q.hasBlackboardEnds⟩

lemma Tangle.hasBlackboardEnds_closed (X : Tangle nil nil) : X.HasBlackboardEnds :=
  ⟨X.west.blackboardEnds_nil, X.east.blackboardEnds_nil⟩

lemma Isotopy.hasBlackboardEnds_iff (m : MovieMap.Isotopy X Y) :
    m.toMovie.HasBlackboardEnds ↔ ∀ t, (m.step t).HasBlackboardEnds :=
  forall_and.symm

namespace Tangle.HasBlackboardEnds

lemma place (h : X.HasBlackboardEnds) (a : PlanarRescaling) : (X.place a).HasBlackboardEnds :=
  ⟨h.1.dot a, h.2.dot a⟩

lemma fit (h : X.HasBlackboardEnds) (a : Subinterval) : (X.fit a).HasBlackboardEnds := by
  rw [Tangle.HasBlackboardEnds, X.fit_w, X.fit_e]; exact h

lemma stack {U : Tangle B C} (h : X.HasBlackboardEnds) (k : U.HasBlackboardEnds) (e a) :
    (X.stack U e a).HasBlackboardEnds := by
  rw [Tangle.HasBlackboardEnds, X.stack_w, X.stack_e]
  exact ⟨h.1, k.2⟩

lemma pair {U : Tangle A' B'} (h : X.HasBlackboardEnds) (k : U.HasBlackboardEnds) (d) :
    (X.pair U d).HasBlackboardEnds :=
  ⟨h.1.add k.1 (d.apart.edge (-1)), h.2.add k.2 (d.apart.edge 1)⟩

lemma still (h : X.HasBlackboardEnds) : X.still.HasBlackboardEnds :=
  ⟨fun _ => h.1, fun _ => h.2⟩

end Tangle.HasBlackboardEnds

namespace Movie.HasBlackboardEnds

variable {m : Movie X Y}

lemma bot (h : m.HasBlackboardEnds) : X.HasBlackboardEnds := by
  rw [Tangle.HasBlackboardEnds, ← m.wb, ← m.eb]
  exact ⟨h.1 _, h.2 _⟩

lemma top (h : m.HasBlackboardEnds) : Y.HasBlackboardEnds := by
  rw [Tangle.HasBlackboardEnds, ← m.wt, ← m.et]
  exact ⟨h.1 _, h.2 _⟩

lemma stack {U V : Tangle B C} {n : Movie U V} (h : m.HasBlackboardEnds) (k : n.HasBlackboardEnds)
    (e a) :
    (m.stack n e a).HasBlackboardEnds := by
  rw [Movie.HasBlackboardEnds, m.stack_w, m.stack_e]
  exact ⟨h.1, k.2⟩

lemma pair {U V : Tangle A' B'} {n : Movie U V} (h : m.HasBlackboardEnds) (k : n.HasBlackboardEnds)
    (d) :
    (m.pair n d).HasBlackboardEnds :=
  ⟨fun t => (h.1 t).add (k.1 t) ((d.transpose.apart.edge (-1)).edge _),
   fun t => (h.2 t).add (k.2 t) ((d.transpose.apart.edge 1).edge _)⟩

private lemma blackboardEnds_join {s t : ConormalField Space} (mate : Mate s t)
    (h : ∀ x, BlackboardEnds (restrict s x)) (k : ∀ x, BlackboardEnds (restrict t x))
    (a : AdjacentIntervals) (x) : BlackboardEnds (restrict (a.join s t) x) := by
  have cut (v : ConormalField Space) (r : Scale) (l : ∀ p,
      a.join s t (x, p) = r.send v (x, p)) :
      restrict (a.join s t) x = restrict v (r.read x) := by
    rw [← r.restrict_send]
    funext p; unfold restrict; rw [l]
  rcases mate.either a x with e|e
  · rw [cut _ _ e]; exact h _
  · rw [cut _ _ e]; exact k _

lemma cat {n : Movie Y Z} (h : m.HasBlackboardEnds) (k : n.HasBlackboardEnds)
    (a : AdjacentIntervals) :
    (m.cat n a).HasBlackboardEnds :=
  ⟨blackboardEnds_join (m.mate_w n) h.1 k.1 a,
    blackboardEnds_join (m.mate_e n) h.2 k.2 a⟩

end Movie.HasBlackboardEnds

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] {U : J → Tangle A B}

lemma Tangle.IsFamily.hasBlackboardEnds_segmentIsotopy (p : Tangle.IsFamily U)
    (h : ∀ i, (U i).HasBlackboardEnds) (x y) :
    (p.segmentIsotopy x y).toMovie.HasBlackboardEnds := by
  rw [Isotopy.hasBlackboardEnds_iff]
  intro t; rw [p.step_segmentIsotopy]; exact h _

lemma Isotopy.hasBlackboardEnds_rev (m : MovieMap.Isotopy X Y) (h : m.toMovie.HasBlackboardEnds) :
    m.rev.toMovie.HasBlackboardEnds :=
  m.steps.hasBlackboardEnds_segmentIsotopy ((m.hasBlackboardEnds_iff).mp h) 1 (-1)

variable [FramingLaws]

lemma Movie.HasBlackboardEnds.framingIndex_eq {m : Movie X Y} (h : m.HasBlackboardEnds) :
    X.framingIndex = Y.framingIndex :=
  FramingLaws.stable m h

lemma BasedMovie.framingIndex_eq {p q} {X Y : BasedTangle p q} (m : BasedMovie X Y) :
    X.toTangle.framingIndex = Y.toTangle.framingIndex :=
  m.hasBlackboardEnds.framingIndex_eq

lemma Tangle.IsFamily.framingIndex_eq (p : Tangle.IsFamily U) (h : ∀ i, (U i).HasBlackboardEnds)
    (x y) :
    (U x).framingIndex = (U y).framingIndex :=
  (p.hasBlackboardEnds_segmentIsotopy h x y).framingIndex_eq

namespace Tangle.HasBlackboardEnds

lemma framingIndex_diagram (h : X.HasBlackboardEnds) (d : X.Diagram) :
    Nonempty (Tracks X.diagramLink) ∧ ∀ t : Tracks X.diagramLink, spin t = X.framingIndex :=
  FramingLaws.diagram h d

lemma framingIndex_blackboardFramed (h : X.HasBlackboardEnds) (d : X.Diagram)
    (u : ∀ p ∈ support X.field, 0 < (X.field p e₃).1) :
    X.framingIndex = writhe X.diagramLink :=
  FramingLaws.blackboardFramed h d u

lemma framingIndex_stack {U : Tangle B C} (h : X.HasBlackboardEnds) (k : U.HasBlackboardEnds)
    (e a) :
    (X.stack U e a).framingIndex = X.framingIndex + U.framingIndex :=
  FramingLaws.overlays h k e a

lemma framingIndex_pair {U : Tangle A' B'} (h : X.HasBlackboardEnds) (k : U.HasBlackboardEnds) (d) :
    (X.pair U d).framingIndex = X.framingIndex + U.framingIndex :=
  FramingLaws.beside h k d

lemma framingIndex_place (h : X.HasBlackboardEnds) (a : PlanarRescaling) :
    (X.place a).framingIndex = X.framingIndex := by
  have e := (X.plot_const.place (a.blend_plot .one)).framingIndex_eq
    (fun _ => h.place _) (-1) 1
  simpa only [PlanarRescaling.blend_left, PlanarRescaling.blend_right, X.place_one] using e

end Tangle.HasBlackboardEnds

lemma Tangle.framingIndex_closed (X : Tangle nil nil) :
    X.framingIndex = (FramedCurve.mk (support X.field) X.field).framingNumber :=
  FramingLaws.closed X

lemma Ends.framingIndex_strand (p : Ends A) (h : BlackboardEnds p.field) :
    p.strand.framingIndex = 0 := by
  have b : p.strand.HasBlackboardEnds := ⟨h, h⟩
  have e := b.framingIndex_stack b rfl .mid
  have c : p.strand.stack p.strand rfl .mid = p.strand :=
    Tangle.ext (AdjacentIntervals.mid.join_productRegion_l p.field (productRegion p.field))
  rw [c] at e
  omega

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
