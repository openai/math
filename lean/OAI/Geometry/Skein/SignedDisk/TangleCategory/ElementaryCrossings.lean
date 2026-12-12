import OAI.Geometry.Skein.SignedDisk.MovieMap.CrossingSigns
import OAI.Geometry.Skein.SignedDisk.TangleCategory.FramingComparison

/-!
A through tangle and its two signed crossings give a triple of elementary diagrams with their
framing shifts.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}

namespace FramingComparison

private lemma grade_inv {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {x y : S}
    {f : S.cohomology x y} {g d}
    (e : CategoryTheory.BigradedDG.Morita.AreInverses f g)
      (h : CategoryTheory.BigradedDG.Morita.Homogeneous d f) :
      CategoryTheory.BigradedDG.Morita.Homogeneous (-d) g := by
  have u : CategoryTheory.BigradedDG.Morita.Homogeneous (-d+d) (S.underlying.one y) := by rw [neg_add_cancel]; exact S.underlying.one_degree y
  obtain ⟨a, ha, r⟩ := u.exists_lift (S.underlying.mul f) (fun {_ _} k => by rw [add_comm]; exact h.mul k)
    ⟨g, e.1⟩
  have eq : a = g := by
    rw [← CategoryTheory.BigradedDG.Morita.id_cohomComp a, ← e.2,
        CategoryTheory.BigradedDG.Morita.cohomComp_assoc, r,
        CategoryTheory.BigradedDG.Morita.cohomComp_id]
  exact eq ▸ ha

variable (G : FramingComparison V)

def tangleShift (a : DiskTangle p q) :
    (webSector.field p q).ShiftedIso (reducedTangle (tangleEquiv a)) (V.obj a)
      (0, -(tangleEquiv a).framingIndex) where
  val := G.shiftMap a
  inv := (G.inv_shiftMap a).choose
  gr := G.gr_shiftMap a
  grInv := grade_inv ((G.inv_shiftMap a).choose_spec) (G.gr_shiftMap a)
  cancel := (G.inv_shiftMap a).choose_spec

variable {a : DiskTangle p q} {x : Word p.orderedDiagram.boundary q.orderedDiagram.boundary}

private def prepend {S : CategoryTheory.BigradedDG.Morita.BundledCategory} {l m r : S} {d}
    (i : S.Iso l m) (j : S.ShiftedIso m r d) : S.ShiftedIso l r d :=
  { i.change.trans j with
    gr := by simpa only [zero_add,add_zero] using (i.change.trans j).gr
    grInv := by simpa only [zero_add,add_zero] using (i.change.trans j).grInv }

def diagramShift (n : ReadsWord (tangleEquiv a).toTangle x) :
    (webSector.field p q).ShiftedIso (ResolutionCube.reduce (structureData.cube x)) (V.obj a)
      (0, -(tangleEquiv a).framingIndex) :=
  prepend (reduceIso n.diagramIso) (G.tangleShift a)

section
variable {A B : Lee.Diagram.OrientedBoundary}

private def Reads (x : Word A B) (k : ℕ) (g : SmoothingType) : Prop :=
  (∃ w : Web (MovieMap.boundaryDegree A) (MovieMap.boundaryDegree B),
      HasSmoothingType k g w.diagram) ∧
  ∀ {w : Web (MovieMap.boundaryDegree A) (MovieMap.boundaryDegree B)},
    HasSmoothingType k g w.diagram →
    (WebComplexes .special (MovieMap.boundaryDegree A) (MovieMap.boundaryDegree B)).Isomorphic
      (webObject _ w) (ResolutionCube.reduce (structureData.cube x))

private lemma reads_of_leaf {x : Word A B} {k g}
    (l : SingleWeb (structureData.cube x) k g) : Reads x k g := by
  refine ⟨⟨_, l.hasSmoothingType⟩, ?_⟩
  intro w h
  exact (h.like l.hasSmoothingType).trans
    ⟨(CategoryTheory.TwistedComplex.componentIso reduceBase l.web).iso.trans (reduceIso l.layout.symm.iso)⟩

private lemma reads_flat (k : ℕ) {x : Word A B} (h : ResolutionCube.width x = 0) :
    Reads x k .straight := by
  cases x with
  | nil _ =>
    exact reads_of_leaf ⟨_, (structureData.unitIso _).symm, hasSmoothingType_through ..⟩
  | cons => simp at h

lemma flat_web (k : ℕ) {x : Word A B} (h : ResolutionCube.width x = 0) :
    ∃ w : Web (MovieMap.boundaryDegree A) (MovieMap.boundaryDegree B),
      HasSmoothingType k .straight w.diagram :=
  (reads_flat k h).1

end

variable {w : Web (MovieMap.boundaryDegree p.orderedDiagram.boundary)
    (MovieMap.boundaryDegree q.orderedDiagram.boundary)} {k : ℕ}
variable {s : Lee.Diagram.Step p.orderedDiagram.boundary q.orderedDiagram.boundary} {b e : Bool}

def flat (n : ReadsWord (tangleEquiv a).toTangle x) (h : ResolutionCube.width x = 0)
    (hw : HasSmoothingType k .straight w.diagram) :
    (webSector.field p q).ShiftedIso (webObject _ w) (V.obj a) (0, -(tangleEquiv a).framingIndex) :=
  prepend ((reads_flat k h).2 hw).some (G.diagramShift n)

include G

theorem crossingCone (n : ReadsWord (tangleEquiv a).toTangle (.cons s (.nil _)))
    (h : kind s = .inr e)
    (u : SmoothingPair (MovieMap.boundaryDegree p.orderedDiagram.boundary)
        (MovieMap.boundaryDegree q.orderedDiagram.boundary) (offset s)) :
    (webSector.field p q).ShiftedCone (V.obj a) (u.complex e)
      (fun i => (0, -(tangleEquiv a).framingIndex) + SmoothingPair.raw (matchBit s) i) :=
  crossingCone_step h (G.diagramShift n) u

theorem crossing_shiftedCone (n : ReadsWord (tangleEquiv a).toTangle (.cons s (.nil _))) (h : kind s = .inr e)
    (u : SmoothingPair (MovieMap.boundaryDegree p.orderedDiagram.boundary)
        (MovieMap.boundaryDegree q.orderedDiagram.boundary) (offset s))
    (hFraming : (tangleEquiv a).framingIndex = SmoothingPair.writhe (matchBit s)) :
    (webSector.field p q).ShiftedCone (V.obj a) (u.complex e) (SmoothingPair.shift (matchBit s)) :=
  crossingCone_shifted h (hFraming ▸ G.diagramShift n) u

end FramingComparison

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TangleCategory
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Set

class BraidsAreBricks : Prop where
  scalar {p q : Boundary} (x : BasedTangle p q) :
    (∀ t, TransverseSlice x.field t) → Generators.BrickAtBothBases x

/-- Lift of upright condition from the open region of a `DiskTangle` to the rod. -/
lemma upright (a : DiskTangle p q)
    (h : ∀ z ∈ TangleCategory.support a.w, 0 < (a.w z (vertical, 0)) 0) :
    (tangleEquiv a).toTangle.BlackboardFramed := by
  let r := tangleEquiv a
  rintro ⟨x, v⟩ m
  by_cases d : x ∈ Ioo (-1) 1
  · let t : Ioo (-1 : ℝ) 1 := ⟨x, d⟩
    obtain ⟨y,rfl⟩ := show v ∈ range plateCoords by rw [plateCoords_range]; exact r.inDisk m
    have b : (y, t) ∈ TangleCategory.support a.w := by
      rw [← strand_crop a]
      exact (boxChart.crop_mark ..).mpr m
    change 0 < ((tangleEquiv a).field (t.val, plateCoords y) (0, 0, 1)).1
    rw [← planeEquiv_vertical, strand_frame]
    exact h _ b
  obtain ⟨_, g, l, s⟩ := r.tangleFamily.productEnds
  change 0 < (r.field (x, v) (0, 0, 1)).1
  rcases not_and_or.mp d with i | i
  · have e := l 0 _ ((not_lt.mp i).trans_lt (neg_lt_neg g))
    rw [e.apply]
    exact (r.hasBlackboardEnds.1 _ (e.mem.mp m)).1
  · have e := s 0 _ (g.trans_le (not_lt.mp i))
    rw [e.apply]
    exact (r.hasBlackboardEnds.2 _ (e.mem.mp m)).1

namespace FramingComparison

variable (G : FramingComparison V) {a : DiskTangle p q} {k : ℕ}

include G in
lemma braid_pure [BraidsAreBricks] (h : ∀ t, TransverseSlice (tangleEquiv a).field t) :
    Crossing.SimpleDegreeZeroEnd (V.obj a) := by
  obtain ⟨n, bd, line⟩ := (BraidsAreBricks.scalar _ h).2
  exact Crossing.SimpleDegreeZeroEnd.shiftedIso
    ⟨(webSector.field p q).underlying.one_degree _, n, fun g => line _ g, fun g => bd _ _ g⟩
    (G.tangleShift a)

variable [FramingLaws]
variable {w : Web (MovieMap.boundaryDegree p.orderedDiagram.boundary)
    (MovieMap.boundaryDegree q.orderedDiagram.boundary)}

def flatIso {x : Word p.orderedDiagram.boundary q.orderedDiagram.boundary}
    (u : (tangleEquiv a).toTangle.BlackboardFramed)
    (n : ReadsWord (tangleEquiv a).toTangle x) (l : ResolutionCube.width x = 0)
    (hw : HasSmoothingType k .straight w.diagram) :
    (webSector.field p q).Iso (webObject _ w) (V.obj a) := by
  refine ShiftedIso.iso ?_
  simpa only [n.framingIndex_flat (tangleEquiv a).hasBlackboardEnds u l, neg_zero] using! G.flat n l
    hw

variable {s : Lee.Diagram.Step p.orderedDiagram.boundary q.orderedDiagram.boundary} {e : Bool}

include G in
theorem blackboard_shiftedCone (u : (tangleEquiv a).toTangle.BlackboardFramed)
    (n : ReadsWord (tangleEquiv a).toTangle (.cons s (.nil _))) (h : kind s = .inr e)
    (z : SmoothingPair (MovieMap.boundaryDegree p.orderedDiagram.boundary)
        (MovieMap.boundaryDegree q.orderedDiagram.boundary) (offset s)) :
    (webSector.field p q).ShiftedCone (V.obj a) (z.complex e) (SmoothingPair.shift (matchBit s)) :=
  G.crossing_shiftedCone n h z (n.framingIndex_cross (tangleEquiv a).hasBlackboardEnds u h)

end FramingComparison

structure CrossingTriple (a : Option Bool → DiskTangle p q) (k : ℕ) : Prop where
  upright (i) : (tangleEquiv (a i)).toTangle.BlackboardFramed
  braid (i t) : TransverseSlice (tangleEquiv (a i)).field t
  flat : ∃ x, ReadsWord (tangleEquiv (a none)).toTangle x ∧ ResolutionCube.width x = 0
  exists_singleCrossing (e : Bool) : ∃ s,
    ReadsWord (tangleEquiv (a (some e))).toTangle (.cons s (.nil _)) ∧
    kind s = .inr e ∧ offset s = k

section

private lemma same {A B : Lee.Diagram.OrientedBoundary} {x : Word A B} (h : ResolutionCube.width x = 0) :
    A = B := by
  cases x with
  | nil => rfl
  | cons => simp at h

lemma matches_of_same {A B : Lee.Diagram.OrientedBoundary} {s : Lee.Diagram.Step A B} {e : Bool}
    (h : A = B) (i : kind s = .inr e) :
    matchBit s = e := by
  cases s with
  | cup | cap => contradiction
  | cross j _ x y t =>
    cases i
    cases h
    have k := congrFun t j.top
    simp only [Function.comp, Lee.Diagram.Permutation.swap_top] at k
    rw [match_cross]
    exact ite_eq_left k

end

namespace CrossingTriple

variable {a : Option Bool → DiskTangle p q} {k : ℕ}

lemma boundary_eq (b : CrossingTriple a k) :
    p.orderedDiagram.boundary = q.orderedDiagram.boundary :=
  same b.flat.choose_spec.2

lemma smoothings (b : CrossingTriple a k) :
    Nonempty (SmoothingPair (MovieMap.boundaryDegree p.orderedDiagram.boundary)
        (MovieMap.boundaryDegree q.orderedDiagram.boundary) k) := by
  obtain ⟨_, _, i, rfl⟩ := b.exists_singleCrossing false
  exact smoothingPair_exists i

variable [FramingLaws] (G : FramingComparison V)
variable (z : SmoothingPair (MovieMap.boundaryDegree p.orderedDiagram.boundary)
    (MovieMap.boundaryDegree q.orderedDiagram.boundary) k)
include G

lemma flat_like (b : CrossingTriple a k) :
    (webSector.field p q).Isomorphic (webObject _ z.throughWeb) (V.obj (a none)) := by
  obtain ⟨_, n, h⟩ := b.flat
  exact ⟨G.flatIso (b.upright _) n h z.straight⟩

lemma crossingCone (b : CrossingTriple a k) (e : Bool) :
    (webSector.field p q).ShiftedCone (V.obj (a (some e))) (z.complex e)
      (SmoothingPair.shift e) := by
  obtain ⟨_, n, h, rfl⟩ := b.exists_singleCrossing e
  have g := G.blackboard_shiftedCone (b.upright _) n h z
  rwa [matches_of_same b.boundary_eq h] at g

theorem crossingTriangle [BraidsAreBricks] (b : CrossingTriple a k) :
    Nonempty ((webSector.field p q).Crossing
      (V.obj (a (some false))) (V.obj (a (some true)))
      (V.obj (a none)) (webObject _ z.turnWeb)) := by
  obtain ⟨u⟩ := z.crossingTriangle (e := false)
    (G.braid_pure (b.braid _)) (G.braid_pure (b.braid _))
    (b.crossingCone G z false) (b.crossingCone G z true)
  exact ⟨u.iso (.refl ..) (.refl ..) (b.flat_like G z).some (.refl ..)⟩

end CrossingTriple

end TangleCategory

namespace ResolutionCube
open WebSector
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram
open scoped Matrix Classical

namespace HasSmoothingType
variable {k l n : ℕ}

private lemma tick_bent (i : Position n) {x : Diagram.Resolution (n+2) (n+2)}
    (s : HasSmoothingType i.val .bent x) :
    counts x = turnbackMatrix i := by
  rw [← counts_turnback]
  ext v w
  have e := (s.support v w).trans ((hasSmoothingType_bend i).support v w).symm
  have := s.flat v w
  have := (hasSmoothingType_bend i).flat v w
  omega

lemma bound {x : Diagram.Resolution n n} (s : HasSmoothingType k .bent x) : k + 2 ≤ n := by
  let f : x.State := ⟨fun _ => true, fun _ => true, fun _ => true,
    fun i => by cases x.strands i <;> cases i <;> rfl⟩
  simpa only [leftBoundary_length] using (s.fits f).1.1

lemma adjacent {x y : Diagram.Resolution n n} (s : HasSmoothingType k .bent x)
    (t : HasSmoothingType l .bent y)
    (h : k+1 = l ∨ l+1 = k) :
    HasSmoothingType k .bent ((x ◆ y) ◆ x) := by
  have bk := s.bound
  have bl := t.bound
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  let i : Position m := ⟨k, by omega⟩
  let j : Position m := ⟨l, by omega⟩
  have d : Position.Near i j := h
  have eq : counts ((x ◆ y) ◆ x) = counts x := by
    rw [counts_comp, counts_comp, tick_bent i s, tick_bent j t]
    unfold turnbackMatrix
    rw [Matrix.mul_assoc (capMatrix i), ← Matrix.mul_assoc (cupMatrix i), cup_cap_cancel d,
        Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (cupMatrix j), cup_cap_cancel d.symm, Matrix.one_mul]
  constructor
  · rw [eq]; exact s.flat
  · rw [eq]; exact s.support

end HasSmoothingType

end ResolutionCube

namespace TangleCategory
open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory SignedDisk WebSector ResolutionCube MovieMap Skein
open OAI.Algebra.BigradedComplex
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Step Word)

variable {p q : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
variable {V : TangleAction K T webSector}

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory

section

variable {g : BoundaryDegree}
local notation "S" => WebComplexes Base.special g g

lemma like_stack {x x' y y' : S}
    (h : (S).Isomorphic x x') (k : (S).Isomorphic y y') :
    (S).Isomorphic (ResolutionCube.stack x y) (ResolutionCube.stack x' y') :=
  ⟨stackIsos h.some k.some⟩

private lemma stack_seed (x y : Web g g) :
    (S).Isomorphic (ResolutionCube.stack (webObject _ x) (webObject _ y))
      (webObject _ (x.stack y)) :=
  ⟨(CategoryTheory.TwistedComplex.componentIso₂ (stackBase .special) x y).iso.symm⟩

lemma adjacent {k l : ℕ} {x y : Web g g} {J K : S}
    (s : HasSmoothingType k .bent x.diagram) (t : HasSmoothingType l .bent y.diagram)
    (h : k+1 = l ∨ l+1 = k)
    (j : (S).Isomorphic J (webObject _ x)) (k' : (S).Isomorphic K (webObject _ y)) :
    (S).Isomorphic (ResolutionCube.stack (ResolutionCube.stack J K) J) J := by
  have u : HasSmoothingType k .bent ((x.stack y).stack x).diagram := s.adjacent t h
  refine (like_stack ((like_stack j k').trans (stack_seed _ _)) j).trans ?_
  exact ((stack_seed _ _).trans (u.like s)).trans j.symm

end

namespace CrossingTriple

variable [FramingLaws] (G : FramingComparison V)
variable {a b : Option Bool → DiskTangle p p} {k l : ℕ} {J L : webSector.field p p}

include G

lemma unit_like (v : CrossingTriple a k) :
    (webSector.field p p).Isomorphic (V.obj (a none)) (unitComplex _ _) := by
  obtain ⟨z⟩ := v.smoothings
  exact (v.flat_like G z).symm.trans (z.straight.like (hasSmoothingType_through ..))

lemma through_like (v : CrossingTriple a k) :
    (webSector.field p p).Isomorphic (ResolutionCube.stack J (V.obj (a none))) J :=
  (like_stack (.refl ..) (v.unit_like G)).trans ⟨(ResolutionCube.stackRightUnitor _).iso⟩

lemma triple_like [BraidsAreBricks] (v : CrossingTriple a k) (w : CrossingTriple b l)
    (h : k+1 = l ∨ l+1 = k)
    (j : (webSector.field p p).Crossing
      (V.obj (a (some false))) (V.obj (a (some true))) (V.obj (a none)) J)
    (d : (webSector.field p p).Crossing
      (V.obj (b (some false))) (V.obj (b (some true))) (V.obj (b none)) L) :
    (webSector.field p p).Isomorphic (ResolutionCube.stack (ResolutionCube.stack J L) J) J := by
  obtain ⟨z⟩ := v.smoothings
  obtain ⟨u⟩ := w.smoothings
  exact adjacent z.bent u.bent h (j.isomorphic_J (v.crossingTriangle G z).some)
    (d.isomorphic_J (w.crossingTriangle G u).some)

end CrossingTriple
end TangleCategory

end

end OAI.Geometry.Skein.SignedDisk
