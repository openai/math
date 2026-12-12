import OAI.Geometry.Skein.SignedDisk.TangleCategory.Comparison

/-!
A grid of four placements realizes interchange and compares the two products on aligned triples.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

open ResolutionCube

open Lee.Diagram (OrientedBoundary)
section

variable {A B C D E F L M R : OrientedBoundary}

def PlacedUnion (a b : PlanarRescaling) (x : MovieMap.Tangle A B) (y : MovieMap.Tangle D E)
    (z : MovieMap.Tangle L M) :
    Prop :=
  Juxtaposed (x.place a) (y.place b) z

namespace PlacedUnion

variable (τ : WebSector.Base)
  {x : MovieMap.Tangle A B} {u : MovieMap.Tangle D E} {l l' : MovieMap.Tangle L M}
    {a b : PlanarRescaling}

lemma split (h : PlacedUnion a b x u l) : Juxtaposed (x.place a) (u.place b) l := h

lemma left (h : PlacedUnion a b x u l) :
    MovieMap.boundaryDegree L = MovieMap.boundaryDegree A + MovieMap.boundaryDegree D := h.split.left

lemma right (h : PlacedUnion a b x u l) : MovieMap.boundaryDegree M = MovieMap.boundaryDegree B + MovieMap.boundaryDegree E :=
  h.split.right

def placementHomologyIso (h : PlacedUnion a b x u l) :
    HomologyIso (ResolutionCube.juxtapose h.left h.right (x.value τ) (u.value τ)) (l.value τ) :=
  (sideIsos h.left h.right (BaseChange.place τ x a) (BaseChange.place τ u b)).trans
    (h.split.baseChange τ)

variable {y : MovieMap.Tangle B C} {v : MovieMap.Tangle E F} {r : MovieMap.Tangle M R}
  {z : MovieMap.Tangle L R}
  (h : PlacedUnion a b x u l) (k : PlacedUnion a b y v r)
  (e : x.rightEnd = y.leftEnd) (d : u.rightEnd = v.leftEnd) (t : AdjacentIntervals)
  (m : PlacedUnion a b (x.stack y e t) (u.stack v d t) z)

private lemma sweep (a : PlanarRescaling) :
    (BaseChange.stack τ x y e t).trans (BaseChange.place τ (x.stack y e t) a) =
      (stackIsos (BaseChange.place τ x a) (BaseChange.place τ y a)).trans
        (BaseChange.stack τ _ _ (x.match_place y e a) t) :=
  (CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_refl _).symm.trans
    (BaseChange.stack_place ..)

lemma meet (h : PlacedUnion a b x u l) (k : PlacedUnion a b y v r)
    (e : x.rightEnd = y.leftEnd) (d : u.rightEnd = v.leftEnd) :
    l.rightEnd = r.leftEnd := h.split.meet k.split (x.match_place y e a) (u.match_place v d b)

include m

lemma meet_stack :
    z = l.stack r (h.meet k e d) t :=
  m.split.unique (h.split.stack k.split (x.match_place y e a) (u.match_place v d b) t m.split.gap)

lemma placementHomologyIso_interchange :
    ((sideIsos h.left k.right (BaseChange.stack τ x y e t) (BaseChange.stack τ u v d t)).trans
      (m.placementHomologyIso τ)).trans (MovieMap.align τ (h.meet_stack k e d t m)) =
    (interchangeIso h.left h.right k.right _ _ _ _).trans
      ((stackIsos (h.placementHomologyIso τ) (k.placementHomologyIso τ)).trans (BaseChange.stack τ l r (h.meet k e d) t)) := by
  cases (h.meet_stack k e d t m).symm
  rw [align_self]
  refine (CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_refl _).trans ?_
  unfold placementHomologyIso
  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, ← sideIsos_trans, PlacedUnion.sweep,
      PlacedUnion.sweep, sideIsos_trans, CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc]

  have core := h.split.baseChange_stack τ k.split
    (x.match_place y e a) (u.match_place v d b) t m.split.gap
  refine (congrArg (CategoryTheory.BigradedDG.Morita.CohomologyIso.trans _) core).trans ?_
  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, crossXY_homologyIso,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, stackIsos_trans,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc]

end PlacedUnion
end

variable {T : TangleCategory.TangleOperations} {J : Juxtaposition T}
variable {p q r i j k : OrderedConfig}

abbrev TanglePresentation.line (x : TanglePresentation p q) := x.basedTangle.toTangle

lemma TanglePresentation.line_injective : Injective (@TanglePresentation.line p q) :=
  fun _ _ h => basedTangle_injective (BasedTangle.ext (congrArg Tangle.field h))

def TanglePresentation.align {x y : TanglePresentation p q} (h : x = y) :
    HomologyIso x.reducedComplex y.reducedComplex :=
  MovieMap.align _ (congrArg TanglePresentation.line h)

lemma SidePlacement.placedUnion {s : OrderedConfig} (w : SidePlacement J p q r s i j)
    (x : TanglePresentation p q) (y : TanglePresentation r s) :
    PlacedUnion w.bin.low.toPlanarRescaling w.bin.high.toPlanarRescaling x.line y.line
      (w.join x y).line :=
  w.split x y

structure Interchange (J : Juxtaposition T) (p q r i j k : OrderedConfig) where
  axis : SignedDisk.OrderedPair

namespace Interchange

variable (W : Interchange J p q r i j k)

abbrev top := SidePlacement.usual J W.axis p q i j

abbrev bot := SidePlacement.usual J W.axis q r j k

abbrev across := SidePlacement.usual J W.axis p r i k

abbrev l := W.top.lo

abbrev m := W.top.hi

abbrev rgt := W.bot.hi

variable [IntervalOperations] {g : CylinderReparam.OrderedPair} (b : StackPlacement g)
  (x : TanglePresentation p q) (y : TanglePresentation q r) (u : TanglePresentation i j)
    (v : TanglePresentation j k)

abbrev sideOfStacks := W.across.join (b.stack x y) (b.stack u v)

abbrev stackOfSides := b.stack (W.top.join x u) (W.bot.join y v)

lemma meet : W.sideOfStacks b x y u v = W.stackOfSides b x y u v :=
  TanglePresentation.line_injective <|
    (W.top.placedUnion x u).meet_stack (W.bot.placedUnion y v)
      (x.basedTangle.rhs.trans y.basedTangle.lhs.symm)
      (u.basedTangle.rhs.trans v.basedTangle.lhs.symm) b.tray
      (W.across.placedUnion (b.stack x y) (b.stack u v))

def sideOfStacksIso :
    HomologyIso (ResolutionCube.juxtapose W.l W.rgt (stack x.reducedComplex y.reducedComplex)
        (stack u.reducedComplex v.reducedComplex))
      (W.sideOfStacks b x y u v).reducedComplex :=
  (sideIsos W.l W.rgt (b.placementHomologyIso x y) (b.placementHomologyIso u v)).trans (W.across.placementHomologyIso ..)

def stackOfSidesIso :
    HomologyIso (stack (ResolutionCube.juxtapose W.l W.m x.reducedComplex u.reducedComplex)
        (ResolutionCube.juxtapose W.m W.rgt y.reducedComplex v.reducedComplex))
      (W.stackOfSides b x y u v).reducedComplex :=
  (stackIsos (W.top.placementHomologyIso x u) (W.bot.placementHomologyIso y v)).trans (b.placementHomologyIso ..)

lemma braid :
    (W.sideOfStacksIso b x y u v).trans (TanglePresentation.align (W.meet b x y u v)) =
      (interchangeIso W.l W.m W.rgt _ _ _ _).trans (W.stackOfSidesIso b x y u v) :=
  (W.top.placedUnion x u).placementHomologyIso_interchange _ (W.bot.placedUnion y v)
    (x.basedTangle.rhs.trans y.basedTangle.lhs.symm)
    (u.basedTangle.rhs.trans v.basedTangle.lhs.symm) b.tray
    (W.across.placedUnion (b.stack x y) (b.stack u v))

lemma braid_align :
    TanglePresentation.align (W.meet b x y u v) =
    (W.sideOfStacksIso b x y u v).symm.trans
      ((interchangeIso W.l W.m W.rgt _ _ _ _).trans (W.stackOfSidesIso b x y u v)) := by
  rw [← W.braid, CategoryTheory.BigradedDG.Morita.CohomologyIso.symm_trans_trans]

end Interchange

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

open ResolutionCube
open Lee.Diagram (OrientedBoundary)

section
variable {A B C D L M : OrientedBoundary} {x : MovieMap.Tangle A B} {y : MovieMap.Tangle C D}
  {u : MovieMap.Tangle L M}

namespace PlacedUnion

variable (τ : WebSector.Base)

lemma change_input (h : Juxtaposed x y u) {x' : MovieMap.Tangle A B} {y' : MovieMap.Tangle C D}
    (k : Juxtaposed x' y' u) (a : x = x') (b : y = y') :
    h.baseChange τ =
      (sideIsos h.left h.right (MovieMap.align τ a) (MovieMap.align τ b)).trans
        (k.baseChange τ) := by
  subst x' y'
  rw [align_self, align_self, sideIsos_identityIso]; exact (CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_trans _).symm

variable {a b g i j : PlanarRescaling}

lemma place (h : PlacedUnion a b x y u)
    (l : g.comp a = i) (r : g.comp b = j) :
    PlacedUnion i j x y (u.place g) := by
  subst i j
  have h := h.split.place g
  rw [Tangle.place_place, Tangle.place_place] at h
  exact h

lemma placementHomologyIso_place (h : PlacedUnion a b x y u)
    (l : g.comp a = i) (r : g.comp b = j) :
    (h.placementHomologyIso τ).trans (BaseChange.place τ u g) = (h.place l r).placementHomologyIso τ := by
  subst i j
  have f := change_input τ (h.split.place g)
    (h.place (g := g) rfl rfl).split
    (x.place_place g a) (y.place_place g b)
  rw [placementHomologyIso, placementHomologyIso, CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc,
      Juxtaposed.baseChange_place, ← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc,
      ← sideIsos_trans,
      f, ← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, ← sideIsos_trans, BaseChange.place_place, BaseChange.place_place]

variable {E F N P : OrientedBoundary} {z : MovieMap.Tangle E F} {w : MovieMap.Tangle N P}
  {k : PlanarRescaling}

lemma placementHomologyIso_flat_left (h : PlacedUnion a b x y u)
    (outer : PlacedUnion g k u z w)
    (l : g.comp a = i) (r : g.comp b = j) :
    (sideIsos outer.left outer.right (h.placementHomologyIso τ) (identityIso _)).trans (outer.placementHomologyIso τ) =
    (sideIsos outer.left outer.right
      (sideIsos h.left h.right (BaseChange.place τ x i) (BaseChange.place τ y j))
      (BaseChange.place τ z k)).trans
        ((sideIsos outer.left outer.right ((h.place l r).split.baseChange τ) (identityIso _)).trans
          (outer.split.baseChange τ)) := by
  nth_rw 2 [placementHomologyIso]
  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, ← sideIsos_trans, h.placementHomologyIso_place τ l r,
      placementHomologyIso]

  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, ← sideIsos_trans]
  erw [CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_trans,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_refl]

lemma placementHomologyIso_flat_right (h : PlacedUnion a b x y u)
    (outer : PlacedUnion k g z u w)
    (l : g.comp a = i) (r : g.comp b = j) :
    (sideIsos outer.left outer.right (identityIso _) (h.placementHomologyIso τ)).trans (outer.placementHomologyIso τ) =
    (sideIsos outer.left outer.right
      (BaseChange.place τ z k)
      (sideIsos h.left h.right (BaseChange.place τ x i) (BaseChange.place τ y j))).trans
        ((sideIsos outer.left outer.right (identityIso _) ((h.place l r).split.baseChange τ)).trans
          (outer.split.baseChange τ)) := by
  nth_rw 2 [placementHomologyIso]
  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, ← sideIsos_trans, h.placementHomologyIso_place τ l r,
      placementHomologyIso]
  rw [← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, ← sideIsos_trans]
  erw [CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_trans,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_refl]

variable {G H : OrientedBoundary} {v : MovieMap.Tangle G H} {w' : MovieMap.Tangle N P}
  {c d h : PlanarRescaling}
  (f : PlacedUnion a b x y u)
  (s : PlacedUnion g k u z w)
  (t : PlacedUnion i h x v w')
  (e : PlacedUnion c d y z v)
  (p : g.comp a = i) (q : g.comp b = h.comp c) (r : k = h.comp d)

abbrev anglesL :
    WebSector.TripleSum (MovieMap.boundaryDegree A) (MovieMap.boundaryDegree C) (MovieMap.boundaryDegree E)
      (MovieMap.boundaryDegree N) :=
  ⟨_, _, f.left, e.left, s.left⟩

abbrev anglesR :
    WebSector.TripleSum (MovieMap.boundaryDegree B) (MovieMap.boundaryDegree D) (MovieMap.boundaryDegree F)
      (MovieMap.boundaryDegree P) :=
  ⟨_, _, f.right, e.right, s.right⟩

include f s t e p q r

lemma thirds :
    w = w' := by
  apply Tangle.ext
  rw [s.split.conormalField, t.split.conormalField,
    (f.place p q).split.conormalField, (e.place rfl r.symm).split.conormalField, add_assoc]

lemma placementHomologyIso_thirds :
    ((sideIsos s.left s.right (f.placementHomologyIso τ) (identityIso _)).trans (s.placementHomologyIso τ)).trans
      (MovieMap.align τ (f.thirds s t e p q r)) =
    (sideAssocIso (f.anglesL s e) (f.anglesR s e) _ _ _).trans
      ((sideIsos t.left t.right (identityIso _) (e.placementHomologyIso τ)).trans (t.placementHomologyIso τ)) := by
  cases f.thirds s t e p q r
  refine (CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_refl _).trans ?_
  rw [f.placementHomologyIso_flat_left τ s p q, e.placementHomologyIso_flat_right τ t rfl r.symm,
    (f.place p q).split.baseChange_assoc τ s.split (e.place rfl r.symm).split t.split,
    ← CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc, yAssoc_homologyIso (f.anglesL s e) (f.anglesR s e), CategoryTheory.BigradedDG.Morita.CohomologyIso.assoc]

end PlacedUnion
end

lemma boundary_place_comp (p : MovieMap.Boundary) (a b : DiskPlacement) :
    (p.place b).place a = p.place (a.comp b) := by
  apply MovieMap.Boundary.ext
  change _ = (a.toPlanarRescaling.comp b.toPlanarRescaling).rescalingMap.send _
  rw [PlanarRescaling.rescalingMap_comp]; rfl

lemma boundary_join_assoc {a b c d : OrderedPlacements} (p q r : MovieMap.Boundary)
    (h : OrderedPlacements.Aligned a b c d) :
    (p.join q a).join r b = p.join (q.join r d) c := by
  apply MovieMap.Boundary.ext
  change ((p.place a.low).place b.low).s + ((q.place a.high).place b.low).s +
    (r.place b.high).s =
    (p.place c.low).s + (((q.place d.low).place c.high).s + ((r.place d.high).place c.high).s)
  simp only [boundary_place_comp]
  rw [h.first,h.middle,h.last,add_assoc]

variable {T : TangleCategory.TangleOperations} {J : Juxtaposition T} {p q r s i j : OrderedConfig}

structure TriplePlacement (J : Juxtaposition T) (p q r s i j : OrderedConfig) where
  innerLeft : SignedDisk.OrderedPair
  outerLeft : SignedDisk.OrderedPair
  outerRight : SignedDisk.OrderedPair
  innerRight : SignedDisk.OrderedPair
  align : OrderedPlacements.Aligned (axisEquiv.symm innerLeft) (axisEquiv.symm outerLeft)
    (axisEquiv.symm outerRight) (axisEquiv.symm innerRight)

namespace TriplePlacement

def thirds (J : Juxtaposition T) (p q r s i j : OrderedConfig) : TriplePlacement J p q r s i j :=
  ⟨axisEquiv .mid, axisEquiv AdjacentIntervals.later.orderedPlacements,
      axisEquiv AdjacentIntervals.earlier.orderedPlacements, axisEquiv .mid, by
    simp only [axisEquiv.symm_apply_apply]; exact OrderedPlacements.thirds⟩

variable (K : TriplePlacement J p q r s i j)

abbrev west := J.cat K.outerLeft (J.cat K.innerLeft p r) i

abbrev east := J.cat K.outerLeft (J.cat K.innerLeft q s) j

abbrev first := SidePlacement.usual J K.innerLeft p q r s

abbrev second :=
  SidePlacement.usual J K.outerLeft (J.cat K.innerLeft p r) (J.cat K.innerLeft q s) i j

abbrev next := SidePlacement.usual J K.innerRight r s i j

def last : SidePlacement J p q (J.cat K.innerRight r i) (J.cat K.innerRight s j) K.west K.east := by
  refine ⟨_, K.outerRight, axisEquiv.apply_symm_apply _, orderedDiagram_injective ?_, orderedDiagram_injective ?_⟩
  all_goals simp only [west, east, orderedDiagram_cat]; exact (boundary_join_assoc _ _ _ K.align).symm

abbrev lo :
    WebSector.TripleSum (MovieMap.boundaryDegree p.orderedDiagram.boundary)
      (MovieMap.boundaryDegree r.orderedDiagram.boundary) (MovieMap.boundaryDegree i.orderedDiagram.boundary)
    (MovieMap.boundaryDegree K.west.orderedDiagram.boundary) :=
  ⟨_,_,K.first.lo,K.next.lo,K.second.lo⟩

abbrev hi :
    WebSector.TripleSum (MovieMap.boundaryDegree q.orderedDiagram.boundary)
      (MovieMap.boundaryDegree s.orderedDiagram.boundary) (MovieMap.boundaryDegree j.orderedDiagram.boundary)
    (MovieMap.boundaryDegree K.east.orderedDiagram.boundary) :=
  ⟨_,_,K.first.hi,K.next.hi,K.second.hi⟩

variable (x : TanglePresentation p q) (y : TanglePresentation r s) (z : TanglePresentation i j)

abbrev left := K.second.join (K.first.join x y) z

abbrev right := K.last.join x (K.next.join y z)

lemma meet : K.left x y z = K.right x y z :=
  TanglePresentation.line_injective <|
    (K.first.placedUnion x y).thirds
      (K.second.placedUnion (K.first.join x y) z)
      (K.last.placedUnion x (K.next.join y z)) (K.next.placedUnion y z)
      (congrArg DiskPlacement.toPlanarRescaling K.align.first)
      (congrArg DiskPlacement.toPlanarRescaling K.align.middle)
      (congrArg DiskPlacement.toPlanarRescaling K.align.last)

lemma align_eq_associator :
    TanglePresentation.align (K.meet x y z) =
    ((sideIsos K.second.lo K.second.hi (K.first.placementHomologyIso x y) (identityIso _)).trans
      (K.second.placementHomologyIso _ z)).symm.trans
      ((sideAssocIso K.lo K.hi _ _ _).trans
        ((sideIsos K.last.lo K.last.hi (identityIso _) (K.next.placementHomologyIso y z)).trans
          (K.last.placementHomologyIso x _))) := by
  have h := (K.first.placedUnion x y).placementHomologyIso_thirds .special
    (K.second.placedUnion (K.first.join x y) z)
    (K.last.placedUnion x (K.next.join y z)) (K.next.placedUnion y z)
    (congrArg DiskPlacement.toPlanarRescaling K.align.first)
    (congrArg DiskPlacement.toPlanarRescaling K.align.middle)
    (congrArg DiskPlacement.toPlanarRescaling K.align.last)
  exact (CategoryTheory.BigradedDG.Morita.CohomologyIso.symm_trans_trans ..).symm.trans
    (congrArg _ h)

end TriplePlacement

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
