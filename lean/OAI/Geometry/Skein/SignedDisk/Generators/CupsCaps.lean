import OAI.Geometry.Skein.SignedDisk.Generators.PlanarIsotopy
import OAI.Geometry.Skein.SignedDisk.Generators.PlanarMatchings

/-!
Geometric cups and caps realize the framed snake relation.
-/

/-! Round cup/cap and framed snake in actual rods. -/

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

local infixr:68 " ⋋ " => PlanarQuotient.DiagramSystem.Class.comp
local infixr:70 " ⋓ " => PlanarQuotient.DiagramSystem.Class.tensor

variable {A' B' C' : OrientedBoundary} {u v : placementModel.Class}

def RepresentsWeb (u : placementModel.Class) (w : BoundaryWeb A B) : Prop :=
  ∃ (s : OrderedEnds A) (t : OrderedEnds B) (X : Generators.BasedTangle s t),
    PlanarFramed X.toTangle ∧ RepresentsColorings X.toTangle w ∧ X.isotopyClass = u

lemma RepresentsWeb.row {x : BoundaryWeb A B} (h : RepresentsWeb u x) :
    u.source = ResolutionCube.direction A ∧ u.target = ResolutionCube.direction B := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

lemma PlanarFramed.planarFeet {X : MovieMap.BasedTangle p q} (h : PlanarFramed X.toTangle) :
    PlanarFeet p ∧ PlanarFeet q := by
  constructor
  · intro v m
    rw [← X.lhs] at m
    exact h.1 _ (support_restrict m)
  · intro v m
    rw [← X.rhs] at m
    exact h.1 _ (support_restrict m)

lemma RepresentsWeb.realize {x : BoundaryWeb A B} (h : RepresentsWeb u x)
    {s : OrderedEnds A} {t : OrderedEnds B} (ls : PlanarFeet s.boundary)
      (lt : PlanarFeet t.boundary) :
    ∃ X : Generators.BasedTangle s t, PlanarFramed X.toTangle ∧ RepresentsColorings X.toTangle x ∧
      X.isotopyClass = u := by

  obtain ⟨s', t', Y, f, g, rfl⟩ := h
  obtain ⟨l, r⟩ := f.planarFeet
  have a : s.boundary.row = s'.boundary.row := rfl
  have b : t'.boundary.row = t.boundary.row := rfl
  let Z := (connector a).stack Y .mid
  refine ⟨Z.stack (connector b) .mid,
    ((ls.ad l a).stack f ((connector a).meets Y) .mid).stack (r.ad lt b) (Z.meets _) .mid,
    ?_, ?_⟩
  · have m : RepresentsColorings Z.toTangle x :=
      ((representsColorings_via (connector_good a).via).stack g ((connector a).meets Y)).via (WebSector.stackLeftUnitor x)
    exact (m.stack (representsColorings_via (connector_good b).via) (Z.meets _)).via
      (WebSector.stackRightUnitor x)
  · unfold Z
    rw [BasedTangle.isotopyClass_stack, BasedTangle.isotopyClass_connector, placementModel.comp_id,
        BasedTangle.isotopyClass_stack,
      BasedTangle.isotopyClass_connector, placementModel.id_comp _ _ a]

lemma RepresentsWeb.stack {x : BoundaryWeb A B} {y : BoundaryWeb B C}
    (h : RepresentsWeb u x) (k : RepresentsWeb v y) :
    RepresentsWeb (u ⋋ v) (x.stack y) := by
  obtain ⟨s, t, X, f, g, rfl⟩ := h
  obtain ⟨r, l⟩ := planarFeet_orderedEnds C
  obtain ⟨Y, a, b, rfl⟩ := k.realize f.planarFeet.2 l
  exact ⟨s, r, X.stack Y .mid, f.stack a (X.meets Y) _, g.stack b (X.meets Y),
      BasedTangle.isotopyClass_stack ..⟩

lemma trace_through (A : OrientedBoundary) :
    RepresentsWeb (placementModel.id (ResolutionCube.direction A))
      (through (ResolutionCube.rowModel.degree A)) := by

  obtain ⟨s, l⟩ := planarFeet_orderedEnds A
  have a : s.boundary.row = s.boundary.row := rfl
  exact ⟨s, s, connector a, l.ad l a, representsColorings_via (connector_good a).via,
      BasedTangle.isotopyClass_connector a⟩

lemma RepresentsWeb.unique {x : BoundaryWeb A B}
    (h : RepresentsWeb u x) (k : RepresentsWeb v x) (p : CircleFree x) :
    u = v := by
  obtain ⟨s, t, X, f, g, rfl⟩ := h
  obtain ⟨Y, a, b, rfl⟩ := k.realize f.planarFeet.1 f.planarFeet.2
  exact BasedTangle.isotopyClass_eq.mpr (planarFramed_link f a g b p)

lemma RepresentsWeb.via {x y : BoundaryWeb A B} (h : RepresentsWeb u x) (e : WebIso x y) :
    RepresentsWeb u y := by
  obtain ⟨s, t, X, f, g, rfl⟩ := h
  exact ⟨s, t, X, f, g.via e, rfl⟩

lemma RepresentsColorings.join {s t : Boundary} {X : MovieMap.BasedTangle p q}
    {Y : MovieMap.BasedTangle s t}
    {x y}
    (h : RepresentsColorings X.toTangle x) (k : RepresentsColorings Y.toTangle y)
      (b : OrderedPlacements) (l r) :
    RepresentsColorings (X.join Y b).toTangle (x.side y l r) :=
  (h.place _).pair (k.place _) (X.separates Y b) l r

lemma PlanarFramed.join {s t : Boundary} {X : MovieMap.BasedTangle p q}
    {Y : MovieMap.BasedTangle s t}
    (h : PlanarFramed X.toTangle) (k : PlanarFramed Y.toTangle) :
    PlanarFramed (X.join Y .mid).toTangle :=
  PlanarFramed.pair (d := X.separates Y .mid) (h.place rfl) (k.place rfl)

lemma direction_both (A B) :
    ResolutionCube.direction (both A B) = ResolutionCube.direction A ++ ResolutionCube.direction
      B :=
  List.ofFn_fin_append ..

lemma direction_injective : Injective ResolutionCube.direction := by
  rintro ⟨m, x⟩ ⟨n, y⟩ e
  have : m = n := by simpa only [direction_length] using congrArg List.length e
  subst n
  exact congrArg _ (List.ofFn_injective e)

lemma degree_both (A B) :
    ResolutionCube.rowModel.degree (both A B) = ResolutionCube.rowModel.degree A +
      ResolutionCube.rowModel.degree B :=
  ResolutionCube.rowModel.fit (by rw [row_direction,row_direction,row_direction,
    direction_both, List.map_append])

lemma RepresentsWeb.side {x : BoundaryWeb A B} {y : BoundaryWeb A' B'}
    (h : RepresentsWeb u x) (k : RepresentsWeb v y) :
    RepresentsWeb (A := both A A') (B := both B B') (u ⋓ v)
      (x.side y (degree_both ..) (degree_both ..)) := by
  obtain ⟨s, t, X, f, g, rfl⟩ := h
  obtain ⟨s', t', Y, a, b, rfl⟩ := k
  exact ⟨(s.boundary.join s'.boundary .mid).orderedEnds rfl,
      (t.boundary.join t'.boundary .mid).orderedEnds rfl,
    X.join Y .mid, f.join a, g.join b .mid _ _, BasedTangle.isotopyClass_join ..⟩

def BoundaryRelation (u : placementModel.Class) (R : List Bool → List Bool → Prop) :=
  ∃ (A B : OrientedBoundary) (x : BoundaryWeb A B), RepresentsWeb u x ∧ CircleFree x ∧
    ∀ s : x.BinaryColoring, R (leftBoundary s) (rightBoundary s)

variable {R S T : List Bool → List Bool → Prop}

lemma BoundaryRelation.lay (h : BoundaryRelation u R) (k : BoundaryRelation v S)
    (e : u.target = v.source)
    (st : ∀ a b c, R a b → S b c → T a c)
    (uniq : ∀ a b c d, R a b → S b c → R a d → S d c → b = d) :
    BoundaryRelation (u ⋋ v) T := by
  obtain ⟨A, B, x, f, tx, g⟩ := h
  obtain ⟨B', C, y, r, ty, j⟩ := k
  have : B = B' := direction_injective (f.row.2.symm.trans (e.trans r.row.1))
  subst B'
  have w (s : (x.stack y).BinaryColoring) :
      R (leftBoundary (leftColors s)) (leftBoundary (rightColors s)) := by rw [← seam]; apply g
  refine ⟨_, _, _, f.stack r, ?_, ?_⟩
  · intro s t l
    rw [WebSector.aligned_iff, leftBoundary_stack, rightBoundary_stack, leftBoundary_stack,
        rightBoundary_stack] at l
    have m := uniq _ _ _ _ (w s) (j _) (l.1.symm ▸ w t) (l.2.symm ▸ j (rightColors t))
    exact stack_ext (tx ((WebSector.aligned_iff ..).mpr ⟨l.1, by rw [seam, seam, m]⟩))
      (ty ((WebSector.aligned_iff ..).mpr ⟨m, l.2⟩))
  · intro s
    rw [leftBoundary_stack, rightBoundary_stack]
    exact st _ _ _ (w s) (j _)

lemma BoundaryRelation.abut (h : BoundaryRelation u R) (k : BoundaryRelation v S)
    (st : ∀ a b c d, R a b → S c d → T (a++c) (b++d)) :
    BoundaryRelation (u ⋓ v) T := by
  obtain ⟨_, _, _, f, tx, g⟩ := h
  obtain ⟨_, _, _, r, ty, j⟩ := k

  refine ⟨_, _, _, f.side r, tx.side ty _ _, ?_⟩
  intro s
  rw [leftBoundary_side, rightBoundary_side]
  exact st _ _ _ _ (g _) (j _)

lemma boundaryRelation_eq (h : BoundaryRelation u Eq) (e : u.target = u.source) :
    u = placementModel.id u.source := by
  obtain ⟨A, B, x, f, t, g⟩ := h
  have : A = B := direction_injective (f.row.1.symm.trans (e.symm.trans f.row.2))
  subst B
  rw [f.row.1]
  exact (f.via (intoThrough t (fun s => (g s).symm))).unique
    (trace_through _) (through_circleFree _)

private lemma wire_one (a : Bool) :
    BoundaryRelation (placementModel.id [a]) (fun w e => ∃ i, w = [i] ∧ e = [i]) := by
  let A : OrientedBoundary := ⟨1, fun _ => a⟩
  rw [show [a] = ResolutionCube.direction A from (by simp [ResolutionCube.direction, A])]
  refine ⟨_, _, _, trace_through A, through_circleFree _, fun s => ?_⟩
  have l : (leftBoundary s).length = 1 := (leftBoundary_length s).trans (boundary_size A)
  obtain ⟨b, m⟩ := List.length_eq_one_iff.mp l
  exact ⟨b, m, (through_RightBoundary s).trans m⟩

structure CupCapData (a : Bool) where
  cup : placementModel.Class
  cap : placementModel.Class
  cup_source : cup.source = []
  cup_target : cup.target = [!a, a]
  cap_source : cap.source = [a, !a]
  cap_target : cap.target = []
  cup_boundaryRelation : BoundaryRelation cup (fun w e => ∃ i, w = [] ∧ e = [i, i])
  cap_boundaryRelation : BoundaryRelation cap (fun w e => ∃ i, w = [i, i] ∧ e = [])

lemma CupCapData.zig {a} (h : CupCapData a) :
    placementModel.id [a] ⋓ h.cup ⋋ h.cap ⋓ placementModel.id [a] = placementModel.id [a] := by
  let u := placementModel.id [a] ⋓ h.cup
  let v := h.cap ⋓ placementModel.id [a]
  have s : BoundaryRelation u (fun w e => ∃ i j, w = [i] ∧ e = [i, j, j]) :=
    (wire_one a).abut h.cup_boundaryRelation
      (by rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩; exact ⟨i, j, rfl, rfl⟩)
  have t : BoundaryRelation v (fun w e => ∃ i j, w = [i, i, j] ∧ e = [j]) :=
    h.cap_boundaryRelation.abut (wire_one a)
      (by rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩; exact ⟨i, j, rfl, rfl⟩)
  have l : u.target = v.source := by simp [u,v,h.cup_target,h.cap_source]
  have g : BoundaryRelation (u ⋋ v) Eq := s.lay t l (by grind) (by grind)
  have x := boundaryRelation_eq g (by simp [l, u, v, h.cup_source, h.cap_target, h.cap_source])
  simpa [u, h.cup_source] using x

lemma CupCapData.zag {a} (h : CupCapData a) :
    h.cup ⋓ placementModel.id [!a] ⋋ placementModel.id [!a] ⋓ h.cap = placementModel.id [!a] := by
  let u := h.cup ⋓ placementModel.id [!a]
  let v := placementModel.id [!a] ⋓ h.cap
  have s : BoundaryRelation u (fun w e => ∃ i j, w = [j] ∧ e = [i, i, j]) :=
    h.cup_boundaryRelation.abut (wire_one (!a))
      (by rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩; exact ⟨i, j, rfl, rfl⟩)
  have t : BoundaryRelation v (fun w e => ∃ i j, w = [i, j, j] ∧ e = [i]) :=
    (wire_one (!a)).abut h.cap_boundaryRelation
      (by rintro _ _ _ _ ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩; exact ⟨i, j, rfl, rfl⟩)
  have l : u.target = v.source := by simp [u,v,h.cup_target,h.cap_source]
  have g : BoundaryRelation (u ⋋ v) Eq := s.lay t l (by grind) (by grind)
  have x := boundaryRelation_eq g (by simp [l, u, v, h.cup_source, h.cap_target, h.cap_source])
  simpa [u, h.cup_source] using x

def CupCapData.zigzagData {a} (h : CupCapData a) : placementModel.DualPair a :=
  ⟨h.cup, h.cap, h.cup_source, h.cup_target, h.cap_source, h.cap_target, all_pass _, all_pass _,
      h.zig, h.zag⟩

lemma PlanarRealizable.trace {x : BoundaryWeb A B} (h : PlanarRealizable x) :
    ∃ u, RepresentsWeb u x := by
  obtain ⟨s, l⟩ := planarFeet_orderedEnds A
  obtain ⟨t, r⟩ := planarFeet_orderedEnds B
  obtain ⟨X, f, g⟩ := h s t l r
  exact ⟨_, _, _, _, f, g, rfl⟩

lemma twins {w : List Bool} (l : w.length = 2) (d : Dyad 0 w) :
    ∃ i, w = [i, i] := by
  obtain (_|⟨i,t⟩) := w
  · contradiction
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj l)
  exact ⟨i, by rw [show i = j by simpa using d.2]⟩

lemma bent (a : Bool) :
    (∃ u : placementModel.Class, u.source = [] ∧ u.target = [a, !a] ∧
      BoundaryRelation u (fun w e => ∃ i, w = [] ∧ e = [i, i])) ∧
    ∃ v : placementModel.Class, v.source = [a, !a] ∧ v.target = [] ∧
      BoundaryRelation v (fun w e => ∃ i, w = [i, i] ∧ e = []) := by
  let A : OrientedBoundary := ⟨2, ![a, !a]⟩
  have p : Dyad 0 (orientedBoundaryColors A) := by cases a <;> exact ⟨le_rfl,rfl⟩
  obtain ⟨B, l, ⟨x, c, _, f⟩, ⟨y, d, _, g⟩⟩ := turns_of_dyad p
  obtain ⟨u, t⟩ := f.trace
  obtain ⟨v, s⟩ := g.trace

  have n : B.n = 0 := Nat.add_right_cancel l.symm
  have m : ResolutionCube.direction B = [] :=
    List.length_eq_zero_iff.mp ((direction_length _).trans n)
  refine ⟨⟨u, t.row.1.trans m, t.row.2, _, _, x, t, c.thin, fun r => ?_⟩,
    v, s.row.1, s.row.2.trans m, _, _, y, s, d.thin, fun r => ?_⟩
  · obtain ⟨i, j⟩ := twins ((rightBoundary_length r).trans (boundary_size A)) (c.fits r).1
    exact ⟨i, List.length_eq_zero_iff.mp ((leftBoundary_length r).trans
          ((boundary_size B).trans n)), j⟩
  · obtain ⟨i, j⟩ := twins ((leftBoundary_length r).trans (boundary_size A)) (d.fits r).1
    exact ⟨i, j, List.length_eq_zero_iff.mp ((rightBoundary_length r).trans
          ((boundary_size B).trans n))⟩

lemma cupCapData_exist (a : Bool) : Nonempty (CupCapData a) := by
  obtain ⟨u, l, r, s⟩ := (bent (!a)).1
  obtain ⟨v, i, j, t⟩ := (bent a).2
  exact ⟨⟨u, v, l, by simpa using r, i, j, s, t⟩⟩

def zigzagData (a : Bool) : placementModel.DualPair a := (cupCapData_exist a).some.zigzagData

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square square_refl)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

abbrev BoundaryCategory (t : Base) (A B : OrientedBoundary) :=
  WebComplexes t (ResolutionCube.rowModel.degree A) (ResolutionCube.rowModel.degree B)

structure TangleAction (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t : Base)
    (A B : OrientedBoundary) where
  obj : S → BoundaryCategory t A B
  mapOnHomology {x y} : S.cohomology x y → HomologyMap (obj x) (obj y)

namespace TangleAction

def constant (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (x : BoundaryCategory t A B) :
    TangleAction S t A B where
  obj _ := x
  mapOnHomology _ := identityMap x

def identityAction (t : Base) (A B) : TangleAction (BoundaryCategory t A B) t A B where
  obj := id
  mapOnHomology := id

variable {A' B' C' D : OrientedBoundary}

def post (F : BoundaryCategory t A B ⥤₀ BoundaryCategory t A' B') (v : TangleAction S t A B) :
    TangleAction S t A' B' where
  obj x := F.obj (v.obj x)
  mapOnHomology f := StrictFunctor.mapCohomology F (v.mapOnHomology f)

def NaturallyIso (v w : TangleAction S t A B) :=
  ∃ i : ∀ x, HomologyIso (v.obj x) (w.obj x),
    ∀ {x y} (f : S.cohomology x y), Square (i x) (i y) (v.mapOnHomology f) (w.mapOnHomology f)

lemma NaturallyIso.refl (v : TangleAction S t A B) : v.NaturallyIso v :=
  ⟨fun _ => identityIso _, fun _ => .refl _⟩

lemma NaturallyIso.constant {x y : BoundaryCategory t A B} (p : HomologyIso x y) :
    (constant S x).NaturallyIso (constant S y) :=
  ⟨fun _ => p, fun _ => .one _⟩

def PreservesDegreeZero (v : TangleAction S t A B) :=
  ∀ {x y} (f : S.cohomology x y), CategoryTheory.BigradedDG.Morita.Homogeneous 0 (v.mapOnHomology f)

lemma PreservesDegreeZero.constant (x : BoundaryCategory t A B) :
    (constant S x).PreservesDegreeZero :=
  fun _ => (identityIso x).degree

def stack (v : TangleAction S t A B) (w : TangleAction S t B C) : TangleAction S t A C where
  obj x := ResolutionCube.stack (v.obj x) (w.obj x)
  mapOnHomology f := stackMaps (v.mapOnHomology f) (w.mapOnHomology f)

def besideAt (v : TangleAction S t A B) (w : TangleAction S t A' B')
    (l : ResolutionCube.rowModel.degree C = ResolutionCube.rowModel.degree A +
        ResolutionCube.rowModel.degree A')
    (r : ResolutionCube.rowModel.degree D = ResolutionCube.rowModel.degree B +
        ResolutionCube.rowModel.degree B') : TangleAction S t C D where
  obj x := juxtapose l r (v.obj x) (w.obj x)
  mapOnHomology f := sideMaps l r (v.mapOnHomology f) (w.mapOnHomology f)

abbrev beside (v : TangleAction S t A B) (w : TangleAction S t A' B') :=
  v.besideAt w (degree_both ..) (degree_both ..)

lemma NaturallyIso.stack {v v' : TangleAction S t A B} {w w' : TangleAction S t B C}
    (h : v.NaturallyIso v') (k : w.NaturallyIso w') : (v.stack w).NaturallyIso (v'.stack w') := by
  obtain ⟨i, h⟩ := h; obtain ⟨j, k⟩ := k
  exact ⟨_, fun f => stackMaps_square (h f) (k f)⟩

lemma stack_constant (u : BoundaryCategory t A B) (v : BoundaryCategory t B C) :
    (TangleAction.stack (constant S u) (constant S v)).NaturallyIso
      (constant S (ResolutionCube.stack u v)) :=
  ⟨fun _ => identityIso _, fun _ => (square_refl ..).mpr (stackMaps_identityMap ..)⟩

lemma beside_constant (u : BoundaryCategory t A B) (v : BoundaryCategory t A' B') :
    (TangleAction.beside (constant S u) (constant S v)).NaturallyIso
      (constant S (juxtapose (degree_both ..) (degree_both ..) u v)) :=
  ⟨fun _ => identityIso _, fun _ => (square_refl ..).mpr (sideMaps_identityMap ..)⟩

lemma NaturallyIso.symm {u v : TangleAction S t A B} (h : u.NaturallyIso v) : v.NaturallyIso u := by
  obtain ⟨i, h⟩ := h; exact ⟨fun x => (i x).symm, fun f => (h f).symm⟩

lemma NaturallyIso.trans {u v w : TangleAction S t A B} (h : u.NaturallyIso v)
    (k : v.NaturallyIso w) :
    u.NaturallyIso w := by
  obtain ⟨i, h⟩ := h; obtain ⟨j, k⟩ := k
  exact ⟨fun x => (i x).trans (j x), fun f => (h f).trans (k f)⟩

variable (S t)

def wire (A : OrientedBoundary) : TangleAction S t A A := constant S (unitComplex t _)

def reindex (h : ResolutionCube.direction A = ResolutionCube.direction B) : TangleAction S t A B :=
  cast (congrArg (TangleAction S t A) (direction_injective h)) (wire S t A)

abbrev rawOperations : PlanarQuotient.DiagramOperations where
  Boundary := OrientedBoundary
  Juxtaposition := Unit
  signs := ResolutionCube.direction
  cat _ := both
  rows _ := direction_both
  any := ()
  onto w := by obtain ⟨p,h⟩ := Boundary.row_onto w; exact ⟨p.boundary,h⟩
  Diagram := TangleAction S t
  Rel := NaturallyIso
  Elementary := PreservesDegreeZero
  identityOfEq := reindex S t
  stack := TangleAction.stack
  beside _ := TangleAction.beside

variable {S t}

private lemma compares {u v : TangleAction S t A B} (h : u.NaturallyIso v) :
    (rawOperations S t).Compares u v :=
  ⟨A, B, rfl, rfl, rfl, rfl, NaturallyIso.stack (.refl _) (h.stack (.refl _))⟩

private lemma beside_compares
    (u : TangleAction S t A B) (v : TangleAction S t A' B')
    {w : TangleAction S t C D} {l r}
    (h : (u.besideAt v l r).NaturallyIso w)
    (e : ResolutionCube.direction C = ResolutionCube.direction A ++ ResolutionCube.direction A')
    (f : ResolutionCube.direction D = ResolutionCube.direction B ++ ResolutionCube.direction B') :
    (rawOperations S t).Compares (u.beside v) w := by
  have p := direction_injective (e.trans (direction_both ..).symm)
  have q := direction_injective (f.trans (direction_both ..).symm)
  subst C D; exact compares h

private def tri (A B C : OrientedBoundary) :
    TripleSum (ResolutionCube.rowModel.degree A) (ResolutionCube.rowModel.degree B)
      (ResolutionCube.rowModel.degree C) (ResolutionCube.rowModel.degree (both A (both B C))) :=
  ⟨_, _, degree_both .., degree_both .., by rw [degree_both, degree_both, degree_both, add_assoc]⟩

lemma reindex_stack (u : TangleAction S t A B) : ((wire S t A).stack u).NaturallyIso u :=
  ⟨fun x => stackLeftUnitIso (u.obj x), fun f => xLeft_square (u.mapOnHomology f)⟩

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.lazyProjDelta false in
abbrev actionModel (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t : Base) :
    PlanarQuotient.DiagramSystem where
  toDiagramOperations := rawOperations S t
  equiv _ _ := ⟨NaturallyIso.refl, NaturallyIso.symm, NaturallyIso.trans⟩
  elementary_identityOfEq {p q} h := by
    have := direction_injective h
    subst q; intro x y f; exact (identityIso _).degree
  elementary_stack h k _ _ f := zero_add (0 : Degree) ▸ stackMaps_gr (h f) (k f)
  elementary_beside _ _ _ _ _ _ _ h k _ _ f := zero_add (0 : Degree) ▸ sideMaps_gr _ _ (h f) (k f)
  rel_stack h k := NaturallyIso.stack h k
  rel_beside _ _ _ _ _ _ _ _ _ h k := by
    obtain ⟨i, h⟩ := h; obtain ⟨j, k⟩ := k
    exact ⟨_, fun f => sideMaps_square _ _ (h f) (k f)⟩
  stack_identityOfEq {p q r} h k := by
    have e := direction_injective h
    have f := direction_injective k
    subst r; subst q
    exact reindex_stack _
  identityOfEq_stack := reindex_stack
  stack_identityOfEq_end u := ⟨_, fun f => xRight_square (u.mapOnHomology f)⟩
  stack_assoc u v w := ⟨_, fun f => xAssoc_square (u.mapOnHomology f) (v.mapOnHomology f) (w.mapOnHomology f)⟩
  beside_identityOfEq _ {p q r s} h k := by
    have e := direction_injective h
    have f := direction_injective k
    subst s; subst q
    exact (beside_constant _ _).trans (.constant (sideUnitIso _ t))
  interchange _ _ _ _ _ _ _ u v w z e :=
    ⟨fun x => (interchangeIso _ _ _ (u.obj x) (w.obj x) (v.obj x) (z.obj x)).symm, fun f =>
    (crossXY_square _ _ _ (u.mapOnHomology f) (w.mapOnHomology f) (v.mapOnHomology f) (z.mapOnHomology f)
      (e.symm.imp (fun h => ⟨0, h f⟩) (fun h => ⟨0, h f⟩))).symm⟩

  beside_juxtaposition _ _ _ _ _ _ _ _ := compares (.refl _)
  beside_left u := by
    refine ⟨Boundary.empty.boundary, (), rfl, ?_⟩
    exact beside_compares (wire S t _) u (l := zeroAddSymm _) (r := zeroAddSymm _)
      ⟨_, fun f => yLeft_square (u.mapOnHomology f)⟩ rfl rfl
  beside_right u := by
    refine ⟨Boundary.empty.boundary, (), rfl, ?_⟩
    exact beside_compares u (wire S t _) (l := addZeroSymm _) (r := addZeroSymm _)
      ⟨_, fun f => yRight_square (u.mapOnHomology f)⟩ (List.append_nil _).symm (List.append_nil _).symm
  beside_assoc {p q r s i j} u v w := by
    let l := tri p r i; let r' := tri q s j
    refine ⟨(), (), (), (), beside_compares (TangleAction.beside u v) w (l := l.left) (r := r'.left)
      ⟨_, fun f => yAssoc_square l r' (u.mapOnHomology f) (v.mapOnHomology f) (w.mapOnHomology f)⟩ ?_ ?_⟩ <;>
      simp [direction_both, List.append_assoc]

def encode (u : TangleAction S t A B) : (actionModel S t).Class :=
  (actionModel S t).mkClass u

lemma encode_west (u : TangleAction S t A B) : u.encode.source = ResolutionCube.direction A := rfl

lemma encode_eq (u v : TangleAction S t A B) : u.encode = v.encode ↔ u.NaturallyIso v :=
  (actionModel S t).mkClass_eq

lemma NaturallyIso.encode {u v : TangleAction S t A B} (h : u.NaturallyIso v) :
    u.encode = v.encode :=
  (encode_eq ..).mpr h

lemma encode_wire (A : OrientedBoundary) :
    (wire S t A).encode = (actionModel S t).id (ResolutionCube.direction A) :=
  (actionModel S t).mkClass_identityOfEq (p := A) (q := A) rfl

lemma encode_stack (v : TangleAction S t A B) (w : TangleAction S t B C) :
    (v.stack w).encode = v.encode.comp w.encode :=
  (actionModel S t).mkClass_stack v w

lemma encode_beside (v : TangleAction S t A B) (w : TangleAction S t A' B') :
    (v.beside w).encode = v.encode.tensor w.encode :=
  (actionModel S t).mkClass_beside () v w

lemma encode_post_join (F : BoundaryCategory t A B ⥤₀ BoundaryCategory t A' B')
    (G : BoundaryCategory t A' B' ⥤₀ BoundaryCategory t C D)
    (v : TangleAction S t A B) :
    (v.post (compFunctor G F)).encode = ((v.post F).post G).encode :=
  NaturallyIso.encode ⟨fun _ => identityIso _, fun _ => (square_refl ..).mpr (h_joinFn ..)⟩

abbrev stackLeft (x : BoundaryCategory t A B) (C : OrientedBoundary) :
    BoundaryCategory t B C ⥤₀ BoundaryCategory t A C :=
  fixLeft (stackFunctor t) x

abbrev stackRight (A : OrientedBoundary) (x : BoundaryCategory t B C) :
    BoundaryCategory t A B ⥤₀ BoundaryCategory t A C :=
  fixRight (stackFunctor t) x

abbrev sideBelow (x : BoundaryCategory t A B) (C D : OrientedBoundary) :
    BoundaryCategory t C D ⥤₀ BoundaryCategory t (both A C) (both B D) :=
  fixLeft (sideFunctor (degree_both ..) (degree_both ..) t) x

lemma encode_postW (x : BoundaryCategory t A B) (v : TangleAction S t B C) :
    (v.post (stackLeft x C)).encode = (constant S x).encode.comp v.encode := by
  rw [← encode_stack]
  exact NaturallyIso.encode ⟨fun _ => identityIso _, fun f => (square_refl ..).mpr
    (h_fixLeft _ _ (v.mapOnHomology f))⟩

lemma encode_postE (v : TangleAction S t A B) (x : BoundaryCategory t B C) :
    (v.post (stackRight A x)).encode = v.encode.comp (constant S x).encode := by
  rw [← encode_stack]
  exact NaturallyIso.encode ⟨fun _ => identityIso _, fun f => (square_refl ..).mpr
    (h_fixRight _ (v.mapOnHomology f) _)⟩

lemma encode_postS (x : BoundaryCategory t A B) (v : TangleAction S t C D) :
    (v.post (sideBelow x C D)).encode = (constant S x).encode.tensor v.encode := by
  rw [← encode_beside]
  exact NaturallyIso.encode ⟨fun _ => identityIso _, fun f => (square_refl ..).mpr
      (h_fixLeft _ _ (v.mapOnHomology f))⟩

lemma loop_encode {F : BoundaryCategory t A B ⥤₀ BoundaryCategory t C D}
    {G : BoundaryCategory t C D ⥤₀ BoundaryCategory t A B}
    (h : (((identityAction t A B).post F).post G).encode = (identityAction t A B).encode) :
    LeftInverseUpToIso F G :=
  (encode_eq ..).mp h

end TangleAction

end

end OAI.Geometry.Skein.SignedDisk.Generators

namespace OAI.Geometry.Skein.SignedDisk.Generators

noncomputable section

set_option maxRecDepth 2000

open Projection
open Lee.Diagram (OrientedBoundary Word Position Step)
open Function Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex SignedDisk
open WebSector ResolutionCube MovieMap

variable {A B C : OrientedBoundary}
variable {a b c : BoundaryDegree} {p q : Boundary}

set_option backward.isDefEq.respectTransparency false
open OAI.CategoryTheory.TwistedComplex OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso (Square)
variable {S T U : CategoryTheory.BigradedDG.Morita.BundledCategory} {t : Base}

variable {r s g h : Boundary}
set_option backward.isDefEq.lazyProjDelta false

structure GeneratorLayouts where
  stackIso {p q r : Boundary} (x : MovieMap.BasedTangle p q) (y : MovieMap.BasedTangle q r) :
    HomologyIso (ResolutionCube.stack x.formalComplex y.formalComplex) (x.stack y .mid).formalComplex
  stackIso_sq {p q r : Boundary} {x x' : MovieMap.BasedTangle p q} {y y' : MovieMap.BasedTangle q r} (m : BasedMovie x x') (n : BasedMovie y y') :
    Square (stackIso x y) (stackIso x' y') (stackMaps m.formalMap n.formalMap) (m.stack n .mid).formalMap
  sideIso {p q r s : Boundary} (x : MovieMap.BasedTangle p q) (y : MovieMap.BasedTangle r s) :
    HomologyIso (juxtapose (degree_both ..) (degree_both ..) x.formalComplex y.formalComplex) (x.join y .mid).formalComplex
  sideIso_sq {p q r s : Boundary} {x x' : MovieMap.BasedTangle p q} {y y' : MovieMap.BasedTangle r s}
      (m : BasedMovie x x') (n : BasedMovie y y') :
    Square (sideIso x y) (sideIso x' y')
      (sideMaps (degree_both ..) (degree_both ..) m.formalMap n.formalMap) (m.join n .mid).formalMap

lemma stationary_map (x : MovieMap.BasedTangle p q) :
    x.still.formalMap = identityMap x.formalComplex :=
  x.toTangle.formalMap_still

abbrev OrderedBoundaryCategory (t : Base) (p q : Boundary) := BoundaryCategory t p.boundary q.boundary

def tangleValue (t : Base) (x : MovieMap.BasedTangle p q) : OrderedBoundaryCategory t p q :=
  match t with
  | .formal => x.formalComplex
  | .special => ResolutionCube.reduce x.formalComplex

lemma tangleValue_link {x y : MovieMap.BasedTangle p q} (t) (l : Isotopic x y) :
    Nonempty (HomologyIso (tangleValue t x) (tangleValue t y)) := by
  cases t
  · exact ⟨l.some.isotopy.formalIso⟩
  · exact ⟨reduceIso l.some.isotopy.formalIso⟩

lemma tangleValue_adapter {s t : OrderedEnds A} {x : Generators.BasedTangle s t}
    (k : BoundaryConnector x) (b) :
    Nonempty (HomologyIso (tangleValue b x) (unitComplex b
          (ResolutionCube.rowModel.degree A))) := by
  let m : HomologyIso (unitComplex .formal (ResolutionCube.rowModel.degree A)) x.formalComplex :=
    (structureData.unitIso _).iso.trans (named_via k.via).diagramIso
  cases b
  · exact ⟨m.symm⟩
  · exact ⟨((reduceUnitIso _).trans (reduceIso m)).symm⟩

lemma tangleValue_stack (H : GeneratorLayouts) (t) (x : MovieMap.BasedTangle p q)
    (y : MovieMap.BasedTangle q r) :
    Nonempty (HomologyIso (ResolutionCube.stack (tangleValue t x) (tangleValue t y))
        (tangleValue t (x.stack y .mid))) := by
  cases t
  · exact ⟨H.stackIso _ _⟩
  · exact ⟨(reduceStackIso ..).trans (reduceIso (H.stackIso ..))⟩

lemma tangleValue_join (H : GeneratorLayouts) (t) (x : MovieMap.BasedTangle p q)
    (y : MovieMap.BasedTangle r s) :
    Nonempty (HomologyIso (juxtapose (degree_both ..) (degree_both ..) (tangleValue t x)
          (tangleValue t y))
      (tangleValue t (x.join y .mid))) := by
  cases t
  · exact ⟨H.sideIso _ _⟩
  · exact ⟨(reduceSideIso ..).trans (reduceIso (H.sideIso ..))⟩

namespace GeneratorLayouts

open TangleAction

variable (H : GeneratorLayouts)

private lemma encode_adapter {x : MovieMap.BasedTangle p q} (k : BoundaryConnector x) :
    (constant S (tangleValue t x)).encode = (actionModel S t).id p.row := by
  obtain ⟨B, f, g, h⟩ := q
  have l : p.boundary = B := k.boundary_eq
  subst B
  let r : Boundary := ⟨_, f, g, h⟩
  exact (NaturallyIso.encode (NaturallyIso.constant (S := S)
    (tangleValue_adapter (s := p.orderedEnds rfl) (t := r.orderedEnds rfl) k t).some)).trans
      (encode_wire _)

def copy (H : GeneratorLayouts) (S : CategoryTheory.BigradedDG.Morita.BundledCategory) (t) :
    PlanarQuotient.DiagramSystem.Comparison placementModel (actionModel S t) where
  imageClass x := (constant S (tangleValue t x)).encode
  source _ := rfl
  target _ := rfl
  hasElementaryRep _ := (actionModel S t).hasElementaryRep (show PreservesDegreeZero _ from PreservesDegreeZero.constant _)
  rel l := (NaturallyIso.constant (tangleValue_link t l).some).encode
  identityOfEq e := encode_adapter (connector_good e)
  stack u v := by
    rw [← encode_stack]
    exact (((stack_constant ..).trans (NaturallyIso.constant
      (tangleValue_stack H t u v).some)).symm.encode)
  beside u v := by
    refine ⟨OrderedPlacements.mid, ?_⟩
    rw [← encode_beside]
    exact (((beside_constant ..).trans (NaturallyIso.constant
      (tangleValue_join H t u v).some)).symm.encode)

end GeneratorLayouts

end

end OAI.Geometry.Skein.SignedDisk.Generators
