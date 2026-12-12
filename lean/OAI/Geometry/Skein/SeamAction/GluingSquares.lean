import OAI.Geometry.Manifold.Collars.SeparatingBicollars
import OAI.Geometry.Skein.BicollarSeam
import OAI.Geometry.Skein.Collar.LiftingArrows
import OAI.Geometry.Skein.SeamAction.Attachment
import OAI.Geometry.Skein.SeamAction.IncidenceOperations
import OAI.Geometry.Skein.SeamClosure
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles

/-!
Attaching on either side and then gluing agrees with the corresponding joint placement.
-/

namespace OAI.Geometry.Skein.SeamAction.LeftRightSquare

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.BarGluing

section
universe u v
variable {C : Type u} [SubstitutionSystem.{v} C]

def component (a d e : C) : ContextPartition ctx⟦a, d, e⟧ ctx⟦d⟧ ctx⟦a, e⟧ :=
  ContextPartition.second ..

def object (a d e : C) : ContextPartition ctx⟦a, d, e⟧ ctx⟦a, d⟧ ctx⟦e⟧ :=
  .consLeft a (.consLeft d (.leftEmpty _))

variable {a d d' e e' m : C}

def east (d : C) (f : BarGluing.ActiveMap ctx⟦a, e⟧ ctx⟦e'⟧) :
    BarGluing.ActiveMap ctx⟦a, d, e⟧ ctx⟦d, e'⟧ :=
  splitMap (component a d e) (𝟙 _) f

def west (e : C) (f : BarGluing.ActiveMap ctx⟦a, d⟧ ctx⟦d'⟧) :
    BarGluing.ActiveMap ctx⟦a, d, e⟧ ctx⟦d', e⟧ :=
  splitMap (object a d e) f (𝟙 _)

def top (a : C) (f : BarGluing.ActiveMap ctx⟦d, e⟧ ctx⟦m⟧) :
    BarGluing.ActiveMap ctx⟦a, d, e⟧ ctx⟦a, m⟧ :=
  splitMap (ContextPartition.first a ctx⟦d,e⟧) (𝟙 _) f

universe u' v'
variable {D : Type u'} [SubstitutionSystem.{v'} D] {p : C → D} (r : SubstitutionMap p)

theorem move_east (d : C) (f : BarGluing.ActiveMap ctx⟦a, e⟧ ctx⟦e'⟧) :
    r.activeMap (east d f) = east (p d) (a := p a) (e := p e) (e' := p e') (r.activeMap f) := by
  unfold east
  rw [SubstitutionMap.map_glue, SubstitutionMap.activeMap_id]
  rfl

theorem move_west (e : C) (f : BarGluing.ActiveMap ctx⟦a, d⟧ ctx⟦d'⟧) :
    r.activeMap (west e f) = west (p e) (a := p a) (d := p d) (d' := p d') (r.activeMap f) := by
  unfold west
  rw [SubstitutionMap.map_glue, SubstitutionMap.activeMap_id]
  rfl

end

open EnhancedSewing Collar
variable {h : PhaseMode} {a d d' e e' m n : BoundaryColor h}
    {z : BarGluing.ActiveMap ctx⟦d, e⟧ ctx⟦m⟧}
    {s : BarGluing.ActiveMap ctx⟦a, m⟧ ctx⟦n⟧}

private abbrev extension (Z : ArrowLift z) (S : ArrowLift s) : ArrowLift (top a z ≫ s) :=
  S.precompPair (ContextPartition.first a _) (.refl a) Z

variable (Z : ArrowLift z) (S : ArrowLift s)

private theorem lifted_left (p) :
    (extension Z S).route (0 : Fin 3) p = S.route (0 : Fin 2) p :=
  S.precompPair_left (ContextPartition.first a ctx⟦d,e⟧) (.refl a) Z (0 : Fin 1) p

private theorem lifted_right (i : Fin 2) (p) :
    (extension Z S).route i.succ p =
      S.route (1 : Fin 2) (Z.route i p) :=
  S.precompPair_right (ContextPartition.first a ctx⟦d,e⟧) (.refl a) Z i p

theorem east_square
    {f : BarGluing.ActiveMap ctx⟦a, e⟧ ctx⟦e'⟧}
    {w : BarGluing.ActiveMap ctx⟦d, e'⟧ ctx⟦n⟧}
    (F : ArrowLift f) (W : ArrowLift w)
    (mk : ∀ p, W.route (1 : Fin 2) (F.route (0 : Fin 2) p) = S.route (0 : Fin 2) p)
    (ps : ∀ p, W.route (1 : Fin 2) (F.route (1 : Fin 2) p) =
        S.route (1 : Fin 2) (Z.route (1 : Fin 2) p))
    (idle : ∀ p, W.route (0 : Fin 2) p = S.route (1 : Fin 2) (Z.route (0 : Fin 2) p)) :
    east d f ≫ w = top a z ≫ s := by
  refine ArrowLift.align (W.precompPair (component a d e) (.refl d) F) (extension Z S) ?_
  intro i p
  fin_cases i
  · exact (W.precompPair_right (component a d e) (.refl d) F (0 : Fin 2) p).trans
      ((mk p).trans (lifted_left Z S p).symm)
  · exact (W.precompPair_left (component a d e) (.refl d) F (0 : Fin 1) p).trans
      ((idle p).trans (lifted_right Z S 0 p).symm)
  · exact (W.precompPair_right (component a d e) (.refl d) F (1 : Fin 2) p).trans
      ((ps p).trans (lifted_right Z S 1 p).symm)

theorem west_square
    {f : BarGluing.ActiveMap ctx⟦a, d⟧ ctx⟦d'⟧}
    {w : BarGluing.ActiveMap ctx⟦d', e⟧ ctx⟦n⟧}
    (F : ArrowLift f) (W : ArrowLift w)
    (mk : ∀ p, W.route (0 : Fin 2) (F.route (0 : Fin 2) p) = S.route (0 : Fin 2) p)
    (ps : ∀ p, W.route (0 : Fin 2) (F.route (1 : Fin 2) p) =
        S.route (1 : Fin 2) (Z.route (0 : Fin 2) p))
    (idle : ∀ p, W.route (1 : Fin 2) p = S.route (1 : Fin 2) (Z.route (1 : Fin 2) p)) :
    west e f ≫ w = top a z ≫ s := by
  refine ArrowLift.align (W.precompPair (object a d e) F (.refl e)) (extension Z S) ?_
  intro i p
  fin_cases i
  · exact (W.precompPair_left (object a d e) F (.refl e) (0 : Fin 2) p).trans
      ((mk p).trans (lifted_left Z S p).symm)
  · exact (W.precompPair_left (object a d e) F (.refl e) (1 : Fin 2) p).trans
      ((ps p).trans (lifted_right Z S 0 p).symm)
  · exact (W.precompPair_right (object a d e) F (.refl e) (0 : Fin 1) p).trans
      ((idle p).trans (lifted_right Z S 1 p).symm)

end

end OAI.Geometry.Skein.SeamAction.LeftRightSquare

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

open scoped OAI.CategoryTheory.DG
open EnhancedSewing.Seam.Split

namespace Cutting
variable (S : Cutting P Q) (c : (S.seam h).Split)

private abbrev w (S : Cutting P Q) (h : PhaseMode) := closedSite h S.whole

section hall

private theorem coreH :
    (S.seam h).ambient.region.core = S.window.core := by
  unfold CollaredRegion.core; refine congrArg (·ᶜ) ?_
  ext z
  constructor
  · rintro ⟨⟨x|x,u⟩,rfl⟩
    · exact ⟨(x, u), rfl⟩
    · cases x
  · rintro ⟨⟨x, u⟩, rfl⟩; exact ⟨(.inl x, u), rfl⟩

private abbrev pairingDataStroke (h : PhaseMode) :
    Embedding S.window (S.seam h).ambient.region where
  ambient := .refl _
  core := S.coreH.symm.subset
  base := Sum.inl
  localDiffeo := hereInl _ _
  profile _ := .refl
  fin := finite_range_const
  slot _ _ := rfl
  anchor _ b _ := by cases b <;> exact ⟨trivial,tendsto_id⟩

private abbrev UnaryInput := ↥(univ : Set (Fin 1))

private def pairingDataStrokes (h : PhaseMode) (i : UnaryInput) :
    Embedding (ctx⟦S.wholeContext h⟧.color i.val).region (S.seam h).ambient.region :=
  Fin.cases (motive := fun j => Embedding (ctx⟦S.wholeContext h⟧.color j).region _)
    (S.pairingDataStroke h) (fun j => Fin.elim0 j) i.val

def pairingDataJoinSides (h : PhaseMode) :
    Placement ctx⟦S.wholeContext h⟧.color (S.seam h).ambient where
  used := univ
  active := {
    embeddings := S.pairingDataStrokes h
    disjoint_ranges := fun _ _ ne => (ne (Subsingleton.elim (α := UnaryInput) ..)).elim
    flow y := by
      rcases y with x | x; swap; · cases x
      refine FiberLabels.consistent_single ⟨⟨0, trivial⟩, x, rfl⟩ ?_
        (fun s => (sumLabels_inl (U := Y.toOpenManifold) 0 (single true (S.w h).ends s) x).symm)
      rintro ⟨⟨i, _⟩, x', e⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      obtain rfl := Sum.inl.inj e
      rfl
  }

theorem pairingDataJoinSides_used : (S.pairingDataJoinSides h).used = univ := rfl

theorem pairingDataJoinSides_total : (S.pairingDataJoinSides h).active.covered = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨0, trivial⟩, x, rfl⟩

end hall

def sideIntoJoint (b : Bool) :
    Manifold.Collars.OrientedEmbedding ((S.boundaryPiece b).sideChamber b).inside
      c.cutPiece.inside :=
  Manifold.Collars.InteriorCuts.pull (S.insert b) c.join (fun x => by
    change _ ∈ range _
    rw [c.complement]
    rintro ⟨y, e⟩; exact S.heart_not b y ⟨x, e.symm⟩)

theorem sideIntoJoint_join (b x) :
    c.join.f ((S.sideIntoJoint c b).f x) = (S.insert b).f x :=
  Manifold.Collars.InteriorCuts.pull_val ..

theorem sideIntoJoint_cover (z : c.cutPiece.inside.X) :
    ∃ b, z ∈ range (S.sideIntoJoint c b).f := by
  have hz : c.join.f z ∈ range c.join.f := mem_range_self z
  rw [c.complement] at hz
  obtain ⟨b, x, hx⟩ := (S.cover _).resolve_left hz
  exact ⟨b, x, c.join.inj ((S.sideIntoJoint_join ..).trans hx)⟩

theorem sideIntoJoint_disjoint {a b} (h : a ≠ b) :
    Disjoint (range (S.sideIntoJoint c a).f) (range (S.sideIntoJoint c b).f) := by
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, e⟩
  apply h
  refine S.same_side (x := x) (y := y) ?_
  rw [← S.sideIntoJoint_join c, ← S.sideIntoJoint_join c, e]

theorem sideIntoJoint_slot (b x t) :
    (S.sideIntoJoint c b).f (((S.boundaryPiece b).window b).slot (x, t)) =
    c.cutWindow.slot (face (closedSite h S.whole) b x, t) := by
  apply c.join.inj
  rw [sideIntoJoint_join, insert_slot, c.join_face_slot]; rfl

theorem sideIntoJoint_core (b) :
    MapsTo (S.sideIntoJoint c b).f ((S.boundaryPiece b).window b).core c.cutWindow.core := by
  intro x hx
  rw [← c.join_core, sideIntoJoint_join, coreH]
  exact S.insert_core b hx

def sideIntoJointStroke (b : Bool) : Embedding ((S.boundaryPiece b).window b) c.cutWindow where
  ambient := S.sideIntoJoint c b
  core := S.sideIntoJoint_core c b
  base := face _ b
  localDiffeo := face_here _ b
  profile _ := .refl
  fin := finite_range_const
  slot := S.sideIntoJoint_slot c b
  anchor x i hi := by
    rw [show i = b from hi]
    constructor
    · cases b <;> exact (c.cutAnchor_face ..).mpr rfl
    · cases b <;> exact tendsto_id

variable (p q : SurfacePoints h Y)

abbrev sides (_S : Cutting P Q) (p q : SurfacePoints h Y) :=
  ctx⟦P.west q, Q.east p⟧

private abbrev SideInputs := ↥(univ : Set (Fin 2))

private def sideSlots (i : SideInputs) : Embedding ((S.sides p q).color i.val).region c.cutWindow :=
  Fin.cases (motive := fun j => Embedding ((S.sides p q).color j).region c.cutWindow)
    (S.sideIntoJointStroke c false) (Fin.cases (S.sideIntoJointStroke c true)
        (fun j => Fin.elim0 j)) i.val

private theorem flow (y) :
    (fiberLabels (fun i : SideInputs => ((S.sides p q).color i.val).boundaryData)
      (c.cutColor p q).boundaryData (S.sideSlots c p q) y).Consistent := by
  rcases cases_face y with ⟨b,x,rfl⟩ | ⟨x,rfl⟩; swap; · cases x
  have he (i) := (triple_face (w := S.w h) (single true p i)
      (single false q i) (single true (S.w h).ends i) b x).symm
  cases b
  · refine FiberLabels.consistent_single ⟨⟨0, trivial⟩, x, rfl⟩ ?_ (by intro s; specialize he s; cases s <;> exact he)
    rintro ⟨⟨i, _⟩, x', e⟩
    fin_cases i <;> cases e; rfl
  · refine FiberLabels.consistent_single ⟨⟨1, trivial⟩, x, rfl⟩ ?_ (by intro s; specialize he s; cases s <;> exact he)
    rintro ⟨⟨i, _⟩, x', e⟩
    fin_cases i <;> cases e; rfl

def joinSides : Placement (S.sides p q).color (c.cutColor p q) where
  used := univ
  active := {
    embeddings := S.sideSlots c p q
    disjoint_ranges := by
      rintro ⟨i, _⟩ ⟨j, _⟩ ne
      change Fin 2 at i j
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact S.sideIntoJoint_disjoint c Bool.false_ne_true
      · exact S.sideIntoJoint_disjoint c (Ne.symm Bool.false_ne_true)
      · exact (ne rfl).elim
    flow := S.flow c p q
  }

theorem joinSides_used : (S.joinSides c p q).used = univ := rfl

theorem joinSides_total : (S.joinSides c p q).active.covered = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
  obtain ⟨b, hz⟩ := S.sideIntoJoint_cover c z
  cases b
  · exact ⟨⟨0, trivial⟩, hz⟩
  · exact ⟨⟨1, trivial⟩, hz⟩

end Cutting

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

open _root_.CategoryTheory OAI.CategoryTheory.DG

namespace BoundaryPiece

abbrev eastMove (Q : BoundaryPiece Y) (p q : SurfacePoints h Y) (u : SideAttachment true) :
    BarGluing.ActiveMap ctx⟦intervalColor p q, Q.east q⟧ ctx⟦Q.east p⟧ :=
  (Q.rightInsertion p q u).toArrow (eq_univ_of_forall (Q.eastAttaches p q u).mem)

abbrev westMove (P : BoundaryPiece Y) (p q : SurfacePoints h Y) (u : SideAttachment false) :
    BarGluing.ActiveMap ctx⟦intervalColor p q, P.west p⟧ ctx⟦P.west q⟧ :=
  (P.leftInsertion p q u).toArrow (eq_univ_of_forall (P.westAttaches p q u).mem)

end BoundaryPiece

namespace Cutting
variable (S : Cutting P Q) (c : (S.seam h).Split) (p q r : SurfacePoints h Y)

abbrev gluingSystemMove :
    BarGluing.ActiveMap (S.sides p p) ctx⟦S.wholeContext h⟧ :=
  (S.join p).toArrow (S.join_used p)

abbrev pairingDataMove (h : PhaseMode) :
    BarGluing.ActiveMap ctx⟦S.wholeContext h⟧ ctx⟦(S.seam h).ambient⟧ :=
  (S.pairingDataJoinSides h).toArrow S.pairingDataJoinSides_used

abbrev joinSidesMove :
    BarGluing.ActiveMap (S.sides p q) ctx⟦c.cutColor p q⟧ :=
  (S.joinSides c p q).toArrow (S.joinSides_used c p q)

private def jointPlacement : ArrowLift (S.joinSidesMove c p q) :=
  ⟨S.joinSides c p q, rfl⟩

abbrev closeMove :
    BarGluing.ActiveMap ctx⟦c.cutColor p p⟧ ctx⟦(S.seam h).ambient⟧ :=
  (c.realizeClose p).toArrow (eq_univ_of_forall (c.realizeClose_mem p))

abbrev leftMove (u : SideAttachment true) :
    BarGluing.ActiveMap ctx⟦intervalColor p q, c.cutColor q r⟧ ctx⟦c.cutColor p r⟧ :=
  (c.realizeLeft p q r u).toArrow (c.realizeLeft_both ..).used

abbrev rightMove (u : SideAttachment false) :
    BarGluing.ActiveMap ctx⟦intervalColor q r, c.cutColor p q⟧ ctx⟦c.cutColor p r⟧ :=
  (c.realizeRight p q r u).toArrow (c.realizeRight_both ..).used

theorem joinSides_close :
    S.gluingSystemMove p ≫ S.pairingDataMove h = S.joinSidesMove c p p ≫ S.closeMove c p := by
  let l : ArrowLift (S.gluingSystemMove p) := ⟨S.join p, rfl⟩
  let r : ArrowLift (S.pairingDataMove h) := ⟨S.pairingDataJoinSides h, rfl⟩
  let g : ArrowLift (S.closeMove c p) := ⟨c.realizeClose p, rfl⟩
  refine ArrowLift.align (r.after l) (g.after (S.jointPlacement c p p)) ?_
  intro i x
  rw [ArrowLift.after_route, ArrowLift.after_route,
      show g.route (0 : Fin 1) = c.join.f from c.realizeClose_leg p]
  fin_cases i
  · exact (S.sideIntoJoint_join c false x).symm
  · exact (S.sideIntoJoint_join c true x).symm

private theorem compat {b} {u : SideAttachment b} {l g i j}
    (h : AttachmentLaws (S.boundaryPiece b) u l g)
    (k : c.InsertsCylinder u i j) :
    (∀ p, (S.sideIntoJoint c b).f (l.f p) = i p) ∧
      (∀ p, (S.sideIntoJoint c b).f (g.f p) = j ((S.sideIntoJoint c b).f p)) ∧
        (∀ p, (S.sideIntoJoint c (!b)).f p = j ((S.sideIntoJoint c (!b)).f p)) := by
  have slot (b y t) :
      (S.sideIntoJoint c b).f (((S.boundaryPiece b).window b).slot (y, t)) = c.slot b (y, t) :=
    S.sideIntoJoint_slot ..
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, t⟩
    rw [h.left, slot, k.slot_eq_reparametrized]; rfl
  · intro p
    by_cases h' : p ∈ range ((S.boundaryPiece b).window b).slot
    · obtain ⟨⟨x, t⟩, rfl⟩ := h'
      rw [h.slot, slot, slot, k.reparametrization.slot, SideAttachment.profiles_self]
    · rw [h.core h']
      exact (k.fixes (by
        rintro ⟨⟨x, t⟩, e⟩
        exact h' ⟨(x, t), (S.sideIntoJoint c b).inj ((slot ..).trans e)⟩)).symm
  · intro p
    exact (k.fixes (by
      rintro ⟨⟨x, t⟩, e⟩
      exact disjoint_right.mp (S.sideIntoJoint_disjoint c (show b ≠ (!b) by cases b <;> decide))
        (mem_range_self p) ⟨_, (slot ..).trans e⟩)).symm

theorem joinSides_left (u : SideAttachment true) :
    LeftRightSquare.east (P.west r) (Q.eastMove p q u) ≫ S.joinSidesMove c p r =
      LeftRightSquare.top (intervalColor p q) (S.joinSidesMove c q r) ≫ S.leftMove c p q r u :=
  let ⟨mk1, ps, idle⟩ := S.compat c (b := true)
    (Q.eastAttaches p q u).legs (c.realizeLeft_both p q r u).legs
  LeftRightSquare.east_square
    (S.jointPlacement c q r) ⟨c.realizeLeft p q r u, rfl⟩
    ⟨Q.rightInsertion p q u, rfl⟩ (S.jointPlacement c p r) mk1 ps idle

theorem joinSides_right (u : SideAttachment false) :
    LeftRightSquare.west (Q.east p) (P.westMove q r u) ≫ S.joinSidesMove c p r =
      LeftRightSquare.top (intervalColor q r) (S.joinSidesMove c p q) ≫ S.rightMove c p q r u :=
  let ⟨mk1, ps, idle⟩ := S.compat c (b := false)
    (P.westAttaches q r u).legs (c.realizeRight_both p q r u).legs
  LeftRightSquare.west_square
    (S.jointPlacement c p q) ⟨c.realizeRight p q r u, rfl⟩
    ⟨P.leftInsertion q r u, rfl⟩ (S.jointPlacement c p r) mk1 ps idle

end Cutting

end

end OAI.Geometry.Skein.SeamAction

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

open _root_.CategoryTheory OAI.CategoryTheory.DG LeftRightSquare
open OAI.CategoryTheory.DG.SplitSeam

namespace CutAction
variable {d : SplitSeam.{0}} (R : CutAction h Y d) (k : d.Pair) (o : d.Closed)

abbrev twoSplitDiagrams :=
  k.preservesCuts.activeCat ⋙ R.rename.preservesSlots.toPreservesCuts.activeCat

abbrev splitData : Cutting (R.west k.west) (R.east k.east) :=
  R.cutting (k.opens o)

variable (c : ((R.splitData k o).seam h).Split)

abbrev oneSideChamber :=
  (c.rename R.markingAssignment).preservesSlots.toPreservesCuts.activeCat

variable (p q r : d.Node)

private theorem pairL :
    k.preservesCuts.activeCat.map (Seam.left p q r) =
      east (.west k.west r) (actEast k.east p q) := by
  apply ActiveCat.Hom.ext
  apply ext_arrow
  exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))

private theorem pairR :
    k.preservesCuts.activeCat.map (Seam.right p q r) =
      west (.east k.east p) (actWest k.west q r) := by
  apply ActiveCat.Hom.ext
  apply ext_arrow
  exact Fin.cases (by rfl) (Fin.cases (by rfl) (fun i => Fin.elim0 i))

theorem splitDiagrams_left (u : SideAttachment true) :
    (R.twoSplitDiagrams k).map (Seam.left p q r) =
    east ((R.west k.west).west (R.eye r))
      ((R.east k.east).eastMove (R.eye p) (R.eye q) u) := by
  have h : R.rename.activeMap (actEast k.east p q) =
      (R.east k.east).eastMove (R.eye p) (R.eye q) u := by
    apply ActiveCat.Hom.ext
    exact R.map_enterE p q k.east u
  change R.rename.activeMap _ = _
  rw [pairL, LeftRightSquare.move_east, h]
  rfl

theorem splitDiagrams_right (u : SideAttachment false) :
    (R.twoSplitDiagrams k).map (Seam.right p q r) =
    west ((R.east k.east).east (R.eye p))
      ((R.west k.west).westMove (R.eye q) (R.eye r) u) := by
  have h : R.rename.activeMap (actWest k.west q r) =
      (R.west k.west).westMove (R.eye q) (R.eye r) u := by
    apply ActiveCat.Hom.ext
    exact R.map_enterD q r k.west u
  change R.rename.activeMap _ = _
  rw [pairR, LeftRightSquare.move_west, h]
  rfl

theorem splitDiagrams_close :
    (R.twoSplitDiagrams k).map (Seam.close p o) = (R.splitData k o).gluingSystemMove (R.eye p) := by
  change R.rename.activeMap _ = _
  rw [k.close]
  apply ActiveCat.Hom.ext
  exact R.map_enterZ p (k.opens o)

theorem sideChamber_left (u : SideAttachment true) :
    (R.oneSideChamber k o c).map (Seam.left p q r) =
      (R.splitData k o).leftMove c (R.eye p) (R.eye q) (R.eye r) u := by
  apply ActiveCat.Hom.ext
  exact c.map_left R.markingAssignment u p q r

theorem sideChamber_right (u : SideAttachment false) :
    (R.oneSideChamber k o c).map (Seam.right p q r) =
      (R.splitData k o).rightMove c (R.eye p) (R.eye q) (R.eye r) u := by
  apply ActiveCat.Hom.ext
  exact c.map_right R.markingAssignment u p q r

theorem sideChamber_close :
    (R.oneSideChamber k o c).map (Seam.close p o) =
      (R.splitData k o).closeMove c (R.eye p) := by
  apply ActiveCat.Hom.ext
  exact c.map_close R.markingAssignment p o

open OAI.CategoryTheory.DG.Seam.Color

abbrev joinSidesM :
    let x := ActiveCat.mk ctx⟦@bimodule d.toSeam p q⟧
    (R.twoSplitDiagrams k).obj x ⟶ (R.oneSideChamber k o c).obj x :=
  (R.splitData k o).joinSidesMove c (R.eye p) (R.eye q)

abbrev joinSidesZ :
    let z := ActiveCat.mk ctx⟦@Seam.Color.join d.toSeam o⟧
    (R.twoSplitDiagrams k).obj z ⟶ (R.oneSideChamber k o c).obj z :=
  (R.splitData k o).pairingDataMove h

abbrev joinSidesAM (p q r s : d.Node) :
    let x := ActiveCat.mk ctx⟦@arrow d.toSeam p q, bimodule r s⟧
    (R.twoSplitDiagrams k).obj x ⟶ (R.oneSideChamber k o c).obj x :=
  LeftRightSquare.top (intervalColor (R.eye p) (R.eye q))
    ((R.splitData k o).joinSidesMove c (R.eye r) (R.eye s))

theorem joinSides_left :
    (R.twoSplitDiagrams k).map (Seam.left p q r) ≫ R.joinSidesM k o c p r =
      R.joinSidesAM k o c p q q r ≫ (R.oneSideChamber k o c).map (Seam.left p q r) := by
  obtain ⟨d, -⟩ := SeamNormalization.Depth.exists_lt (show 0 < (1 : ℝ) from zero_lt_one)
  rw [R.splitDiagrams_left k p q r (d.step true), R.sideChamber_left k o c p q r (d.step true)]
  exact (R.splitData k o).joinSides_left c (R.eye p) (R.eye q) (R.eye r) _

theorem joinSides_right :
    (R.twoSplitDiagrams k).map (Seam.right p q r) ≫ R.joinSidesM k o c p r =
      R.joinSidesAM k o c q r p q ≫ (R.oneSideChamber k o c).map (Seam.right p q r) := by
  obtain ⟨d, -⟩ := SeamNormalization.Depth.exists_lt (show 0 < (1 : ℝ) from zero_lt_one)
  rw [R.splitDiagrams_right k p q r (d.step false), R.sideChamber_right k o c p q r (d.step false)]
  exact (R.splitData k o).joinSides_right c (R.eye p) (R.eye q) (R.eye r) _

theorem joinSides_close :
    (R.twoSplitDiagrams k).map (Seam.close p o) ≫ R.joinSidesZ k o c =
      R.joinSidesM k o c p p ≫ (R.oneSideChamber k o c).map (Seam.close p o) := by
  rw [R.splitDiagrams_close, R.sideChamber_close]
  exact (R.splitData k o).joinSides_close c (R.eye p)

end CutAction

end

end OAI.Geometry.Skein.SeamAction
