import OAI.Geometry.ExoticSphere.CollarSlots.PlacementSquares
import OAI.Geometry.Skein.SeamGrammar.Interpretation
import OAI.Geometry.Skein.SeamLayouts

/-!
A vacuum boundary condition on a seam determines four induced slots and their placements.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein.EnhancedSewing Skein.Collar Skein.SeamAction OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.SplitSeam _root_.CategoryTheory Skein.SeamGrammar

variable {d : SplitSeam.{0}} {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
  {R : IncidenceData h Y d} {L : KeyColors d.Slot}

namespace VacuumSeam

structure VacuumSlot (R : IncidenceData h Y d) where
  color : d.Slot
  vacant : (R.markedBoundary color).boundaryData = 0

abbrev VacuumSlot.context (x : VacuumSlot R) : VacuumContext h where
  ctx := ctx⟦R.markedBoundary x.color⟧
  keys_zero i := by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    exact x.vacant

abbrev VacuumSlot.slot (x : VacuumSlot R) := ctx⟦x.color⟧

abbrev VacuumSlot.raw (x : VacuumSlot R) := x.slot.post R.markedBoundary

abbrev VacuumSlot.Line (x y : VacuumSlot R) := EdgeLayout d.anchorSystem x.color y.color

variable (x y : VacuumSlot R)

private def atOne {C : Fin 1 → Type*} (a : C 0) : ∀ i, C i :=
  fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ a

private lemma factorsThroughCuts {ι : Type} {V : ι → CollaredRegion} {W : CollaredRegion}
    (a : ∀ i, BoundaryData h (V i)) (b : BoundaryData h W)
    (g : ∀ i, Embedding (V i) W)
    (ha : ∀ i, a i = 0) (hb : b = 0)
    (y) : (fiberLabels a b g y).Consistent := by
  cases hb
  refine FiberLabels.consistent_const (x := 0) (fun _ => rfl) ?_
  rintro ⟨i, z, _⟩ t
  change (g i).endpointMark (a i) z t = _
  rw [ha]
  unfold Embedding.endpointMark
  exact send_zero ((g i).localDiffeo z)

def insertion (p : x.Line y) : Placement x.raw.color (R.markedBoundary y.color) where
  used := univ
  active := {
    embeddings := fun i => atOne (C := fun j => Embedding (x.raw.color j).region (R.markedBoundary y.color).region)
       (R.placementSystem.embedding p) i.val
    disjoint_ranges := fun _ _ e => (e (Subtype.ext (Subsingleton.elim (α := Fin 1) ..))).elim
    flow := factorsThroughCuts _ _ _ (by
      rintro ⟨i, _⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
      exact x.vacant) y.vacant
  }

def placementFamily (p : x.Line y) : PlacementFamily x.raw y.raw where
  term := atOne (insertion x y p)
  disjoint_ranges := by intro _ _ _ _ _; exact Subsingleton.elim (α := Fin 1) ..

def familyMap (p : x.Line y) : space x.raw ⟶ space y.raw where
  next _ := (0 : Fin 1)
  leg := atOne (R.placementSystem.embedding p).ambient

lemma maps (p : x.Line y) : (placementFamily x y p).Maps (familyMap x y p) := by
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  exact ⟨trivial, rfl⟩

def realizedMap (p : x.Line y) : RealizedMap x.context y.context :=
  ⟨_, _, (maps x y p).format⟩

lemma identity (p : x.Line y) (z : Y.X) :
    (R.placementSystem.embedding p).base z = z :=
  R.placementSystem.f_port p () z

lemma eq_rename_map (p : x.Line y) (w : Values R.placementSystem.boundaryColor L)
    (f : x.slot ⟶ y.slot) (hf : Active f)
    (hd : R.placementSystem.Realizable w (f.term 0)) :
    (realizedMap x y p).inducedMap = (R.placementSystem.rename w).functor.map f := by
  change (placementFamily x y p).normalize.inducedMap = TermContext.normalization.map
    ((R.placementSystem.rename w).raw.map f)
  rw [PlacementFamily.format_inducedMap]
  apply congrArg
  apply TermContext.hom_ext
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  obtain ⟨b, eb, pass⟩ := hd
  change (insertion x y p).erase = (R.placementSystem.rename w).term (f.term 0)
  rw [← eb]
  obtain ⟨j, hj⟩ := (TermContext.active_iff _).mp hf 0
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  have hb : (0 : Fin 1) ∈ b.used := by
    rw [← b.used_erase, eb]
    exact (Set.ext_iff.mp ((R.placementSystem.rename w).support (f.term 0)) _).mpr hj
  obtain ⟨q, e⟩ := pass _ hb

  apply Placement.Equivalent.erase_eq
  constructor
  · exact Set.ext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
      exact iff_of_true trivial hb
  · intro i h k
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    rw [e]
    exact R.placementSystem.embedding_same (p := p) (p' := q) (by funext; exact Subsingleton.elim ..)
  · intro i _ _ j _ _ z z' h
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    obtain rfl : z = z' := ((identity x y p z).symm.trans h).trans (identity x y p z')
    simp

lemma VacuumSlot.eq_rename_map (x : VacuumSlot R) (w : Values R.placementSystem.boundaryColor L)
    (f : ctx⟦⟧ ⟶ x.slot)
    (hd : R.placementSystem.Realizable w (f.term 0)) :
    x.context.vacuum = (R.placementSystem.rename w).functor.map f := by
  obtain ⟨b, eb, _⟩ := hd
  let u :
      PlacementFamily ((ctx⟦⟧ : TermContext d.Slot).post R.placementSystem.boundaryColor) x.raw :=
    ⟨atOne b, by intro _ _ _ _ _; exact Subsingleton.elim (α := Fin 1) ..⟩
  rw [VacuumContext.vacuum, PlacementFamily.nil_ext x.context.emptyPlacements u.normalize,
      PlacementFamily.format_inducedMap]
  change TermContext.normalization.map _ = TermContext.normalization.map
    ((R.placementSystem.rename w).raw.map f)
  refine congrArg _ (TermContext.hom_ext fun i => ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  exact eb

end VacuumSeam

structure VacuumSeam (R : IncidenceData h Y d) where
  node : d.Node
  vacant : R.eye node = 0
  westVertex : d.West
  eastVertex : d.East
  seamSlot : d.canJoin westVertex eastVertex

structure StripSquare where
  west : CollarProfile
  north : CollarProfile
  east : CollarProfile
  right : east.FixesEnd true (1/2)
  seam (t) : east.bandMap (north.bandMap t) = (halfProfile false).bandMap (west.bandMap t)

namespace VacuumSeam

variable (H : VacuumSeam R)

private lemma keys_zero {W : CollaredRegion} (a : BoundaryData h W)
    (e : a.ends = 0) (f : ∀ b, a.sideLabels b = 0) : a = 0 := by
  rcases a with ⟨_, _, _⟩
  cases e
  cases funext f
  rfl

def A : VacuumSlot R where
  color := .arrow H.node H.node
  vacant := by
    change intervalLabels (R.eye H.node) (R.eye H.node) = _
    rw [H.vacant]
    exact keys_zero _ rfl (by rintro (_|_) <;> rfl)

private lemma page_zero (P : BoundaryPiece Y) (b : Bool) :
    P.boundaryData b (R.eye H.node) = 0 := by
  rw [H.vacant]
  cases b <;> exact keys_zero _ rfl (by rintro (_|_) <;> rfl)

def D : VacuumSlot R := ⟨.west H.westVertex H.node, H.page_zero _ false⟩

def E : VacuumSlot R := ⟨.east H.eastVertex H.node, H.page_zero _ true⟩

def Z : VacuumSlot R := ⟨.join H.westVertex H.eastVertex H.seamSlot, rfl⟩

abbrev span := R.cutting H.seamSlot

variable (k : StripSquare)

def west : H.A.Line H.D := ElementaryLayouts.cylinder k.west

def north : H.A.Line H.E := ElementaryLayouts.cylinder k.north

def south : H.D.Line H.Z := ElementaryLayouts.westIntoWhole _ (halfProfile_fixesEnd false)

def east : H.E.Line H.Z := ElementaryLayouts.eastIntoWhole _ k.right

def westPlace :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside
      ((R.west H.westVertex).sideChamber false).inside :=
  (R.placementSystem.embedding (H.west k)).ambient

def northPlace :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside
      ((R.east H.eastVertex).sideChamber true).inside :=
  (R.placementSystem.embedding (H.north k)).ambient

def southPlace :
    Manifold.Collars.OrientedEmbedding ((R.west H.westVertex).sideChamber false).inside
      H.span.whole :=
  (R.placementSystem.embedding H.south).ambient

def eastPlace :
    Manifold.Collars.OrientedEmbedding ((R.east H.eastVertex).sideChamber true).inside
      H.span.whole :=
  (R.placementSystem.embedding (H.east k)).ambient

lemma west_slot (x t) :
    (H.westPlace k).f (x, t) =
      ((R.west H.westVertex).window false).slot (x, k.west.bandMap t) :=
  (R.placementSystem.embedding_matches (H.west k)).slot () x t

lemma north_slot (x t) :
    (H.northPlace k).f (x, t) =
      ((R.east H.eastVertex).window true).slot (x, k.north.bandMap t) :=
  (R.placementSystem.embedding_matches (H.north k)).slot () x t

lemma south_slot (x t) :
    H.southPlace.f (((R.west H.westVertex).window false).slot (x, t)) =
      H.span.window.slot (x, (halfProfile false).bandMap t) :=
  (R.placementSystem.embedding_matches H.south).slot () x t

lemma east_slot (x t) :
    (H.eastPlace k).f (((R.east H.eastVertex).window true).slot (x, t)) =
      H.span.window.slot (x, k.east.bandMap t) :=
  (R.placementSystem.embedding_matches (H.east k)).slot () x t

lemma south_direct : H.southPlace.f = H.span.split.left.f := by
  funext x
  rcases window_cases ((R.west H.westVertex).window false) x with h|⟨⟨y,t⟩,rfl⟩
  · exact congrArg Subtype.val (R.corePoint_inj H.Z.color
      (((R.placementSystem.embedding_matches H.south).core ⟨x, h⟩).symm.trans
        (R.corePointL H.seamSlot ⟨x, h⟩).symm))
  · exact (H.south_slot y t).trans (H.span.insert_slot false y t).symm

lemma east_core {x} (hx : x ∈ ((R.east H.eastVertex).window true).core) :
    (H.eastPlace k).f x = H.span.split.right.f x :=
  congrArg Subtype.val (R.corePoint_inj H.Z.color
    (((R.placementSystem.embedding_matches (H.east k)).core ⟨x, hx⟩).symm.trans
      (R.corePointR H.seamSlot ⟨x, hx⟩).symm))

lemma meets :
    (H.northPlace k).comp (H.eastPlace k) =
      (H.westPlace k).comp H.southPlace := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨x, t⟩
  change (H.eastPlace k).f ((H.northPlace k).f _) = H.southPlace.f ((H.westPlace k).f _)
  rw [north_slot, east_slot, west_slot, south_slot, k.seam]

def geometricSquare : GeometricSquare h where
  arms := H.A.context
  vertices := H.D.context
  slots := H.E.context
  whole := H.Z.context
  north := realizedMap _ _ (H.north k)
  west := realizedMap _ _ (H.west k)
  east := realizedMap _ _ (H.east k)
  south := realizedMap _ _ H.south
  comm := by
    apply FamilyMap.ext
    intro i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    refine ⟨(0 : Fin 1), (H.northPlace k).comp (H.eastPlace k), rfl, ?_⟩
    rw [H.meets]
    rfl

end VacuumSeam
end CollarSlots

end

end OAI.Geometry.ExoticSphere
