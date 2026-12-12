import OAI.Geometry.ExoticSphere.CollarSlots.PlacementWords
import OAI.Geometry.ExoticSphere.CollarSlots.VacuumSeam
import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare

/-!
A common cut accommodates the positive slot placements and the negative boundary placements.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open Leg SlotSquare Skein.SeamAction Skein.SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

/-- All corners of the `SlotAction` square fit respective `SplitSeam` panels after reversing. -/
structure CutPresentation (W : SlotAtlas O) (b : Bool) (S : Cutting P Q) where
  unionMap : Manifold.Collars.OrientedEmbedding (chamberSpace O (.ambient b)).neg S.whole
  arm : SlotAction.Incidence b → Manifold.Collars.OrientedEmbedding AnnularWords.models.torus.neg Y
  vertex : (i : live b) → Manifold.Collars.OrientedEmbedding (CollarSlots.vertex p i).inside.neg (P.sideChamber false).inside
  slot : Slot → Manifold.Collars.OrientedEmbedding torusCylinder.inside.neg (Q.sideChamber true).inside
  surjective : Surjective unionMap.f
  arms_bijective : Bijective (fun x : Σ _ : SlotAction.Incidence b, Angles => (arm x.1).f x.2)
  vertices_bijective : Bijective (fun x : Σ i : live b, (CollarSlots.vertex p i).inside.X => (vertex x.1).f x.2)
  slots_bijective : Bijective (fun x : Σ _ : Slot, torusCylinder.inside.X => (slot x.1).f x.2)
  left (i : live b) (x) :
    unionMap.f ((W.vertexEmb b i.val i.prop).f x) = S.split.left.f ((vertex i).f x)
  right (s x) :
    unionMap.f ((W.slotEmb b s).f x) = S.split.right.f ((slot s).f x)
  seam (a : SlotAction.Incidence b) (z) (t : Band) (ht : -(3/4) < t.val) (x) :
    unionMap.f x = S.split.tube ((arm a).f z, t) ↔
    W.pointLabel (.ambient b) x =
      .tube a.s ((Leg.flip a.i a.s).act z) (fromJoint a.i a.s t)

namespace StandardStripSquare

def west : CollarProfile :=
  ⟨.affine (2/3) (1/3)
      (by norm_num), by norm_num [Manifold.Collars.IncreasingDiffeo.affine], by norm_num [Manifold.Collars.IncreasingDiffeo.affine]⟩

def north : CollarProfile :=
  ⟨.affine (2/3) (-(1/3))
      (by norm_num), by norm_num [Manifold.Collars.IncreasingDiffeo.affine], by norm_num [Manifold.Collars.IncreasingDiffeo.affine]⟩

def inE := Manifold.Collars.IncreasingDiffeo.affine (3/8) (3/8) (by norm_num)

def outE := Manifold.Collars.IncreasingDiffeo.affine (4/3) 0 (by norm_num)

def east : CollarProfile where
  toIncreasingDiffeo := (inE.trans shiftLowerHalf).trans outE
  low := by
    change -1 ≤ (4/3)*shiftLowerHalf (inE (-1)) + 0
    rw [shiftLowerHalf_of_le _ (by norm_num [inE, Manifold.Collars.IncreasingDiffeo.affine])]
    norm_num [inE, Manifold.Collars.IncreasingDiffeo.affine]
  high := by
    change (4/3)*shiftLowerHalf (inE 1) + 0 ≤ 1
    rw [shiftLowerHalf_of_ge _ (by norm_num [inE, Manifold.Collars.IncreasingDiffeo.affine])]
    norm_num [inE, Manifold.Collars.IncreasingDiffeo.affine]

lemma east_hugs : east.FixesEnd true (1/2) := by
  have e : (7:ℝ)/9 < endpoint true := by norm_num [endpoint]
  filter_upwards [eventually_gt_nhds e] with x hx
  change (4/3)*shiftLowerHalf (3/8*x + 3/8) + 0 - 1 = 1/2*(x-1)
  rw [shiftLowerHalf_of_ge _ (by linarith)]
  ring

lemma common (t : Band) :
    east.bandMap (north.bandMap t) = (halfProfile false).bandMap (west.bandMap t) := by
  apply Subtype.ext
  change (4/3)*shiftLowerHalf (3/8*(2/3*t.val + -(1/3)) + 3/8) + 0 =
    ((2/3*t.val + 1/3) + -1)/2
  rw [shiftLowerHalf_of_le _ (by linarith [t.prop.2])]
  ring

end StandardStripSquare

def standardStripSquare : StripSquare :=
  ⟨StandardStripSquare.west, StandardStripSquare.north, StandardStripSquare.east,
      StandardStripSquare.east_hugs, StandardStripSquare.common⟩

private lemma girth_lo (u : Band) : -(3/4) < (contractProfile.bandMap u).val :=
  (abs_lt.mp (show contractProfile.bandMap u ∈ _ from contractProfile_range ▸ mem_range_self u)).1

namespace CutPresentation

variable {W : SlotAtlas O} {b : Bool} {S : Cutting P Q} (D : CutPresentation W b S)

def comparison (a : SlotAction.Incidence b) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside.neg Y.cylinder.inside where
  f := Prod.map (D.arm a).f id
  inj := (D.arm a).inj.prodMap injective_id
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation torusCylinder.inside.orientation.neg _ _
    rw [Manifold.Collars.cylinder_orientation, Manifold.Collars.cylinder_orientation,
        ←Manifold.Orientation.rightFirst_neg_left]
    exact (D.arm a).preservesOrientation.prod (Manifold.Orientation.PreservesOrientation.identity _)

lemma comparison_bijective :
    Bijective (fun x : Σ _ : SlotAction.Incidence b, torusCylinder.inside.X => (D.comparison x.1).f
        x.2) := by
  constructor
  · rintro ⟨a, z, t⟩ ⟨c, z', t'⟩ e
    cases D.arms_bijective.1 (a₁ := ⟨a, z⟩) (a₂ := ⟨c, z'⟩) (congrArg Prod.fst e)
    obtain rfl : t = t' := congrArg Prod.snd e
    rfl
  · rintro ⟨y, t⟩
    obtain ⟨⟨a, z⟩, rfl⟩ := D.arms_bijective.2 y
    exact ⟨⟨a, z, t⟩, rfl⟩

abbrev depth (u : Band) := contractProfile.bandMap ((halfProfile true).bandMap u)

lemma hits (a z u s x w) :
    (D.slot s).f (x, w) = (Q.window true).slot ((D.arm a).f z, u) ↔
      s = a.s ∧ x = (Leg.flip a.i a.s).act z ∧ w.val = fromJoint a.i a.s (depth u) := by
  rw [← S.split.right.inj.eq_iff, ← D.right]
  have e :
      S.split.right.f ((Q.window true).slot ((D.arm a).f z, u)) =
        S.split.tube ((D.arm a).f z, depth u) :=
    S.insert_slot true _ _
  rw [e, D.seam _ _ _ (girth_lo _), W.pointLabel_slot, PointLabel.tube.injEq]

lemma hits_grown (a z u s x w)
    (h : (D.slot s).f (x, w) = (Q.window true).slot ((D.arm a).f z, u)) :
    D.unionMap.f ((W.wide b s).f (x, w)) =
      S.window.slot ((D.arm a).f z, standardStripSquare.east.bandMap u) := by
  obtain ⟨rfl, rfl, e⟩ := (D.hits ..).mp h
  have hg :
      shiftLowerHalf (depth u) = (contractProfile.bandMap (standardStripSquare.east.bandMap u)).val := by
    change shiftLowerHalf (3/4*((u.val + 1)/2)) = 3/4*((4/3)*shiftLowerHalf (3/8*u.val + 3/8) + 0)
    ring_nf
  rw [S.slot, D.seam _ _ _ (girth_lo _), W.pointLabel_wide, e,
    stretch_foot a _ (depth u).prop.2.le, hg]

lemma root_lower {s x w}
    (h : (D.slot s).f (x, w) ∈ (Q.window true).core)
    (a : SlotAction.Incidence b) (ha : a.s = s) :
    3/4 ≤ toJoint a.i s w := by
  subst s
  have hl : 0 < toJoint a.i a.s w :=
    ((slot_iff a.i a.s _).mp (by rw [from_to]; exact w.prop)).1
  by_contra! hu
  let u : Band := ⟨toJoint a.i a.s w * 8/3 - 1, by constructor <;> linarith⟩
  have e : (depth u).val = toJoint a.i a.s w := by
    change 3/4*(((_ * 8/3 - 1) + 1)/2) = _
    ring
  apply h
  refine ⟨((D.arm a).f ((Leg.flip a.i a.s).act x), u),
    ((D.hits ..).mpr ⟨rfl, (flip_cancel ..).symm, ?_⟩).symm⟩
  rw [e, from_to]

lemma in_core (s x w)
    (h : (D.slot s).f (x, w) ∈ (Q.window true).core) :
    (W.wide b s).f (x, w) = (W.slotEmb b s).f (x, w) := by
  have e : stretch b s w = w := by
    rcases le_total w.val 0 with l|r
    · have hh : 3/4 ≤ toJoint (lo s) s w := D.root_lower h (Incidence.low b s) rfl
      rw [toJoint, ite_eq_left rfl] at hh
      rw [stretch_west _ _ _ l, shiftLowerHalf_of_ge _ (by linarith)]
      ring
    rw [stretch_east _ _ _ r, shiftActiveUpper]
    split
    · next hi' =>
      have hh : 3/4 ≤ toJoint (hi s) s w := D.root_lower h (Incidence.high b s hi') rfl
      rw [toJoint, ite_eq_right (lo_lt s).ne] at hh
      rw [shiftLowerHalf_of_ge _ (by linarith)]
      ring
    · exact sub_sub_cancel ..
  apply W.pointLabel_inj (.ambient b)
  rw [W.pointLabel_wide, W.pointLabel_slot, e]

end CutPresentation

namespace CutPresentation
open OAI.CategoryTheory.DG _root_.CategoryTheory Skein.EnhancedSewing SlotAction.GluingSquare

variable {d : SplitSeam.{0}} {h : PhaseMode} {R : IncidenceData h Y d}
  {H : VacuumSeam R} {W : SlotAtlas O} {b : Bool} (D : CutPresentation W b H.span)

lemma squareL (i : SlotAction.live b) :
    (W.vertexEmb b i i.prop).neg.comp D.unionMap =
      (D.vertex i).comp H.southPlace := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext x
  change _ = H.southPlace.f _
  rw [H.south_direct]
  exact D.left i x

lemma squareT (s : Slot) :
    (W.wide b s).neg.comp D.unionMap =
      (D.slot s).comp (H.eastPlace standardStripSquare) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨x, w⟩
  change D.unionMap.f ((W.wide b s).f (x, w)) =
    (H.eastPlace standardStripSquare).f ((D.slot s).f (x, w))
  rcases window_cases ((R.east H.eastVertex).window true) ((D.slot s).f (x, w))
    with hx | ⟨⟨y,u⟩,hx⟩
  · rw [D.in_core _ _ _ hx, D.right, H.east_core standardStripSquare hx]
  · obtain ⟨⟨a, z⟩, rfl⟩ := D.arms_bijective.2 y
    rw [← hx, H.east_slot]
    exact D.hits_grown a z u _ _ _ hx.symm

lemma squareA (a : SlotAction.Incidence b) :
    (W.upper a).neg.comp (D.slot a.s) =
      (D.comparison a).comp (H.northPlace standardStripSquare) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨x, w⟩
  change (D.slot a.s).f ((W.upper a).f (x, w)) =
    (H.northPlace standardStripSquare).f ((D.arm a).f x, w)
  rw [H.north_slot, W.upper_f]
  refine (D.hits ..).mpr ⟨rfl, rfl, ?_⟩
  change SlotSquare.head a w = _
  have : (depth (standardStripSquare.north.bandMap w)).val = front w := by
    change 3/4*((2/3*w.val + -(1/3) + 1)/2) = 1/4*w.val + 1/4
    ring
  rw [this]
  rfl

lemma squareWest (a : SlotAction.Incidence b) :
    (W.halfCollarEmbedding (i := a.i) ⟨a.s, a.touch⟩).neg.comp (D.vertex a.i) =
      (D.comparison a).comp (H.westPlace standardStripSquare) := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext ⟨x, w⟩
  change (D.vertex a.i).f ((W.halfCollarEmbedding (i := a.i) ⟨a.s, a.touch⟩).f (x, w)) =
    (H.westPlace standardStripSquare).f ((D.arm a).f x, w)
  rw [H.west_slot]
  apply H.southPlace.inj
  rw [H.south_slot, H.south_direct, ←D.left, H.span.slot]
  rw [D.seam _ _ _ (girth_lo _), W.pointLabel_vertex, W.halfCollarEmbedding_pointLabel]
  have e :
      (contractProfile.bandMap ((halfProfile false).bandMap
            (standardStripSquare.west.bandMap w))).val = (w.val-1)/4 := by
    change 3/4*((2/3*w.val + 1/3 + -1)/2) = _
    ring
  rw [e]
  rfl

private lemma one {X Y : ManifoldFamily} (j : Y.ι) (u : ∀ j', j = j')
    (f : ∀ i, Manifold.Collars.OrientedEmbedding (X.chamberSpace i) (Y.chamberSpace j))
    (hf : Bijective (fun x : Σ i, (X.chamberSpace i).X => (f x.1).f x.2)) :
    FamilyMap.Bijective (⟨fun _ => j, f⟩ : X ⟶ Y) := by
  constructor
  · exact (sigma_mk_injective.comp hf.1)
  rintro ⟨j', y⟩
  obtain rfl := u j'
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨x, rfl⟩

private lemma corner {X Y X' Y' U V : ManifoldFamily}
    (c : X ≅ X') (d : Y ≅ Y') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {u : X.minus ⟶ U} {v : Y.minus ⟶ V} {g : U ⟶ V}
    (e : c.hom ≫ f' = f ≫ d.hom) (h : f.minus ≫ v = u ≫ g) :
    f'.minus ≫ d.inv.minus ≫ v = (c.inv.minus ≫ u) ≫ g := by
  have s : f' ≫ d.inv = c.inv ≫ f := by
    apply (cancel_epi c.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change ((f' ≫ d.inv).minus) ≫ v = c.inv.minus ≫ u ≫ g
  rw [s, ← h]
  rfl

open SlotAtlas

def armMap :
    (manifoldFamily O (Incidences' b).toInputs).minus ⟶
      (H.geometricSquare standardStripSquare).arms.space :=
  ⟨fun _ => (0 : Fin 1), fun i => D.comparison i⟩

def vertexMap :
    (manifoldFamily O (Vertices' b).toInputs).minus ⟶
      (H.geometricSquare standardStripSquare).vertices.space :=
  ⟨fun _ => (0 : Fin 1), fun i => D.vertex i⟩

def slotMap :
    (manifoldFamily O Bands'.toInputs).minus ⟶
      (H.geometricSquare standardStripSquare).slots.space :=
  ⟨fun _ => (0 : Fin 1), fun i => D.slot i⟩

def wholeMap :
    (manifoldFamily O (Ambient b).toInputs).minus ⟶
      (H.geometricSquare standardStripSquare).whole.space :=
  ⟨fun _ => (0 : Fin 1), fun _ => D.unionMap⟩

private lemma viaLift {X Y : ManifoldFamily} (f : X ⟶ Y) (i : X.ι) (e)
    (he : e = f.leg i) : f.Component i (f.next i) e := by rw [he]; rfl

def reversedComparison :
    ReversedComparison (W.geometricSquare h b) (H.geometricSquare standardStripSquare) where
  armMap := (inputIso (Incidences' b) W h).inv.minus ≫ D.armMap
  vertexMap := (inputIso (Vertices' b) W h).inv.minus ≫ D.vertexMap
  slotMap := (inputIso Bands' W h).inv.minus ≫ D.slotMap
  unionMap := (inputIso (Ambient b) W h).inv.minus ≫ D.wholeMap
  arm_bijective := (FamilyMap.bijective_iso (inputIso (Incidences' b) W h).symm).minus.comp
    (one (X := (manifoldFamily O (Incidences' b).toInputs).minus) (Y := (H.geometricSquare standardStripSquare).arms.space)
      (0 : Fin 1) (fun _ => Subsingleton.elim (α := Fin 1) ..)
      D.armMap.leg D.comparison_bijective)
  vertex_bijective := (FamilyMap.bijective_iso (inputIso (Vertices' b) W h).symm).minus.comp
    (one (X := (manifoldFamily O (Vertices' b).toInputs).minus) (Y := (H.geometricSquare standardStripSquare).vertices.space)
      (0 : Fin 1) (fun _ => Subsingleton.elim (α := Fin 1) ..)
      D.vertexMap.leg D.vertices_bijective)
  slot_bijective := (FamilyMap.bijective_iso (inputIso Bands' W h).symm).minus.comp
    (one (X := (manifoldFamily O Bands'.toInputs).minus) (Y := (H.geometricSquare standardStripSquare).slots.space)
      (0 : Fin 1) (fun _ => Subsingleton.elim (α := Fin 1) ..)
      D.slotMap.leg D.slots_bijective)
  union_bijective := (FamilyMap.bijective_iso (inputIso (Ambient b) W h).symm).minus.comp
    (one (X := (manifoldFamily O (Ambient b).toInputs).minus) (Y := (H.geometricSquare standardStripSquare).whole.space)
      (0 : Fin 1) (fun _ => Subsingleton.elim (α := Fin 1) ..)
      D.wholeMap.leg (by
        constructor
        · rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩ e
          cases D.unionMap.inj e
          rfl
        intro x; obtain ⟨y, rfl⟩ := D.surjective x; exact ⟨⟨(), y⟩, rfl⟩))
  north := by
    refine corner _ _ (W.reindex_north h b) ?_
    apply FamilyMap.ext_left
    intro i
    exact viaLift _ i _ (D.squareA i)
  west := by
    refine corner _ _ (W.reindex_west h b) ?_
    apply FamilyMap.ext_left
    intro i
    exact viaLift _ i _ (D.squareWest i)
  east := by
    refine corner _ _ (W.reindex_east h b) ?_
    apply FamilyMap.ext_left
    intro i
    exact viaLift _ i _ (D.squareT i)
  south := by
    refine corner _ _ (W.reindex_south h b) ?_
    apply FamilyMap.ext_left
    intro i
    exact viaLift _ i _ (D.squareL i)

lemma viaZ (i) :
    D.reversedComparison.unionMap.Component ((Ambient b).key i) (0 : Fin 1)
      ((same (indexMap (Ambient b) W h i)).neg.comp D.unionMap) :=
  (inputIso_backward (Ambient b) W h i).minus.comp (FamilyMap.component D.wholeMap _)

end CutPresentation
end CollarSlots

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots
open _root_.CategoryTheory Skein.EnhancedSewing Decomposition OAI.CategoryTheory.DG
open Incidence
open SlotAction SlotAction.GluingSquare

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p} (W : SlotAtlas O)
  (h : PhaseMode)

namespace SlotAtlas

def fill (O : WestComplement p) (X : Inputs Color) (i : X.ι) :
    manifoldFamily O (ContextPresentation.atom (X.color i)).toInputs ⟶ manifoldFamily O X :=
  ⟨fun _ => i, fun _ => .refl _⟩

lemma Represents.single (X : Inputs Color) (i : X.ι)
    (f : (ContextPresentation.atom (X.color i)).toInputs ⟶ X)
    (ef : f.term i = LinearGrammar.var (ContextPresentation.atom (X.color i)).toInputs ()) :
    W.Represents f (fill O X i) := by
  refine Represents.of W _ _ ?_ ?_
  · intro b
    change b ∈ LinearGrammar.used (f.term i)
    rw [ef, LinearGrammar.used_var]
    rfl
  intro j
  by_cases e : j = i
  · subst j
    rw [ef]
    intro d k
    exact W.orderedPlacements_var _ _ (fun t => (k _ t).uniq (FamilyMap.component _ _))
  intro d k
  obtain ⟨d', hd'⟩ := W.exists_orderedPlacements (f.term j)
  rw [show d = d' from funext fun x => funext fun u => (e (k x u).dest).elim]
  exact hd'

lemma Represents.recast_inlet {C : Type} [LinearGrammar C] {k : C → Color} (g : ChangeOfColors k)
    (X : ContextPresentation C) (i : X.ι) :
    W.Represents (g.arrow (X.inlet i)) (fill O (X.post k).toInputs i) := by
  apply Represents.single
  change g.op ((X.inlet i).term i) = _
  rw [X.term_inlet, g.variable_eq]

abbrev entry (s : Slot) :
    (GluingSquare.atom .band).toInputs ⟶ Bands'.toInputs :=
  GluingSquare.changeOfColors.arrow (Bands.inlet s)

lemma represents_entry (s : Slot) :
    W.Represents (entry s) (fill O Bands'.toInputs s) :=
  Represents.recast_inlet W GluingSquare.changeOfColors Bands s

def slotInclusion (s : Slot) :
    RealizedMap (W.vacuumContext h (GluingSquare.atom .band)) (W.vacuumContext h Bands') :=
  (W.represents_entry s).realizedMap (GluingSquare.atom .band) Bands' h

lemma reindex_inlet (s : Slot) :
    (W.inputIso (GluingSquare.atom .band) h).hom ≫ (W.slotInclusion h s).familyMap =
      fill O Bands'.toInputs s ≫ (W.inputIso Bands' h).hom :=
  (W.represents_entry s).reindex (GluingSquare.atom .band) Bands' h

lemma inducedMap_inlet (s : Slot) :
    (W.slotInclusion h s).inducedMap = (W.rename h).functor.map (ContextPresentation.contextMap
        (GluingSquare.atom .band) Bands' (entry s)) :=
  (W.represents_entry s).inducedMap (GluingSquare.atom .band) Bands' h

end SlotAtlas

open Skein.SeamAction Skein.SeamGrammar SlotAtlas

variable {W h}
variable {Y : Manifold.Collars.OrientedManifold 2} {d : SplitSeam.{0}} {R : IncidenceData h Y d}
  {H : VacuumSeam R}
variable {b : Bool} (D : CutPresentation W b H.span)

lemma CutPresentation.via_inlet (s : Slot) :
    ((W.slotInclusion h s).familyMap.minus ≫ D.reversedComparison.slotMap).Component (0 : Fin 1)
      (0 : Fin 1) (D.slot s) := by
  have e : (W.slotInclusion h s).familyMap ≫ (W.inputIso Bands' h).inv =
      (W.inputIso (GluingSquare.atom .band) h).inv ≫ fill O Bands'.toInputs s := by
    apply (cancel_epi (W.inputIso (GluingSquare.atom .band) h).hom).mp
    rw [←Category.assoc, W.reindex_inlet, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc]
  change FamilyMap.Component (((W.slotInclusion h s).familyMap ≫ (W.inputIso Bands' h).inv).minus ≫
      D.slotMap) _ _ _
  rw [e]
  exact (((inputIso_backward (GluingSquare.atom .band) W h ()).comp
    (FamilyMap.component (fill O Bands'.toInputs s) ())).minus.comp (FamilyMap.component D.slotMap s))

lemma CutPresentation.reversedComparison_unionMap_component :
    D.reversedComparison.unionMap.Component (0 : Fin 1) (0 : Fin 1) D.unionMap :=
  D.viaZ ()

end CollarSlots

end

end OAI.Geometry.ExoticSphere
