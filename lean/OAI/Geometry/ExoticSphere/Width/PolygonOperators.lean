import OAI.Geometry.ExoticSphere.MatchedSweeps
import OAI.Geometry.ExoticSphere.TorusCollar.Cutting
import OAI.Geometry.ExoticSphere.TorusCollar.Intertwining
import OAI.Geometry.ExoticSphere.TorusCollar.Vacuum

/-!
The two actions associated to adjacent sides of a polygon agree. Propagate this equality around the
polygon and transfer local nilpotence to the cap.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

/-! `MatchingOperators` for any bars. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Width.PolygonOperators
open Manifold.Gluing Manifold.Cutting Set Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence Decomposition
  Skein.EnhancedSewing AnnularWords Sweep Skein.CylinderMovie TorusCollar TorusCollar.Pipes

abbrev neighbor (i : Match) (z : Slot) :=
  (matchPath i).start.2.val = z ∨ (matchPath i).stop.2.val = z

lemma self : ∀ i, neighbor i i := by decide

def prev (z : Slot) : Match := z - 1

lemma earlier : ∀ z, z = firstSlot (slotCap z) ∨
    (neighbor (prev z) z ∧ slotCap (prev z) = slotCap z ∧ prev z < z) := by decide

lemma polygon {Y : Type} (u : Match → Y) (v : Slot → Y)
    (k : ∀ i z, neighbor i z → u i = v z) (i z)
    (p : matchCap i = slotCap z) : u i = v z := by
  have d (w) : v w = v (firstSlot (slotCap w)) := by
    induction w using WellFoundedLT.induction with
    | ind w ih =>
      rcases earlier w with h|⟨h,e,l⟩
      · exact congrArg v h
      rw [← k _ _ h, k _ _ (self _), ih _ l, e]
  rw [k _ _ (self i), d i, d z]
  exact congrArg (fun t => v (firstSlot t)) p

variable {K : Skein.BallOperations} {R : PhasedCategories} {Q : FilmEvaluation K R}
variable {r : HeightSplitting} {M : Models} {rail : CylinderOps} {T : SweepSystem R rail M}
variable {P : SeamDecomposition r} (b : BarDecomposition P) (s : Detection.SewnEvaluation Q)

variable {A : CylinderAlgebra .lifted} {H : PhasedComparison R A} {G : Reflection A}
variable (re : H.Reflects G) (sound : IndependentOfSlice T) (sy : ReflectionInvariant T)
  (rig : s.sewing.gluing.PreservesSeam)

section
variable (M)
variable (p : BoundaryMarkings r)

abbrev matchTube (i : Match) := closedCollar M b.pipes i p

abbrev slotTube (P : SeamDecomposition r) (z : Slot) := closedCollar M P.slot z p

lemma start (i : Match) :
    (matchTube M b p i).Restriction (P.commonBoundary.chart (matchPath i).start) := by
  rw [← show toLo b.pipes i = _ from funext (b.foot i)]
  exact lo_restriction ..

lemma stop (i : Match) :
    (matchTube M b p i).Restriction (P.commonBoundary.chart (matchPath i).stop) := by
  have e :
      toHi b.pipes i ∘ ((matchPath i).turn⁻¹).act = P.commonBoundary.chart (matchPath i).stop := by
    funext z; exact (b.head i _).trans (congrArg _ ((matchPath i).turn.act_inv z))
  rw [← e]
  exact (hi_restriction ..).pre _

lemma samePolygon (P : SeamDecomposition r) (d : Port) :
    (slotTube M p P d.2.val).Restriction (P.commonBoundary.chart d) := by
  rcases d with ⟨_,z,h|h⟩
  · cases h
    rw [← show toLo P.slot z = _ from funext (P.lower_eq z)]
    exact lo_restriction ..
  · cases h
    have e : toHi P.slot z ∘ ((flipSlot z)⁻¹).act = P.commonBoundary.chart (high z) := by
      funext y; exact (P.upper_eq z _).trans (congrArg _ ((flipSlot z).act_inv y))
    change (slotTube M p P z).Restriction (P.commonBoundary.chart (high z))
    rw [← e]
    exact (hi_restriction ..).pre _

lemma incident (i z) (k : neighbor i z) :
    ∃ d, (matchTube M b p i).minus.Restriction (P.commonBoundary.chart d) ∧
      (slotTube M p P z).Restriction (P.commonBoundary.chart d) := by
  rcases k with rfl|rfl
  · exact ⟨_, start M b p i, samePolygon ..⟩
  · exact ⟨_, stop M b p i, samePolygon ..⟩

end

abbrev matchCoeff (p : BoundaryMarkings r) (i : Match) (T : SweepSystem R rail M) (n : ℤ) (x) :
    (band R p).cohomHom x x :=
  (matchTube M b p i).mode T n x

abbrev slotCoeff (P : SeamDecomposition r) (p : BoundaryMarkings r) (z : Slot)
    (T : SweepSystem R rail M) (n : ℤ) (y) :
    (port R p).cohomHom y y :=
  (slotTube M p P z).mode T n y

include re sound sy rig in
lemma actions_eq_of_adjacent (p : BoundaryMarkings r)
    (h : Morita.LeftModule (R.C (boundarySite .lifted r.capPiece)))
    (i z) (k : neighbor i z)
    (n : ℤ) (x y) (w : (eastBimodule s p h).cohomology x y) :
    matchCoeff b p i T n x ▷ w = w ◁ slotCoeff P p z T n y := by
  let u := matchTube M b p i
  let v := slotTube M p P z
  let U := endAt r.matchPiece.toCollaredPiece.cell p
  have e : (R.unrev U).mapCohomology (u.minus.mode T n x.minus) = matchCoeff b p i T n x :=
    u.reflect_back re sy sound _ (.refl _) n x.minus
  rw [← e]
  refine intertwines_tensorRightAdjoint (s.sewing.rightAdjoint U)
    (R.reorientToOpposite_ff (s := U.minus) U.piece.cell.orientation.neg_neg)
    (s.sewing.gluing.restrictModule (s.polygonGluing r).right p h)
    (u.minus.mode T n x.minus) (slotCoeff P p z T n y) ?_ w
  obtain ⟨d, l, r'⟩ := incident M b p i z k
  exact parse_intertwines _ _ H _ (d := v.mode T n y) (UnitSlice.gr ..) (even n)
    (intertwines _ H sound rig u.minus v (P.commonBoundary.chart_local d) (P.commonBoundary.chart_openEmbedding d).injective l r' x.minus y n)

include re sound sy rig in
lemma actions_eq_of_same_polygon (p : BoundaryMarkings r)
    (h : Morita.LeftModule (R.C (boundarySite .lifted r.capPiece)))
    (t : BoundaryLoop) (z) (k : capIndex t = slotCap z)
    (n : ℤ) (x y) (w : (eastBimodule s p h).cohomology x y) :
    matchCoeff b p (matchingIndex t) T n x ▷ w = w ◁ slotCoeff P p z T n y :=
  polygon (fun i => matchCoeff b p i T n x ▷ w)
    (fun j => w ◁ slotCoeff P p j T n y)
    (fun i j k => actions_eq_of_adjacent b s re sound sy rig p h i j k n x y w) _ _ k

include H sound rig in
lemma locallyNilpotent_on_tube (h : Morita.LeftModule (R.C r.negativeBoundary))
    (P : SeamDecomposition r) (z : Slot) (n : ℤ)
    (test : ∀ p x y, Morita.LocallyNilpotent ((polygonBimodule s p h).rightEndAction x
          (slotCoeff P p z T n y)))
    (x : PhasedTangle r.negativeBoundary) (k : UnitSlice M rail x)
    (sub : FactorsThroughProduct k.f ((s.polygonGluing r).outside.right.f ∘ inside P.slot z)) :
    Morita.LocallyNilpotent (fun w : h.cohomology x () => k.mode T n ▷ w) := by
  let g := (s.polygonGluing r).outside
  have safe : AvoidsCore g k := by
    apply avoidsCore_r
    obtain ⟨a, f, e⟩ := sub
    rw [e]; rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have : CompactSpace r.polygon.leftExteriorPiece.toCollaredPiece.bd.X := r.matchPiece.compact_edge
  obtain ⟨p, l, y, u, hear⟩ :=
    exists_cut_preserving_modes g rig H sound x (fun _ : Unit => k) (fun _ => safe)
  obtain ⟨d, dw, e⟩ := hear ()
  refine (nil_left_iso h u (e n)).mpr ?_
  let v := slotTube M p P z
  have dw' := dw.trans sub
  rw [← (s.sewing.gluing.embeddings_eq g p).2] at dw'
  have dz := v.placed H sound ((s.sewing.gluing.pair g p).slotR l) d dw' n
  rw [← dz]
  exact (parse_nil g s.sewing.gluing H h (i := l) (d := v.mode T n y) (UnitSlice.gr ..)
    (even n)).mpr (test p l y)

variable {l : Detection.TraceMovies K (s := r.positiveBoundary) emptyTangle}
variable (w : Detection.SlotWindows M P l)

lemma slot_embedding_eq (z : Slot) :
    (w.site z).f = (s.polygonGluing r).outside.right.f ∘ inside P.slot z := by
  rw [(s.polygonGluing r).outside.viaRight, (s.polygonGluing r).read_out.2]
  funext ⟨a, h⟩
  exact (w.placement_eq z a h).trans
    (congrArg _ ((P.slot.component z).bodyMap.formula (a, h)).symm)

abbrev oppositeBoundary (r : HeightSplitting) :
    OppositeOrientation r.positiveBoundary r.east.outward :=
  r.opposite.symm

include re sound sy rig in
lemma locallyNilpotent_on_cap (h : Morita.LeftModule (R.C r.negativeBoundary)) (z : Slot) (n : ℤ)
    (test : ∀ p x y, Morita.LocallyNilpotent ((polygonBimodule s p h).rightEndAction x
          (slotCoeff P p z T n y)))
    (x : PhasedTangle r.positiveBoundary) (sock : Slice rail (w.window z) x) :
    Morita.LocallyNilpotent (((s.reverseBoundary r).pullRight h).rightEndAction ()
        (sock.operator T n)) := by
  let k := UnitSlice.ofSlice sock
  let d := k.reflect (oppositeBoundary r)
  have dw : FactorsThroughProduct d.f ((s.polygonGluing r).outside.right.f ∘ inside P.slot z) := by
    rw [← slot_embedding_eq s w]
    exact ⟨_, _, (k.reflect_f (oppositeBoundary r)).trans (congrArg (· ∘ reflectCollar M)
          (UnitSlice.ofSlice_f sock))⟩
  have e : (s.reverseBoundary r).functor = R.reorientToOpposite (oppositeBoundary r) :=
    view_reflect ..
  rw [← UnitSlice.ofSlice_operator]
  exact (place_nil (s.reverseBoundary r) h (a := k.mode T n) (d := d.mode T n)
    (by rw [e]; exact (k.reflect_operator re sy (oppositeBoundary r) n).symm)
    (d.gr ..) (even n)).mp
    (locallyNilpotent_on_tube s (H := H) sound rig h P z n test _ d dw)

def operators : MatchingOperators s T w.window where
  matchingModes p i := oppositeAction ((matchTube M b p (matchingIndex i.1)).centralMode H sound i.2)
  slotMode p z n := oppositeAction ((slotTube M p P z).centralMode H sound n)
  matching p h y i j e n x a :=
    (actions_eq_of_same_polygon b s re sound sy rig p h i (matchingIndex i) rfl n x y a).trans
      (actions_eq_of_same_polygon b s re sound sy rig p h j (matchingIndex i) e.symm n x y a).symm
  slot p h z n t x y k a := actions_eq_of_same_polygon b s re sound sy rig p h t z k n x y a
  reflect h test a z n k :=
    locallyNilpotent_on_cap s re sound sy rig w h z n
      (fun p x y => test p z n k x y) a.x (a.slice z)

end Width.PolygonOperators

end

end OAI.Geometry.ExoticSphere
