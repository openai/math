import OAI.CategoryTheory.BigradedDG.AdjointKernels
import OAI.Geometry.ExoticSphere.Charge.Sewing
import OAI.Geometry.ExoticSphere.Western.PageAction
import OAI.Geometry.ExoticSphere.Western.SlotInsertion
import OAI.Geometry.Skein.HullInclusion

/-!
Short collar insertions change the phase and reduce the support of the western test module to the
specified sectors.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.SlotInsertion
open Set Function Filter _root_.Topology OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc
  Decomposition
open Manifold.Gluing Manifold.Cutting Manifold.TangentOrientation Manifold.TorusGluing
open Incidence Decomposition.Western Decomposition.Seams PageCharts
open scoped VertexCharge.CohomologyCharts
open Skein.CylinderReparam Sweep Skein.EnhancedSewing AnnularWords

variable {M : Models} {R : PhasedCategories}

abbrev negativeSite (c) := markedSite (filledPage c).toCollaredPiece.neg

abbrev SlotPlacements (M : Models) :=
  Slot → TorusCollar M (markedSite westComplement.interior.withoutBoundary)

def AlignedSlots (w : SlotPlacements M) :=
  ∀ (s : Slot) z (b : Band),
    westComplement.inclusion.f ((w s).f (z, b)) = slotInSeparator s z (ClosedBand.into b)

abbrev radialPlacement (M : Models) (g : Skein.CylinderReparam.Interval) :=
  (Skein.Cylinder.Rect.mk (.refl M.torus) g).placement

structure PhaseMoves {c : Bool} (q : EndPredicate R (negativeSite c)) (w : SlotPlacements M) :
    Prop where
  of_zero_shift (x y) : VertexCharge.PhaseShift x y 0 → ShiftStep q x y
  of_slot_shift (u : UnaryOp (markedSite M.torus.cylinder) (negativeSite c)) (s : Slot) (g : Skein.CylinderReparam.Interval)
    (he : (pageInComplement c).f ∘ u.embedding.f = (w s).f ∘ (radialPlacement M g).f)
    (n : ℤ) (hn : n = 1 ∨ n = -1) :
    ShiftStep q (u.obj emptyTangle) (u.obj (twistedVacuum M n))

variable {c : Bool}

def attainableShifts (q : EndPredicate R (negativeSite c)) :
    AddSubmonoid (OAI.Topology.HermitianLine.Hc (PageInterior c) 1) where
  carrier := { z | ∀ x, ∃ y, Relation.ReflTransGen (ShiftStep q) x y ∧ VertexCharge.PhaseShift x y z }
  zero_mem' := fun x => ⟨x, .refl, .refl x⟩
  add_mem' := by
    intro a b h k x
    obtain ⟨y, p, h⟩ := h x
    obtain ⟨z, q, k⟩ := k y
    exact ⟨_, p.trans q, h.trans k⟩

structure CollarCompatibility {c : Bool} (i : Incidence.Seam)
    (e : Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.inside
      (filledPage c).toCollaredPiece.inside)
    (j : IncidentSlots i) : Prop where
  placement_eq (x) : westComplement.inclusion.f ((pageInComplement c).f (e.f x)) =
    ungappedVertex i ((vertex i).body.inner.f x)
  collar_eq (z : Angles) (t : OpenUnit) :
    ∃ y, e.f ((vertex i).body.innerCollar ((boundaryCharts i).chart j z, t)) = (filledPage c).body.innerCollar (y, t)

private def collarDepth (d : OpenUnit) (w : Band) : OpenUnit :=
  ⟨d.val * (1-w.val) / 16, by
    constructor
    · have : 0 < 1-w.val := sub_pos.mpr w.prop.2
      exact div_pos (mul_pos d.prop.1 this) (by norm_num)
    · nlinarith [d.prop.1, d.prop.2, w.prop.1]⟩

private lemma collarDepth_sm (d : OpenUnit) (w : Band) : collarDepth d w < d := by
  change d.val * (1-w.val) / 16 < d.val
  nlinarith [d.prop.1, w.prop.1]

private lemma collarDepth_ct (d) : Continuous (collarDepth d) := by unfold collarDepth; fun_prop

private lemma collarDepth_anti (d) : StrictAnti (collarDepth d) := by
  intro v w h
  change d.val * (1-w.val) / 16 < d.val * (1-v.val) / 16
  gcongr
  · exact d.prop.1

private def leftHalfInterval (d : OpenUnit) : Skein.CylinderReparam.Interval :=
  ⟨⟨-d.val/2, d.val/2, by linarith [d.prop.1]⟩, by
    change ‖-d.val/2‖ + d.val/2 ≤ 1
    rw [Real.norm_eq_abs, abs_of_neg (by linarith [d.prop.1])]
    linarith [d.prop.2]⟩

private def rightHalfInterval (d : OpenUnit) : Skein.CylinderReparam.Interval :=
  ⟨⟨d.val/2, d.val/2, by linarith [d.prop.1]⟩, by
    change ‖d.val/2‖ + d.val/2 ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [d.prop.1])]
    linarith [d.prop.2]⟩

private def radialReparam (j : TorusMatrix) : VertexCharge.TorusBand → VertexCharge.TorusBand :=
  Prod.map j.act (VertexCharge.normalMap j)

private lemma collarDepth_eq (i : Incidence.Seam) (j : IncidentSlots i) (d : OpenUnit) :
    ∃ (t : TorusMatrix) (s : Slot) (g : Skein.CylinderReparam.Interval), ∀ (z : Angles) (v : Band),
      ungappedVertex i ((vertex i).body.inner.f (VertexCharge.SeamModel.leg decomposition j
            (collarDepth d) (radialReparam t (z, v)))) =
      slotInSeparator s z (ClosedBand.into (g.bandMap v)) := by
  suffices ∃ (t : TorusMatrix) (s : Slot) (g : Skein.CylinderReparam.Interval), ∀ (z : Angles) (v : Band),
      ungappedVertex i ((vertex i).body.collar.map
        ((boundaryCharts i).chart j (t.act z), toHalf (collarDepth d (VertexCharge.normalMap t v)))) =
      slotInSeparator s z (ClosedBand.into (g.bandMap v)) by
    obtain ⟨t, s, g, h⟩ := this
    exact ⟨t, s, g, fun z v => (congrArg _ ((vertex i).body.map_innerCollar _)).trans (h z v)⟩
  rcases j with ⟨s,rfl|rfl⟩
  · refine ⟨1, s, leftHalfInterval d, fun z v => ?_⟩
    rw [TorusMatrix.one_act]
    apply ungappedVertex_lo
    change -d.val / 2 + d.val / 2 * v.val =
      -8 * (d.val * (1 - (↑(1 : ℤ) * v.val)) / 16)
    rw [Int.cast_one]
    ring
  · refine ⟨flipSlot s, s, rightHalfInterval d, fun z v => ?_⟩
    apply ungappedVertex_hi
    change d.val / 2 + d.val / 2 * v.val =
      8 * (d.val * (1 - (↑(flipSlot s).det * v.val)) / 16)
    have hh : ∀ i, (flipSlot i).det = -1 := by decide
    rw [hh, Int.cast_neg, Int.cast_one]
    ring

variable {q : EndPredicate R (negativeSite c)} {w : SlotPlacements M}

private lemma PhaseMoves.generator_shift (h : PhaseMoves q w)
    (x : PhasedTangle (negativeSite c))
    {f : VertexCharge.TorusBand → PageInterior c} (hf : IsOpenEmbedding f)
    (s : Slot) (g : Skein.CylinderReparam.Interval)
    (through : (pageInComplement c).f ∘ f = (w s).f ∘ (radialPlacement M g).f)
    (vac : ∀ z, (Skein.PhasedTangle.decoratedTangle x).field (f z) = 0)
    (n : ℤ) (hn : n = 1 ∨ n = -1) :
    ∃ y, ShiftStep q x y ∧ VertexCharge.PhaseShift x y
      (OAI.Topology.HermitianLine.Hc.push hf 1 (VertexCharge.torusBandPhaseClass.symm n)) := by
  let e : TorusCollar M (negativeSite c) := ⟨f,
    (reflectPlacement (M := (filledPage c).toCollaredPiece) (N := westComplement.interior.withoutBoundary) (pageInComplement c)).preservesOrientation.of_comp_left (pageInComplement c).inj
      (through.symm ▸ ((radialPlacement M g).preservesOrientation.comp (w s).preservesOrientation)),
    hf.injective⟩
  have blank :
      Skein.TangleCategory.pullFrame _ e.f x.tangle.w = (emptyTangle (h := .lifted)
          (M := M.torus.cylinder)).tangle.w := by
    funext z
    rw [Skein.TangleCategory.pullFrame, show x.tangle.w (e.f z) =
        0 from congrArg Skein.PhasedTangle.Fiber.frame (vac z)]
    rfl
  let u := Skein.PhasedTangle.fromOne (s := markedSite M.torus.cylinder) e emptyTangle x blank
    (funext fun z => congrArg Skein.PhasedTangle.Fiber.phase (vac z))
  have trip := h.of_slot_shift u.val s g through n hn
  have shift :
      VertexCharge.PhaseShift (u.val.obj emptyTangle) (u.val.obj (twistedVacuum M n))
        (OAI.Topology.HermitianLine.Hc.push hf 1 (VertexCharge.torusBandPhaseClass.symm n)) :=
    (VertexCharge.vacuum_phaseShift M n).unary u.val
  rw [u.property] at shift trip
  exact ⟨_, trip, shift⟩

lemma PhaseMoves.cuff_shift (h : PhaseMoves q w) (a : AlignedSlots w)
    {i : Incidence.Seam} (T : VertexCharge.SeamModel decomposition i)
    {e : Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.inside
        (filledPage c).toCollaredPiece.inside}
    {j} (gr : CollarCompatibility i e j)
    (n : ℤ) (hn : n = 1 ∨ n = -1) :
    OAI.Topology.HermitianLine.Hc.push e.embedding 1 (n • T.peripheralPhase (T.freeBoundaries j).val) ∈ attainableShifts q := by
  intro x
  obtain ⟨d, hd⟩ := (Skein.PhasedTangle.nearBoundary_tends _).eventually
    ((Skein.PhasedTangle.decoratedTangle x).agree (Skein.PhasedTangle.decoratedTangle emptyTangle))
  obtain ⟨t, s, g, hg⟩ := collarDepth_eq i j d
  have op := T.leg_open j (collarDepth_ct d) (collarDepth_anti d)
  have pp : IsOpenEmbedding (radialReparam t) :=
    (VertexCharge.turn_open t).prodMap (VertexCharge.normalMap_orientedBandEmbedding t).emb
  let f := e.f ∘ VertexCharge.SeamModel.leg decomposition j (collarDepth d) ∘ radialReparam t
  have hf : IsOpenEmbedding f := e.embedding.comp (op.comp pp)
  have through : (pageInComplement c).f ∘ f = (w s).f ∘ (radialPlacement M g).f := by
    funext ⟨z, v⟩
    exact westComplement.inclusion.inj (((gr.placement_eq _).trans (hg z v)).trans (a s z _).symm)
  have vac z : (Skein.PhasedTangle.decoratedTangle x).field (f z) = 0 := by
    obtain ⟨y, eq⟩ := gr.collar_eq (radialReparam t z).1 (collarDepth d (radialReparam t z).2)
    change f z = _ at eq
    rw [eq]
    exact hd _ (collarDepth_sm d _)
  have sign : t.det * n = 1 ∨ t.det * n = -1 := by
    rcases VertexCharge.det_cases t with e|e <;> rcases hn with rfl|rfl <;> rw [e] <;> decide
  obtain ⟨y, tr, sh⟩ := h.generator_shift x hf s g through vac _ sign
  refine ⟨_, .single tr, ?_⟩
  have fee :
      VertexCharge.torusBandPhaseClass (OAI.Topology.HermitianLine.Hc.push pp 1 (VertexCharge.torusBandPhaseClass.symm
            (t.det * n))) = n := by
    refine (VertexCharge.torusBandPhaseClass_turn t (VertexCharge.normalMap_orientedBandEmbedding t)
        _).trans ?_
    rw [VertexCharge.torusBandPhaseClass.apply_symm_apply, ← mul_assoc, show t.det * t.det =
        1 from t.det_sq, one_mul]
  have eq : OAI.Topology.HermitianLine.Hc.push hf 1 (VertexCharge.torusBandPhaseClass.symm (t.det*n)) =
      OAI.Topology.HermitianLine.Hc.push e.embedding 1 (n • T.peripheralPhase (T.freeBoundaries j).val) := by
    refine (push_comp (op.comp pp) e.embedding _).trans (congrArg _ ?_)
    rw [push_comp pp op, T.leg_phaseClass j (collarDepth_ct d) (collarDepth_anti d), fee]
  exact eq ▸ sh

lemma PhaseMoves.all_shifts (h : PhaseMoves q w) (a : AlignedSlots w)
    {i : Incidence.Seam} (T : VertexCharge.SeamModel decomposition i)
    (e : Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.inside
        (filledPage c).toCollaredPiece.inside)
    (j : IncidentSlots i) (gr : ∀ k, k ≠ j → CollarCompatibility i e k)
    (z : OAI.Topology.HermitianLine.Hc (vertex i).toCollaredPiece.inside.X 1) :
    OAI.Topology.HermitianLine.Hc.push e.embedding 1 z ∈ attainableShifts q := by
  obtain ⟨b, rfl⟩ := (T.peripheralGenerators.omitOne j).surjective z
  change OAI.Topology.HermitianLine.Hc.push e.embedding 1 (∑ k, b k • T.peripheralPhase (T.freeBoundaries k.val).val) ∈ _
  rw [map_sum]
  apply (attainableShifts q).sum_mem
  intro k hk
  induction b k using Int.induction_on with
  | zero => rw [zero_smul,map_zero]; exact (attainableShifts q).zero_mem
  | succ i ih =>
    rw [add_smul, map_add]
    exact (attainableShifts q).add_mem ih (h.cuff_shift a T (gr _ k.prop) _ (.inl rfl))
  | pred i ih =>
    rw [sub_eq_add_neg, add_smul, map_add]
    exact (attainableShifts q).add_mem ih (h.cuff_shift a T (gr _ k.prop) _ (.inr rfl))

lemma compatible_left_collar (k : IncidentSlots (pantsIndex c)) (hk : k ≠ productLeg c) :
    CollarCompatibility _ (productEmbedding c) k where
  placement_eq x := (pageInComplement_f c _).trans ((congrArg _ ((vertexGluing c).L.formula x)).trans (pageInSeparatorP c _))
  collar_eq z t := by
    obtain ⟨j, rfl⟩ := (legIndex _).symm.surjective k
    rcases productLeg_cases c j with rfl | ⟨b,rfl⟩
    · exact (hk rfl).elim
    refine ⟨endChart c (endIndex c (some b)) z, (filledPage c).body.inner.open_emb.injective ?_⟩
    rw [boundaryCharts_chart, (filledPage c).body.map_innerCollar]
    exact ((vertexGluing c).L.formula _).trans
      ((congrArg _ ((pantsVertex c).body.map_innerCollar _)).trans
      (cuffP c b z (toHalf t)))

lemma compatible_right_collar (k : IncidentSlots (cableVertex c))
    (hk : k ≠ (legIndex _).symm (cableGluingLeg c)) :
    CollarCompatibility _ (cableEmbedding c) k where
  placement_eq x := (pageInComplement_f c _).trans ((congrArg _ ((vertexGluing c).R.formula x)).trans (pageInSeparatorQ c _))
  collar_eq z t := by
    obtain ⟨j, rfl⟩ := (legIndex _).symm.surjective k
    rcases cableLeg_cases c j with rfl | rfl
    · exact (hk rfl).elim
    refine ⟨endChart c (endIndex c none) z, (filledPage c).body.inner.open_emb.injective ?_⟩
    rw [boundaryCharts_chart, (filledPage c).body.map_innerCollar]
    exact ((vertexGluing c).R.formula _).trans
      ((congrArg _ ((cablePiece c).body.map_innerCollar _)).trans
      (cuffQ c z (toHalf t)))

theorem PhaseMoves.phaseConnected (h : PhaseMoves q w) (a : AlignedSlots w) (T : VertexModels) :
    PhaseConnected q := by
  intro x y eq
  obtain ⟨z, hz⟩ := VertexCharge.PhaseShift.classify eq
  obtain ⟨u, v, rfl⟩ := degreeOne_decomposes c T z
  obtain ⟨z', tr, sh⟩ := (attainableShifts q).add_mem
    (h.all_shifts a (T _) (productEmbedding c) _ compatible_left_collar u)
    (h.all_shifts a (T _) (cableEmbedding c) _ compatible_right_collar v)
    x
  exact .tail tr (h.of_zero_shift _ _ (by simpa only [neg_add_cancel] using sh.symm.trans hz))

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.SlotInsertion
open Set Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Decomposition Skein.EnhancedSewing AnnularWords
variable {M : Models} {R : PhasedCategories}

def TraceFactors (pin : Morita.DegreeZeroClass (vacuumEnd M R) ()) : Prop :=
  ∀ n : ℤ, n = 1 ∨ n = -1 →
    let A := R.C (markedSite M.torus.cylinder)
    ∃ (u : A.cohomHom emptyTangle (twistedVacuum M n)) (v : A.cohomHom
        (twistedVacuum M n) emptyTangle),
      Morita.Homogeneous 0 u ∧ Morita.Homogeneous 0 v ∧ v ⋄ u = pin.val

section

open Skein Skein.TangleCategory

private lemma exists_factorizing_pair (M : Models) (K : BallOperations) (n : ℤ)
    (hn : n = 1 ∨ n = -1) :
    ∃ (p : PhasedFilm K (M.empty .lifted) (twistedVacuum M n)) (q : PhasedFilm K (twistedVacuum M n)
        (M.empty .lifted))
      (b : Bool), SingleSheet p b ∧ SingleSheet q (!b) ∧
      p.diagram = (bareSheet M K b).diagram ∧ q.diagram = (bareSheet M K (!b)).diagram := by
  rw [← twistedVacuum_zero]
  rcases hn with rfl|rfl
  · exact ⟨_, _, true, singleSheet_raiseTwist M K 0, singleSheet_lowerTwist M K 0, rfl, rfl⟩
  · exact ⟨_, _, false, singleSheet_lowerTwist M K (-1), singleSheet_raiseTwist M K (-1), rfl, rfl⟩

variable {K : BallOperations} {c : FilmComposition K} {z : Placements K} {b : DiskCategories c z}
variable {S : DiskExtension b} {L : PhaseLift S.categories}
variable {rail : CylinderOps}

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

theorem traceFactors (P : GeometricRepresentation S L) {D : AnnularModel L.phased rail}
    (H : AnnularWords.TorusModel P.eval_phasedFilm D) : TraceFactors H.pin := by
  intro n hn
  obtain ⟨p, q, b, sp, sq, ep, eq⟩ := exists_factorizing_pair D.models K n hn
  refine ⟨P.eval_phasedFilm.eval p, P.eval_phasedFilm.eval q,
    sp.degree_zero ▸ P.eval_phasedFilm.degree p, sq.degree_zero ▸ P.eval_phasedFilm.degree q, ?_⟩
  have vent : NoCompactInteriorComponent D.models.torus.cylinder := by
    have : PreconnectedSpace D.models.torus.cylinder.inside.X :=
      inferInstanceAs (PreconnectedSpace VertexCharge.TorusBand)
    exact VertexCharge.vent_of_inside _ (.inl (1, 1))
  refine L.inj vent _ _ ?_
  let bare := L.drop (D.models.emptyBoundary (h := .bare))
  let lit := L.drop (D.models.emptyBoundary (h := .lifted))
  let price := P.eval_phasedFilm
  have a :
      lit.mapCohomology (price.eval p) = bare.mapCohomology (price.eval (bareSheet D.models K b)) :=
    (P.erase p).trans ((congrArg _ (congrArg mkClass (Subtype.ext ep))).trans
      (P.erase (bareSheet D.models K b)).symm)
  have d :
      lit.mapCohomology (price.eval q) = bare.mapCohomology
        (price.eval (bareSheet D.models K (!b))) :=
    (P.erase q).trans ((congrArg _ (congrArg mkClass (Subtype.ext eq))).trans
      (P.erase (bareSheet D.models K (!b))).symm)
  refine (lit.mapCohomology_mul (price.eval q) (price.eval p)).trans ?_
  refine (congrArg₂ (fun x y => x ⋄ y) d a).trans ?_
  refine (bare.mapCohomology_mul (price.eval (bareSheet D.models K (!b)))
      (price.eval (bareSheet D.models K b))).symm.trans ?_
  refine (congrArg (bare.mapCohomology (i := D.models.empty .bare) (i' := D.models.empty .bare))
      (H.oppositeSheets.factor price b).symm).trans ?_
  change _ = lit.mapCohomology (price.eval H.mark.movie)
  exact (P.erase (forgetPhase H.mark.movie)).trans (P.erase H.mark.movie).symm

end

open Filter

variable {c : Bool} {q : EndPredicate R (negativeSite c)} {w : SlotPlacements M}

structure InvertibleInsertions (q : EndPredicate R (negativeSite c)) (w : SlotPlacements M)
    (pin : Morita.DegreeZeroClass (vacuumEnd M R) ()) : Prop where
  one (x) : q x ((R.C _).one x)
  radialInsertion (u : UnaryOp (markedSite M.torus.cylinder) (negativeSite c)) (s : Incidence.Slot)
    (g : Skein.CylinderReparam.Interval)
    (he : (Western.pageInComplement c).f ∘ u.embedding.f = (w s).f ∘ (radialPlacement M g).f) :
    q (u.obj emptyTangle) ((R.one u).mapCohomology pin.val)

theorem InvertibleInsertions.phaseMoves {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
    (m : InvertibleInsertions q w pin)
    (f : Charge.PhasedTangles.PhaseInvariance R) (g : TraceFactors pin) :
    PhaseMoves q w where
  of_zero_shift x y e := by
    have z := e.symm
    obtain ⟨l, ct, ⟨K, hK, k⟩, eq⟩ := z.drifts.mpr (neg_zero)
    have sm : l =ᶠ[cocompact _] 0 := by
      filter_upwards [hK.compl_mem_cocompact] with a ha
      exact not_not.mp (fun h => ha (k h))
    obtain ⟨t, r, frame, hu⟩ := f.divide_phase x l (continuousOn_univ.mp ct) sm
    have h : t = y := by
      refine PhasedTangle.ext (frame.trans (congrArg Skein.TangleCategory.Tangle.w e.same))
        (hu.trans ?_)
      funext b
      exact div_eq_iff_eq_mul'.mpr (eq b trivial).symm
    obtain rfl := h
    obtain ⟨a⟩ := r
    exact ⟨_, _, a.deg_inl, a.deg_out, a.id.symm ▸ m.one x⟩
  of_slot_shift i s radialInsertion he n hn := by
    obtain ⟨u, v, hu, hv, e⟩ := g n hn
    refine ⟨(R.one i).mapCohomology u, (R.one i).mapCohomology v, (R.one i).mapCohomology.graded hu,
        (R.one i).mapCohomology.graded hv, ?_⟩
    rw [← (R.one i).mapCohomology_mul v u, e]
    exact m.radialInsertion i s radialInsertion he

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.SlotInsertion
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport Decomposition Skein.EnhancedSewing AnnularWords
  Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
open Set Function

attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

variable {M : Models} {R : PhasedCategories}

variable {I : Type} {A : Morita.IndexedCategory I} {i j : I}

def Conjugate (u : A.cohomHom i i) (v : A.cohomHom j j) : Prop :=
  ∃ e : Morita.CohomologyIso A i j, e.val ⋄ u = v ⋄ e.val

/-- Compatibility of actions of placements up to conjugacy. -/
structure CompatibleInsertions (R : PhasedCategories) : Prop where
  l {r s t z : PhasedSite .lifted} (u : UnaryOp r s) (d : BinaryOp s t z)
    x y (a : (R.C r).cohomHom x x) (g : Morita.Homogeneous 0 a) :
    ∃ v : UnaryOp r z, v.embedding.f = d.leftEmbedding.f ∘ u.embedding.f ∧
      Conjugate ((R.binaryOp d).mapCohomology₂ ((R.one u).mapCohomology a) ((R.C t).one y)) ((R.one v).mapCohomology a)
  r {r s t z : PhasedSite .lifted} (u : UnaryOp r t) (d : BinaryOp s t z)
    x y (a : (R.C r).cohomHom x x) (g : Morita.Homogeneous 0 a) :
    ∃ v : UnaryOp r z, v.embedding.f = d.rightEmbedding.f ∘ u.embedding.f ∧
      Conjugate ((R.binaryOp d).mapCohomology₂ ((R.C s).one y) ((R.one u).mapCohomology a)) ((R.one v).mapCohomology a)
  radialInsertion (M : Models) {Z : Manifold.Collars.CollaredPiece 2} (w : TorusCollar M (markedSite Z)) (b : Skein.CylinderReparam.Interval)
    (a : (R.emptyBoundaryCategory .lifted M.torus.cylinder).cohomHom emptyTangle emptyTangle) (g : Morita.Homogeneous 0 a) :
    Conjugate ((R.unaryPlacementAction .lifted _ Z w).mapCohomology a)
      ((R.unaryPlacementAction .lifted _ Z ((radialPlacement M b).comp w)).mapCohomology a)

lemma conjugate_toEnd {J : Type} {B : Morita.IndexedCategory J} {f : I → J}
    (F : Morita.QuasiFunctor A B f)
    {z} (e : f i = z) (a : A.cohomHom i i) :
    Conjugate (A := B) (i := z) ((F.toEnd i z e).mapCohomology (i := ()) (i' := ()) a)
      (F.mapCohomology a) := by
  cases e
  exact ⟨.refl _ _, (Morita.id_cohomComp _).trans ((F.endAt_h i a).trans
        (Morita.cohomComp_id _).symm)⟩

lemma Conjugate.intertwines {k} {u : A.cohomHom i i} {v : A.cohomHom j j} {a : A.cohomHom k k}
    (p : Conjugate u v) (h : A.LocallyNilpotentCommutator a v) : A.LocallyNilpotentCommutator a u :=
  let ⟨_, s⟩ := p
  near_right h _ s

lemma Conjugate.bijective_of_conjugate (P : Morita.RightModule A) {u : A.cohomHom i i}
    {v : A.cohomHom j j}
    (p : Conjugate u v) (h : RightBijective P v) : RightBijective P u :=
  let ⟨_, s⟩ := p
  (rightBijective_move P _ s).mpr h

lemma actsBijectively_id (P : Morita.RightModule A) : RightBijective P (A.one i) := by
  unfold RightBijective Morita.Bimodule.rightEndAction
  rw [show (fun x : P.cohomology () i => x ◁ A.one i) = id from funext Morita.rightAction_one]
  exact bijective_id

lemma actsBijectively_pair {J K : Type} {B : Morita.IndexedCategory J}
    {C : Morita.IndexedCategory K}
    {f : I × J → K} (F : Morita.QuasiFunctor (A ⊠ B) C f) (P : Morita.RightModule C)
    (x : I) (y : J) :
    RightBijective P (F.mapCohomology₂ (A.one x) (B.one y)) := by
  change RightBijective P (F.mapCohomology ((A ⊠ B).one (x, y)))
  exact (F.mapCohomology_one (x, y)).symm ▸ actsBijectively_id P

variable {rail : CylinderOps}

lemma slots {s : PhasedSite .lifted} (u v : UnaryOp (markedSite M.torus.cylinder) s)
    (e : u.embedding = v.embedding)
    {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()} (T : SweepSystem R rail M) (sl : SlidingLaw T)
      (vac : T.mode 0 0 = pin.val) :
    (R.C s).LocallyNilpotentCommutator ((R.one u).mapCohomology pin.val)
      ((R.one v).mapCohomology pin.val) := by
  let a : Slice (M := M) rail v.embedding (u.obj emptyTangle) := ⟨0, u, e, rfl⟩
  let b : Slice (M := M) rail v.embedding (v.obj emptyTangle) := ⟨0, v, rfl, rfl⟩
  rw [← vac]
  have p : a.operator T 0 = (R.one u).mapCohomology (T.mode 0 0) :=
    (R.one u).endAt_h emptyTangle (T.mode 0 0)
  have q : b.operator T 0 = (R.one v).mapCohomology (T.mode 0 0) :=
    (R.one v).endAt_h emptyTangle (T.mode 0 0)
  exact p ▸ q ▸ sl a b 0

open Decomposition.Western
variable {h : Morita.PerfectHulls} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin Seams.decomposition}
  {w : Slot → TorusCollar M heightSplitting.positiveBoundary}
variable (d : Morita.RightAdjoints) (N : OmissionDiagram F Seams.westComplement w)
  (L : BoundedTest N)

lemma rightBijective_restrictedSlot (air : CompatibleInsertions R)
    (T : SweepSystem R rail M) (sl : SlidingLaw T) (vac : T.mode 0 0 = pin.val)
    (v : UnaryOp (markedSite M.torus.cylinder)
        (markedSite Seams.westComplement.interior.withoutBoundary))
    (s : Slot) (b : Skein.CylinderReparam.Interval)
    (eq : v.embedding.f = (N.restrictedSlots s).f ∘ (radialPlacement M b).f) :
    RightBijective (RestrictedTestModule d N L) ((R.one v).mapCohomology pin.val) := by
  let u := (radialPlacement M b).comp (N.restrictedSlots s)
  apply bijective_on_test d N L _ ((R.one v).mapCohomology.graded pin.degree) s
  rw [show slotOperator N s = _ from N.omitted.weight s]
  apply (conjugate_toEnd (R.unaryPlacementAction .lifted M.torus.cylinder
        Seams.westComplement.interior.withoutBoundary (N.restrictedSlots s))
    (R.emptyBoundaryOps.unary_empty ..) pin.val).intertwines
  apply (air.radialInsertion M (N.restrictedSlots s) b pin.val pin.degree).intertwines
  refine SlotInsertion.slots v (R.emptyBoundaryOps.one .lifted M.torus.cylinder
      Seams.westComplement.interior.withoutBoundary u) ?_ T sl vac
  refine Eq.trans (show v.embedding = u from Manifold.Collars.OrientedEmbedding.ext_fun eq) ?_
  exact (R.emptyBoundaryOps.unary_supported ..).1.symm

section
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} (a : WestPages o)

lemma second_left (e : DisjointArms a) :
    (reflectedInsertion e R).leftEmbedding.f = (a.leftToWest).f :=
  congrArg Manifold.Collars.OrientedEmbedding.f (R.emptyBoundaryOps.binary_supported .lifted
      (orientedPagePiece a .B) (orientedPagePiece a .C) o.interior.withoutBoundary.neg
    ⟨a.leftToWest, a.rightToWest, e⟩).1

lemma second_right (e : DisjointArms a) :
    (reflectedInsertion e R).rightEmbedding.f = (a.rightToWest).f :=
  congrArg Manifold.Collars.OrientedEmbedding.f (R.emptyBoundaryOps.binary_supported .lifted
      (orientedPagePiece a .B) (orientedPagePiece a .C) o.interior.withoutBoundary.neg
    ⟨a.leftToWest, a.rightToWest, e⟩).2.1

end

variable (a : PagePresentation)

theorem bothPhaseConnected
    (aim : AlignedSlots N.restrictedSlots)
    (air : CompatibleInsertions R) (rays : Charge.PhasedTangles.PhaseInvariance R)
      (g : TraceFactors pin)
    (T : SweepSystem R rail M) (sl : SlidingLaw T) (vac : T.mode 0 0 = pin.val)
    (ch : PageCharts.VertexModels)
    (e : DisjointArms a.toWestPages) :
    BothPhaseConnected d N e where
  left L := PhaseMoves.phaseConnected (c := false) (InvertibleInsertions.phaseMoves (q := InvertibleLeft (reflectedAction e R) (RestrictedTestModule d N L))
      ⟨fun x y => actsBijectively_pair _ _ x y, by
        intro u s b he y
        obtain ⟨v, hv, eq⟩ := air.l u (reflectedInsertion e R) emptyTangle y pin.val pin.degree
        exact eq.bijective_of_conjugate _ (rightBijective_restrictedSlot d N L air T sl vac v s b
          (hv.trans ((congrArg (· ∘ u.embedding.f) (second_left a.toWestPages e)).trans he)))⟩ rays g) aim ch
  right L := PhaseMoves.phaseConnected (c := true) (InvertibleInsertions.phaseMoves (q := InvertibleRight (reflectedAction e R) (RestrictedTestModule d N L))
      ⟨fun y x => actsBijectively_pair _ _ x y, by
        intro u s b he y
        obtain ⟨v, hv, eq⟩ := air.r u (reflectedInsertion e R) emptyTangle y pin.val pin.degree
        exact eq.bijective_of_conjugate _ (rightBijective_restrictedSlot d N L air T sl vac v s b
          (hv.trans ((congrArg (· ∘ u.embedding.f) (second_right a.toWestPages e)).trans he)))⟩ rays g) aim ch

lemma slot_aligned {K : Skein.BallOperations} {l : Detection.TraceMovies K (s := heightSplitting.positiveBoundary) emptyTangle}
    {W : Detection.SlotWindows M Seams.decomposition l} (n : OmissionDiagram F Seams.westComplement
        W.window) :
    AlignedSlots n.restrictedSlots :=
  fun s z b => (congrFun (n.foot s) (z, b)).trans (W.placement_eq s z b)

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.SlotInsertion
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport Decomposition Skein.EnhancedSewing AnnularWords
  Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
open Set Function

attribute [local irreducible] Morita.Bimodule.comp Morita.QuasiFunctor.mapCohomology
  Morita.QuasiFunctor.compose

variable {M : Models} {R : PhasedCategories}

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory Skein.CylinderReparam Skein.PhasedTangle

variable {H : Morita.PerfectHulls} {F : Skein.TangleOperad.PerfectAction H R}
  {P : F.action.OperadLaws} (c : F.Comparison P)

include c

omit c in
private lemma placementFamily_radialSlide (b : Skein.CylinderReparam.Interval) :
    Skein.Cylinder.PlacementFamily Skein.FramedFamily.R unitInterval
      (fun t => radialPlacement M (Interval.slide 1 b t)) :=
  Skein.Cylinder.RectFamily.placement (P := Skein.FramedFamily.R) (s := unitInterval)
    (a := fun t => ⟨.refl M.torus, Interval.slide 1 b t⟩) ⟨.const _, Interval.slide_high 1 b⟩

private lemma isotopy_transport {Z : Manifold.Collars.CollaredPiece 2}
    (w : TorusCollar M (markedSite Z)) (b : Skein.CylinderReparam.Interval) (a) :
    (Skein.TangleOperad.HullComparison.unaryFunctor R (R.emptyBoundaryOps.one .lifted
          M.torus.cylinder Z w)).mapEndClass a =
      (Skein.TangleOperad.HullComparison.unaryFunctor R
          (R.emptyBoundaryOps.one .lifted M.torus.cylinder Z
            ((radialPlacement M b).comp w))).mapEndClass a := by
  let g t := (radialPlacement M (Interval.slide 1 b t)).comp w
  have path :
      InsertionFamilyOn Skein.FramedFamily.R unitInterval (fun t => phasedUnary
          (R.emptyBoundaryOps.one .lifted M.torus.cylinder Z (g t))) := by
    rw [emptyInsertions_unique R.emptyBoundaryOps emptyInsertions]
    apply emptyUnary_family
    change Skein.Cylinder.PlacementFamily Skein.FramedFamily.R unitInterval g
    exact (placementFamily_radialSlide (M := M) b).thenP (Skein.Cylinder.PlacementFamily.const w)
  have zero : g 0 = w := by
    unfold g
    rw [Interval.slide_zero, show radialPlacement M 1 =
        .refl _ from Skein.Cylinder.Rect.placement_refl]
    rfl
  have one : g 1 = _ := congrArg (fun b => (radialPlacement M b).comp w) (Interval.slide_one 1 b)
  have e :
      (Skein.TangleOperad.HullComparison.unaryFunctor R
          (R.emptyBoundaryOps.one .lifted M.torus.cylinder Z (g 0))).mapEndClass a =
      (Skein.TangleOperad.HullComparison.unaryFunctor R (R.emptyBoundaryOps.one .lifted M.torus.cylinder Z (g 1))).mapEndClass a :=
    Skein.TangleOperad.HullComparison.unary_isotopy c (fun t => R.emptyBoundaryOps.one .lifted M.torus.cylinder Z (g t)) path.family a
  rwa [zero, one] at e

lemma compatibleInsertions : CompatibleInsertions R where
  l {r s t z} u d x y a g := by
    obtain ⟨v, e, f⟩ := Skein.TangleOperad.HullComparison.specialize_left c u d y
    specialize f ((R.C r).bundled.classOf ⟨a, g⟩)
    unfold idClass at f
    rw [QuasiFunctor.mapEndClass_classOf, QuasiFunctor.mapEndClass₂_classOf,
        QuasiFunctor.mapEndClass_classOf, classOf_eq_iff, QuasiFunctor.pairEnd_cls] at f
    exact ⟨v, e, f⟩
  r {r s t z} u d x y a g := by
    obtain ⟨v, e, f⟩ := Skein.TangleOperad.HullComparison.specialize_right c u d y
    specialize f ((R.C r).bundled.classOf ⟨a, g⟩)
    unfold idClass at f
    rw [QuasiFunctor.mapEndClass_classOf, QuasiFunctor.mapEndClass₂_classOf,
        QuasiFunctor.mapEndClass_classOf, classOf_eq_iff, QuasiFunctor.pairEnd_cls] at f
    exact ⟨v, e, f⟩
  radialInsertion M {Z} w b a g := by
    have f :=
      isotopy_transport c w b ((R.emptyBoundaryCategory .lifted M.torus.cylinder).bundled.classOf
          ⟨a, g⟩)
    rw [QuasiFunctor.mapEndClass_classOf, QuasiFunctor.mapEndClass_classOf, classOf_eq_iff] at f
    exact f

end Western.SlotInsertion

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western
namespace SlotInsertion

lemma phases_connected :
    BothPhaseConnected CategoryTheory.BigradedDG.adjointKernels Charge.chargeSewing
      linkComparison.1 :=
  bothPhaseConnected CategoryTheory.BigradedDG.adjointKernels Charge.chargeSewing
    Decomposition.Western.presentation
    (slot_aligned (W := Annulus.TorusCharts.charts Annulus.parallelCores.models)
        Charge.chargeSewing)
    (compatibleInsertions Annulus.MixedDiagrams.fits)
    (Charge.Sewing.PhaseGeneration.realizes_phase Annulus.MixedDiagrams.diagramActions
        Annulus.MixedDiagrams.diagramSystem) (traceFactors Excision.cylinderAction
        Annulus.annularHolonomy)
    (Sweep.cyclicSweep Annulus.parallelCores.models)
      (Sweep.sweep_slides Annulus.parallelCores.models) Sweep.sweep_graph_descent.vac
    Decomposition.Seams.vertexModel linkComparison.1

end SlotInsertion

def testDecomposition :
    Cap.SupportPairing linkComparison.1 CategoryTheory.BigradedDG.adjointKernels Charge.chargeSewing :=
  SlotInsertion.testSupport CategoryTheory.BigradedDG.adjointKernels Charge.chargeSewing
    linkComparison.1 SlotInsertion.phases_connected

lemma SlotInsertion.test_separate_bounds : SlotInsertion.SeparateBounds testDecomposition :=
  SlotInsertion.separate_bounds SlotInsertion.phases_connected

end Western

end

end OAI.Geometry.ExoticSphere
