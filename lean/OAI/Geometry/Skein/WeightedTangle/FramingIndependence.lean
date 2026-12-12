import OAI.Geometry.Skein.CylinderMovie.FrameMonodromy
import OAI.Geometry.Skein.WeightedTangle.Crossing.FramingPaths
import OAI.Geometry.Skein.WeightedTangle.CrossingArrows
import OAI.Geometry.Skein.WeightedTangle.CrossingTriangles
import OAI.Geometry.Skein.WeightedTangle.MovieEvaluation

/-!
Transport along framing paths has trivial monodromy on the arrows of the crossing. This gives a
crossing arrow independent of the framing path.
-/

/-! ## Transport on wires -/

namespace OAI.Geometry.Skein.WeightedTangle.DiskComposition

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open CylinderReparam SpatialAlgebra CylinderMovie OAI.CategoryTheory.DG PhasedTangle.Fiber
  _root_.CategoryTheory
open OAI.CategoryTheory.DG.ArrowMonoid (tag tag_mul tag_inj)
variable {F : GlobalDiagram .bare} (s : IsLocal F)

section
variable {P : Topology.Prism} {a b : Color (allSignatures .bare) P}

private lemma at_embedding {x y : ObjectFamily a} (k : SpatialAlgebra.Unary a b)
    (w : (fiber F a).cohomHom x y) (p : P) :
    s.cylinderAlgebra.send (k.op p) (stepMap p w) =
      stepMap (x := k.apply x) (y := k.apply y) p ((CohomologyCat.Q.map (fiberUnary F k)).map
          w) := by
  have t :=
    congrArg (fun f : (fiber F a).toCategory ⟶
        (actual F (b.signature p)).toCategory => (CohomologyCat.Q.map f).monoidMap (tag w))
      (sample_push F k p)
  simp only [Functor.map_comp, CohomologyCat.comp_monoidMap] at t
  exact tag_inj t

lemma move_embedding (x y : ObjectFamily a) (k : SpatialAlgebra.Unary a b)
    (p q : P) (u : s.cylinderAlgebra.Hom (x.get p) (y.get p)) :
    (bareTheory s).move (k.apply x).pp (k.apply y).pp p q (s.cylinderAlgebra.send (k.op p) u) =
      s.cylinderAlgebra.send (k.op q) ((bareTheory s).move x.pp y.pp p q u) := by
  obtain ⟨w, rfl⟩ := (stepMap_bij s x y p).surjective u
  rw [at_embedding, bareTheory_move, bareTheory_move, at_embedding]

end

section
variable {M N : Manifold.Collars.CollaredPiece 2} {c : ℝ → WeightedTangle.Boundary M}
  {d : ℝ → WeightedTangle.Boundary N}
  {x y : ∀ t, DecoratedTangle (c t)}

local notation "I" => Topology.Prism.interval

private lemma line : SmoothChangeOn (vec ℝ) R unitIntervalSet unitIntervalSet id where
  maps _ m := m
  smooth _ _ := (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin

lemma wide_plot (a : DecoratedTangleFamilyOn R unitIntervalSet x) :
    DecoratedTanglePlot (fun i : I => x i.val) :=
  (a.reparam DiskComposition.line).family.plot

abbrev shift (a : DecoratedTangleFamilyOn R unitIntervalSet x)
    (b : DecoratedTangleFamilyOn R unitIntervalSet y)
    (u : s.cylinderAlgebra.Hom (x 0) (y 0)) : s.cylinderAlgebra.Hom (x 1) (y 1) :=
  (bareTheory s).move (wide_plot a) (wide_plot b) 0 1 u

lemma shift_send {k : ∀ t, PhasedTangle.Unary (c t) (d t)}
    (h : InsertionFamilyOn R unitIntervalSet k)
    (a : DecoratedTangleFamilyOn R unitIntervalSet x) (b : DecoratedTangleFamilyOn R unitIntervalSet
        y)
    (ea : DecoratedTangleFamilyOn R unitIntervalSet (fun t => applyUnary (k t) (x t)))
    (eb : DecoratedTangleFamilyOn R unitIntervalSet (fun t => applyUnary (k t) (y t)))
    (u : s.cylinderAlgebra.Hom (x 0) (y 0)) :
    shift s ea eb (s.cylinderAlgebra.send (k 0) u) =
      s.cylinderAlgebra.send (k 1) (without_expected_type shift s a b u) :=
  move_embedding (a := stageColor (wide_plot a).background) (b := stageColor
      (wide_plot ea).background) s
    ⟨_, wide_plot a⟩ ⟨_, wide_plot b⟩ (plainOperationFamily (fun p => k p.val)
        (h.reparam DiskComposition.line).family.plot) 0 1 u

variable {c₀ : WeightedTangle.Boundary M} {x' y' : ℝ → DecoratedTangle c₀}

abbrev pathOfUnitFamily (a : DecoratedTangleFamilyOn R unitIntervalSet x') : ObjectPath (x' 0) (x' 1) :=
  ⟨x', rfl, rfl, a⟩

lemma shift_trace (a : DecoratedTangleFamilyOn R unitIntervalSet x')
    (b : DecoratedTangleFamilyOn R unitIntervalSet y')
    (u : s.cylinderAlgebra.Hom (x' 0) (y' 0)) :
    s.cylinderAlgebra.trace (pathOfUnitFamily b) ⋄ u = shift s a b u ⋄ s.cylinderAlgebra.trace
      (pathOfUnitFamily a) := by
  apply tag_inj
  erw [tag_mul, tag_mul, s.tag_trace, s.tag_trace]
  exact (bareTheory_move_closedPath s (objectOverPath (pathOfUnitFamily a)) (objectOverPath (pathOfUnitFamily b)) 0 1
      u).symm

end

open Cylinder
variable [IntervalOperations] {p q r t : ℝ → Points}

lemma wide_stack {x : ∀ z, Tangle (p z) (q z)} {y : ∀ z, Tangle (q z) (r z)}
    (a : DecoratedTangleFamilyOn R unitIntervalSet x) (b : DecoratedTangleFamilyOn R unitIntervalSet
        y) :
    DecoratedTangleFamilyOn R unitIntervalSet (fun z => stack (x z) (y z)) :=
  concat_family (show IsCompact unitIntervalSet from isCompact_Icc) a b (fun _ => rfl) (.const _)

private lemma wide_stackingOp {x : ∀ z, Tangle (p z) (q z)} {y : ∀ z, Tangle (q z) (r z)}
    (a : DecoratedTangleFamilyOn R unitIntervalSet x) (b : DecoratedTangleFamilyOn R unitIntervalSet
        y) :
    InsertionFamilyOn R unitIntervalSet (fun z => joinOp (e := Boundary.bare (p z) (q z))
        (d := Boundary.bare (q z) (r z))
      rfl .half) :=
  joinFamily _ (show IsCompact unitIntervalSet from isCompact_Icc) (.of_signature a.background)
    (.of_signature b.background) (.const _)

variable {x y : ∀ z, Tangle (q z) (r z)} {l : ∀ z, Tangle (p z) (q z)} {d : ∀ z, Tangle (r z) (t z)}

lemma shift_left (h : DecoratedTangleFamilyOn R unitIntervalSet l)
    (a : DecoratedTangleFamilyOn R unitIntervalSet x)
    (b : DecoratedTangleFamilyOn R unitIntervalSet y)
    (u : s.cylinderAlgebra.Hom (x 0) (y 0)) :
    shift s (wide_stack h a) (wide_stack h b) (stackHom s.cylinderAlgebra
        (s.cylinderAlgebra.one (l 0)) u) =
      stackHom s.cylinderAlgebra (s.cylinderAlgebra.one (l 1))
        (without_expected_type shift s a b u) := by
  unfold stackHom
  rw [s.cylinderAlgebra.one_span, s.cylinderAlgebra.one_span]
  exact shift_send s (slotR_wide (wide_stackingOp h a) h) a b (wide_stack h a) (wide_stack h b) u

lemma shift_right (h : DecoratedTangleFamilyOn R unitIntervalSet d)
    (a : DecoratedTangleFamilyOn R unitIntervalSet x)
    (b : DecoratedTangleFamilyOn R unitIntervalSet y)
    (u : s.cylinderAlgebra.Hom (x 0) (y 0)) :
    shift s (wide_stack a h) (wide_stack b h) (stackHom s.cylinderAlgebra u
        (s.cylinderAlgebra.one (d 0))) =
      stackHom s.cylinderAlgebra (without_expected_type shift s a b u)
        (s.cylinderAlgebra.one (d 1)) := by
  unfold stackHom
  rw [s.cylinderAlgebra.span_one, s.cylinderAlgebra.span_one]
  exact shift_send s (slotL_wide (wide_stackingOp a h) h) a b (wide_stack a h) (wide_stack b h) u

lemma wide_wrap (u : DecoratedTangleFamilyOn R unitIntervalSet l)
    (v : DecoratedTangleFamilyOn R unitIntervalSet d)
    (a : DecoratedTangleFamilyOn R unitIntervalSet x) :
    DecoratedTangleFamilyOn R unitIntervalSet (fun z => wrap (l z) (d z) (x z)) :=
  wide_stack (wide_stack u a) v

lemma shift_whiskerHom (u : DecoratedTangleFamilyOn R unitIntervalSet l)
    (v : DecoratedTangleFamilyOn R unitIntervalSet d)
    (a : DecoratedTangleFamilyOn R unitIntervalSet x) (b : DecoratedTangleFamilyOn R unitIntervalSet
        y)
    (f : s.cylinderAlgebra.Hom (x 0) (y 0)) :
    shift s (wide_wrap u v a) (wide_wrap u v b) (whiskerHom s.cylinderAlgebra (l 0) (d 0) f) =
      whiskerHom s.cylinderAlgebra (l 1) (d 1) (without_expected_type shift s a b f) := by
  exact (shift_right s v (wide_stack u a) (wide_stack u b) _).trans
    (congrArg (stackHom s.cylinderAlgebra · (s.cylinderAlgebra.one _)) (shift_left s u a b f))

lemma trace_whiskerHom {p' t' : Points} {l' : ∀ z, Tangle p' (q z)} {d' : ∀ z, Tangle (r z) t'}
    (u : DecoratedTangleFamilyOn R unitIntervalSet l')
      (v : DecoratedTangleFamilyOn R unitIntervalSet d')
    (a : DecoratedTangleFamilyOn R unitIntervalSet x) (b : DecoratedTangleFamilyOn R unitIntervalSet
        y)
    (f : s.cylinderAlgebra.Hom (x 0) (y 0)) :
    s.cylinderAlgebra.trace (pathOfUnitFamily (wide_wrap u v b)) ⋄ whiskerHom s.cylinderAlgebra (l' 0)
      (d' 0) f =
      whiskerHom s.cylinderAlgebra (l' 1) (d' 1) (without_expected_type shift s a b f) ⋄
        s.cylinderAlgebra.trace (pathOfUnitFamily (wide_wrap u v a)) := by
  rw [← shift_whiskerHom s u v a b]
  exact shift_trace s (wide_wrap u v a) (wide_wrap u v b) (whiskerHom s.cylinderAlgebra (l' 0)
      (d' 0) f)

end

end OAI.Geometry.Skein.WeightedTangle.DiskComposition

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

variable {I : Type} [Finite I]

open DiskComposition CylinderReparam CylinderMovie
variable {m : ℝ → Framing}

lemma Braid.straight_eq (a : Braid I) (r : EndpointConfig I) (h : (fun _ => r) = a.endpoints)
    (e : ∀ i x, (a.strands i).framedPoint x = r.points i) :
    a.act (fun _ => r) h = vertical r.spots := by
  refine congrArg Cylinder.ExtendedDecoration.act (Cylinder.ExtendedDecoration.ext ?_)
  funext z
  have t : ∀ i, Crossing.ConstantNearEnds (a.strands i).framedPoint (z.2 - 1) := fun i _ _ _ => by rw [e,e]
  have k : far (z.2 - 1) true z.2 := sub_lt_self _ zero_lt_one
  have f := a.ends t k z.1
  rw [← h] at f
  exact f

lemma Braid.equivalentFramings (a b : Braid I)
    (r s : Bool → EndpointConfig I) (h : r = a.endpoints) (k : s = b.endpoints)
    (e : ∀ i x, (a.strands i).position x = (b.strands i).position x) :
    EquivalentFramings (a.act r h) (b.act s k) := by
  intro z
  dsimp only [act]
  erw [Cylinder.ExtendedDecoration.act_extendedDecoration,
      Cylinder.ExtendedDecoration.act_extendedDecoration]
  change ∃ L : Plane →ₗ[ℝ] Plane, 0 < L.det ∧ ∀ v, b.w z v = L (a.w z v)

  by_cases m : z ∈ TangleCategory.support a.w
  · rcases z with ⟨y, t⟩
    obtain ⟨i, (rfl : (a.strands i).position t = y)⟩ := (a.support _).mp m
    let A := (a.strands i).framedPoint t
    let B := (b.strands i).framedPoint t
    let L := B.frame.toLinearMap.comp A.iso.symm.toLinearMap
    have pos : 0 < L.det := by
      apply pos_of_mul_pos_left _ A.pos.le
      change 0 < L.det * A.iso.toLinearMap.det
      rw [← LinearMap.det_comp, show L.comp A.iso.toLinearMap = B.frame.toLinearMap from
        LinearMap.ext fun v => congrArg _ (A.iso.symm_apply_apply v)]
      exact B.pos
    have d : (a.strands i).slope t = (b.strands i).slope t := by
      rw [← Strand.position_d, ← Strand.position_d, funext (e i)]
    refine ⟨L, pos, fun v => ?_⟩
    change Plane × ℝ at v
    rw [a.eval, e, b.eval]
    change B.frame (v.1 - (b.strands i).slope t v.2) =
      B.frame (A.iso.symm (A.iso (v.1 - (a.strands i).slope t v.2)))
    rw [A.iso.symm_apply_apply, d]
  have n : z ∉ TangleCategory.support b.w := by
    intro l
    obtain ⟨i, f⟩ := (b.support _).mp l
    exact m ((a.support _).mpr ⟨i, (e i _).trans f⟩)
  rw [not_not.mp m, not_not.mp n]
  exact ⟨LinearMap.id, by simp, fun _ => rfl⟩

abbrev west (n : Framing) := (endpoints n false).spots

abbrev east (n : Framing) := (endpoints n true).spots

lemma equivalentFramings_underlyingCrossing (a b : Framing) (e : Offset) (he) :
    EquivalentFramings (underlyingCrossing a e he) (underlyingCrossing b e he) :=
  Braid.equivalentFramings _ _ _ _ _ _ (fun _ _ => rfl)

namespace SmoothFramingPath

lemma underlyingCrossing_wide (h : SmoothFramingPath m) (e : Offset) (he) :
    DecoratedTangleFamilyOn R unitIntervalSet (fun t => underlyingCrossing (m t) e he) := by
  have c : IsCompact unitIntervalSet := isCompact_Icc
  refine SmoothBraidFamily.act (A := R) (a := fun t => crossing (m t) e he)
    ?_ c (endpoints ∘ m) (fun t => crossing_foot (m t) e he)
  intro i
  constructor
  · intro z _
    exact (((branch standardFraming e i).point _).comp smoothAt_snd).smoothGermWithin
  · intro z _
    exact ((smoothAt_fst.prodVec smoothAt_snd).post _ (h.smooth i) rfl).smoothGermWithin
  · obtain ⟨r, d, u⟩ := h.stop
    exact ⟨_, d.max interiorRadius_shape, fun t _ => spot_constantNearEnds _ (u t i)⟩

private def step (side : Bool) (x : ℝ) :=
  cond side (Real.smoothTransition (-x+1/2)) (Real.smoothTransition (x+1/2))

private lemma step_smooth (side) : ContDiff ℝ ∞ (step side) := by
  cases side
  · exact Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  · exact Real.smoothTransition.contDiff.comp (contDiff_id.neg.add contDiff_const)

private def phase (side toe : Bool) (t : ℝ) := if side = toe then 0 else t

private lemma tail (side toe) (t : ℝ) {x : ℝ} (l : far (3/4) toe x) :
    t * step side x = phase side toe t := by
  cases side <;> cases toe <;> simp [far, phase, step] at *
  · exact .inr (by linarith)
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · exact .inr (by linarith)

private def collarPoint (m : ℝ → Framing) (side) (i) (z : ℝ × ℝ) :=
  (endpoints (m (z.1 * step side z.2)) side).points i

private lemma foot (side toe : Bool) (t i) {x} (l : far (3/4) toe x) :
    collarPoint m side i (t, x) = (endpoints (m (phase side toe t)) side).points i :=
  congrArg (fun p => (endpoints (m p) side).points i) (tail side toe t l)

private lemma ends (side t i) :
    Crossing.ConstantNearEnds (fun x => collarPoint m side i (t, x)) (3/4) :=
  fun _ _ h => (foot side _ t i h).trans (foot side _ t i (interiorRadius_shape.far _)).symm

variable (h : SmoothFramingPath m) (side : Bool)
include h

private lemma band (i) :
    ContDiff ℝ ∞ (fun z => (collarPoint m side i z).frame) :=
  (h.smooth i).comp ((contDiff_fst.mul ((step_smooth side).comp contDiff_snd)).prodMk
    (contDiff_const (c := tip side)))

private def collarBraid (t : ℝ) : Braid Bool where
  strands i :=
    { framedPoint := fun x => collarPoint m side i (t, x)
      smooth_position := contDiff_const (c := ((endpoints standardFraming side).points i).y)
      smooth := (band h side i).comp (contDiff_const.prodMk contDiff_id)
      constantNearEnds := ⟨_, interiorRadius_shape, ends (m := m) side t i⟩ }
  sep _ := (endpoints standardFraming side).sep

private lemma collarEnds (t) :
    (fun toe => endpoints (m (phase side toe t)) side) =
      (h.collarBraid side t).endpoints :=
  funext fun _ => EndpointConfig.ext (funext fun i =>
    (foot side _ t i (interiorRadius_shape.far _)).symm)

private def collarTangle (t) :=
  (h.collarBraid side t).act _ (h.collarEnds side t)

private lemma wide_collarTangle :
    DecoratedTangleFamilyOn R unitIntervalSet (h.collarTangle side) := by
  refine SmoothBraidFamily.act (A := R) (a := h.collarBraid side) ?_
    (show IsCompact unitIntervalSet from isCompact_Icc) _ (h.collarEnds side)
  intro i
  constructor
  · intro z _
    exact (smoothAt_const (B := TangleCategory.Euclidean 2)
        ((endpoints standardFraming side).points i).y).smoothGermWithin
  · intro z _
    exact ((smoothAt_fst.prodVec smoothAt_snd).post _ (band h side i) rfl).smoothGermWithin
  · exact ⟨_, interiorRadius_shape, fun t _ => ends (m := m) side t i⟩

private lemma equivalentFramings_collarTangle (t) :
    EquivalentFramings (h.collarTangle side 0) (h.collarTangle side t) :=
  Braid.equivalentFramings _ _ _ _ _ _ (fun _ _ => rfl)

private lemma constant_at_zero (i x) :
    ((h.collarBraid side 0).strands i).framedPoint x = (endpoints (m 0) side).points i :=
  congrArg (fun t => (endpoints (m t) side).points i) (zero_mul (step side x))

def westCollarTangle (t) : DiskComposition.Tangle (west (m 0)) (west (m t)) :=
  h.collarTangle false t

def eastCollarTangle (t) : DiskComposition.Tangle (east (m t)) (east (m 0)) :=
  h.collarTangle true t

lemma west_wide : DecoratedTangleFamilyOn R unitIntervalSet h.westCollarTangle :=
  h.wide_collarTangle false

lemma east_wide : DecoratedTangleFamilyOn R unitIntervalSet h.eastCollarTangle :=
  h.wide_collarTangle true

lemma west_equivalentFramings (t) :
    EquivalentFramings (h.westCollarTangle 0) (h.westCollarTangle t) :=
  h.equivalentFramings_collarTangle false t

lemma east_equivalentFramings (t) :
    EquivalentFramings (h.eastCollarTangle 0) (h.eastCollarTangle t) :=
  h.equivalentFramings_collarTangle true t

lemma west_straight : h.westCollarTangle 0 = vertical (west (m 0)) :=
  Braid.straight_eq (h.collarBraid false 0) (endpoints (m 0) false)
    (funext fun _ => EndpointConfig.ext (funext fun i => (h.constant_at_zero false i _).symm))
      (h.constant_at_zero false)

lemma east_straight : h.eastCollarTangle 0 = vertical (east (m 0)) :=
  Braid.straight_eq (h.collarBraid true 0) (endpoints (m 0) true)
    (funext fun _ => EndpointConfig.ext (funext fun i => (h.constant_at_zero true i _).symm))
      (h.constant_at_zero true)

end SmoothFramingPath

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

/-! ## `FramedArrow` transport -/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open _root_.CategoryTheory
variable {P Q : Topology.Prism}

open SmoothFramingPath OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.Topology.Prism
variable {A : OrdinaryTheory}

abbrev crossingHom (A : OrdinaryTheory) (m : Framing) :=
  A.interpretation.homology (ClosedTerm.weightZero A.labels (negativeTangle m))
    (ClosedTerm.weightZero A.labels (positiveTangle m))

structure FramedArrow (A : OrdinaryTheory) where
  framing : Framing
  arrow : crossingHom A framing

namespace FramedArrow

variable {m : P → Framing} {x y z : FramedArrow A} {i j k : P}

def push (h : FramingPlot m) (i j : P) (g : crossingHom A (m i)) :
    crossingHom A (m j) :=
  A.transport.move (.weightZero A.labels (negativeTangle_plot h) i j)
    (.weightZero A.labels (positiveTangle_plot h) i j) g

lemma bijective (h : FramingPlot m) (i j : P) :
    Bijective (push (A := A) h i j) :=
  A.transport.move_bijective (.weightZero A.labels (negativeTangle_plot h) i j)
    (.weightZero A.labels (positiveTangle_plot h) i j)

def Parallel (h : FramingPlot m) (i j : P) (x y : FramedArrow A) : Prop :=
  ∃ g, x = ⟨_, g⟩ ∧ y = ⟨_, push h i j g⟩

variable {h : FramingPlot m}

lemma Parallel.start (a : Parallel h i j x y) : x.framing = m i :=
  let ⟨_, e, _⟩ := a; congrArg framing e

lemma Parallel.end_ (a : Parallel h i j x y) : y.framing = m j :=
  let ⟨_, _, e⟩ := a; congrArg framing e

lemma exists_arrow {v : Framing} (e : x.framing = v) :
    ∃ g, x = ⟨v,g⟩ := by subst v; exact ⟨x.arrow,rfl⟩

lemma exists_parallel (h : FramingPlot m) (e : x.framing = m i) (j : P) :
    ∃ y, Parallel h i j x y := by
  obtain ⟨g, rfl⟩ := exists_arrow e
  exact ⟨_, g, rfl, rfl⟩

lemma Parallel.eq (a : Parallel h i j x y) (b : Parallel h i j x z) : y = z := by
  obtain ⟨_, rfl, rfl⟩ := a
  obtain ⟨_, E, rfl⟩ := b
  cases E; rfl

lemma Parallel.split (a : Parallel h i j x y) (b : Parallel h j k y z) : Parallel h i k x z := by
  obtain ⟨_, rfl, rfl⟩ := a
  obtain ⟨_, E, rfl⟩ := b
  cases E
  refine ⟨_, rfl, congrArg (mk _) ?_⟩
  exact A.transport.move_split (.weightZero A.labels (negativeTangle_plot h) i k)
    (.weightZero A.labels (positiveTangle_plot h) i k)
    j (RegularTangle.weightZero _).disjointWeights (RegularTangle.weightZero _).disjointWeights _

lemma Parallel.symm (a : Parallel h i j x y) : Parallel h j i y x := by
  obtain ⟨_, rfl, rfl⟩ := a
  refine ⟨_, rfl, congrArg (mk _) ?_⟩
  exact (A.transport.move_cancel (.weightZero A.labels (negativeTangle_plot h) i j)
      (.weightZero A.labels (positiveTangle_plot h) i j) _).symm

lemma parallel_refl (h : FramingPlot m) (i : P) (e : x.framing = m i) :
    Parallel h i i x x := by
  obtain ⟨g, rfl⟩ := exists_arrow e
  refine ⟨_, rfl, congrArg (mk _) ?_⟩
  exact (A.transport.move_self (.weightZero A.labels (negativeTangle_plot h) i i)
      (.weightZero A.labels (positiveTangle_plot h) i i) g).symm

lemma parallel_pull (h : FramingPlot m) (f : Q ⟶ P)
    {n : Q → Framing} (w : FramingPlot n) (e : ∀ q, m (f q) = n q) (s t : Q) :
    Parallel h (f s) (f t) x y ↔ Parallel w s t x y := by
  cases funext e
  have h' (g : crossingHom A (m (f s))) : push w s t g = push h (f s) (f t) g :=
    A.transport.move_pull f (.weightZero A.labels (negativeTangle_plot h) _ _) (.weightZero A.labels (positiveTangle_plot h) _ _) g
  unfold Parallel
  simp only [h']

lemma const_parallel (v : Framing) (i j : P) (e : x.framing = v) :
    Parallel (.const v) i j x x :=
  (parallel_pull (.const v) (Topology.Prism.const P i) (.const v) (fun _ => rfl) i j).mp
    (parallel_refl (.const v) i e)

open SmoothPaths OAI.Topology.AffinePlot

/-- Smooth transport. -/
def Connected (x y : FramedArrow A) : Prop :=
  ∃ (f : ℝ → Framing) (h : SmoothFramingPath f), Parallel h.plot 0 1 x y

private abbrev mid : interval := ⟨(1/2 : ℝ), ⟨by norm_num, by norm_num⟩⟩

private def stem (a b : Topology.Prism.interval) : Topology.Prism.interval ⟶ interval :=
  SmoothPaths.affineSegment (s := Topology.Prism.interval.cell.piece) a b

private lemma stem_lo (a b : Topology.Prism.interval) : stem a b 0 = a :=
  SmoothPaths.affineSegment_zero (s := Topology.Prism.interval.cell.piece) a b

private lemma stem_hi (a b : Topology.Prism.interval) : stem a b 1 = b :=
  SmoothPaths.affineSegment_one (s := Topology.Prism.interval.cell.piece) a b

lemma Connected.trans (u : Connected x y) (v : Connected y z) : Connected x z := by
  obtain ⟨f, a, l⟩ := u
  obtain ⟨g, b, r⟩ := v
  have e : f 1 = g 0 := l.end_.symm.trans r.start
  have h := a.smooth_join b e
  refine ⟨_, h, Parallel.split (j := mid) (y := y) ?_ ?_⟩
  · have d := (parallel_pull h.plot (stem 0 mid) a.plot ?_ 0 1).mpr l
    · rwa [stem_lo, stem_hi] at d
    intro t
    change join f g (t.val * (1/2 - 0) + 0) = _
    convert! join_left (m := f) (n := g) t using 2; ring
  · have d := (parallel_pull h.plot (stem mid 1) b.plot ?_ 0 1).mpr r
    · rwa [stem_lo, stem_hi] at d
    intro t
    change join f g (t.val * (1 - 1/2) + 1/2) = _
    convert! join_right e t using 2; ring

lemma Connected.symm (u : Connected x y) : Connected y x := by
  obtain ⟨f, a, l⟩ := u
  refine ⟨_, a.rev, (parallel_pull a.plot (stem 1 0) a.rev.plot ?_ 0 1).mp ?_⟩
  · intro t
    exact congrArg f (show t.val * (0-1) + (1 : ℝ) = 1-t.val by ring)
  · rw [stem_lo, stem_hi]
    exact l.symm

lemma Connected.refl (x : FramedArrow A) : Connected x x :=
  ⟨_, SmoothFramingPath.const x.framing, const_parallel _ 0 1 rfl⟩

lemma segment (h : FramingPlot m) {s : Piece P.s} (p q : s.v) (c : SmoothPaths.SmoothOnPiece m s)
    (a : Parallel h (s.i p) (s.i q) x y) : Connected x y := by
  have path := SmoothPaths.SmoothOnPiece.smoothFramingPath p q c h
  refine ⟨_, path, ?_⟩
  have sq := SmoothPaths.SmoothOnPiece.sweep_plot p q c h
  apply (parallel_pull sq (onLeft Topology.Prism.interval 1) path.plot
    (fun t => congrArg m (sweep_top p q t)) 0 1).mp
  refine Parallel.split (j := Topology.Prism.pair 1 0) (y := y) ?_
    ((parallel_pull sq (onRight 1 Topology.Prism.interval) (.const _) (fun t => congrArg m (sweep_1 p q t))
      0 1).mpr (const_parallel _ _ _ a.end_))
  refine Parallel.split ((parallel_pull sq (onRight 0 Topology.Prism.interval) (.const _)
    (fun t => congrArg m (sweep_0 p q t)) 1 0).mpr (const_parallel _ _ _ a.start)) ?_
  apply (parallel_pull sq (onLeft Topology.Prism.interval 0) (h.reindex (SmoothPaths.affineSegment p q))
    (fun t => congrArg m (sweep_bot p q t)) 0 1).mpr

  apply (parallel_pull h (SmoothPaths.affineSegment p q) _ (fun _ => rfl) 0 1).mp
  rw [SmoothPaths.affineSegment_zero, SmoothPaths.affineSegment_one]
  exact a

lemma Parallel.connected (a : Parallel h i j x y) : Connected x y := by
  refine SmoothPaths.chain (fun i j => ∀ {x y : FramedArrow A}, Parallel h i j x y →
      Connected x y) ?_ ?_ ?_ i j a
  · intro p q r ih ih' x y ax
    obtain ⟨z, l⟩ := exists_parallel h ax.start q
    exact (ih l).trans (ih' (l.symm.split ax))
  · intro p x y ax
    cases ax.eq (parallel_refl h p ax.start)
    exact .refl _
  · exact (SmoothPaths.smoothOnPiece h).mono fun _ c p q => segment h p q c

lemma exists_connected_arrow (x : FramedArrow A) (v : Framing) : ∃ g, Connected x ⟨v, g⟩ := by
  obtain ⟨f, c, l, r⟩ := reaches x.framing v
  obtain ⟨y, a⟩ := exists_parallel c.plot (i := 0) l.symm 1
  obtain ⟨g, rfl⟩ := exists_arrow (a.end_.trans r)
  exact ⟨g, _, c, a⟩

/-- Smooth-loop monodromy test, in the default chamber. -/
def TrivialMonodromy (A : OrdinaryTheory) : Prop :=
  ∀ {x y : FramedArrow A}, Connected x y → x.framing = standardFraming → y.framing =
    standardFraming → x = y

lemma TrivialMonodromy.every (H : TrivialMonodromy A) (a : Connected x y)
    (e : x.framing = y.framing) :
    x = y := by
  obtain ⟨f, c, l, r⟩ := reaches x.framing standardFraming
  obtain ⟨u, b⟩ := exists_parallel c.plot (i := 0) l.symm 1
  obtain ⟨v, d⟩ := exists_parallel c.plot (i := 0) (l.trans e).symm 1
  cases H (b.connected.symm.trans (a.trans d.connected)) (b.end_.trans r) (d.end_.trans r)
  exact b.symm.eq d.symm

def NonzeroGradeZero (x : FramedArrow A) := Morita.Homogeneous 0 x.arrow ∧ x.arrow ≠ 0

lemma push_nonzeroGradeZero (h : FramingPlot m) (i j : P) (g : crossingHom A (m i))
    (hg : NonzeroGradeZero ⟨_, g⟩) :
    NonzeroGradeZero ⟨_, FramedArrow.push h i j g⟩ := by
  let u :=
    A.transport.move (.weightZero A.labels (negativeTangle_plot h) i j)
      (.weightZero A.labels (positiveTangle_plot h) i j)
  exact ⟨u.map_degree hg.1, fun e => hg.2 ((bijective h i j).1 (e.trans (map_zero u).symm))⟩

lemma Connected.nonzeroGradeZero (a : Connected x y) (hx : NonzeroGradeZero x) :
    NonzeroGradeZero y := by
  obtain ⟨_, c, g, rfl, rfl⟩ := a
  exact push_nonzeroGradeZero c.plot 0 1 g hx

lemma injective (m : Framing) : Injective (mk (A := A) m) := by
  intro _ _ e
  cases e; rfl

/-- From frame invariance to a parallel family of nonzero arrows. -/
theorem exists_crossingArrow (H : TrivialMonodromy A) (x : FramedArrow A)
    (hx : NonzeroGradeZero x) :
    Nonempty (CrossingArrow A) := by
  choose u s using exists_connected_arrow x
  refine ⟨⟨u, fun m => ((s m).nonzeroGradeZero hx).1, fun m => ((s m).nonzeroGradeZero hx).2, ?_⟩⟩
  intro P m h i j
  have a : Parallel h i j ⟨_, u (m i)⟩ ⟨_, FramedArrow.push h i j (u (m i))⟩ :=
    ⟨_, rfl, rfl⟩
  exact injective _ (H.every (a.connected.symm.trans ((s _).symm.trans (s (m j)))) rfl)

end FramedArrow

end

end OAI.Geometry.Skein.WeightedTangle.Crossing

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG CylinderReparam SpatialAlgebra
  CylinderMovie DiskComposition

variable [IntervalOperations] {F : GlobalDiagram .bare} {s : IsLocal F} {A : OrdinaryTheory}
  (T : DenseEmbedding (bareTheory s) A)
variable (H : CompatibleWithStack s.cylinderAlgebra (west standardFraming) (east standardFraming))

section
variable {a b : Framing}
  {l : DiskComposition.Tangle (west a) (west a)} {r : DiskComposition.Tangle (east a) (east a)}
  {v : DiskComposition.Tangle (west a) (west b)} {w : DiskComposition.Tangle (east b) (east a)}

include H
private lemma framedArrow_eq (za : a = standardFraming) (zb : b = standardFraming)
    (hl : EquivalentFramings l v) (hr : EquivalentFramings r w)
    (j : ObjectPath (wrap l r (negativeTangle a)) (wrap v w (negativeTangle b)))
    (k : ObjectPath (wrap l r (positiveTangle a)) (wrap v w (positiveTangle b)))
    (hj : RestrictsFraming j) (hk : RestrictsFraming k) (zl : l = vertical _) (zr : r = vertical _)
    {f : s.cylinderAlgebra.Hom (negativeTangle a) (positiveTangle a)}
      {g : s.cylinderAlgebra.Hom (negativeTangle b) (positiveTangle b)}
    (e : s.cylinderAlgebra.trace k ⋄ whiskerHom s.cylinderAlgebra l r f =
        whiskerHom s.cylinderAlgebra v w g ⋄ s.cylinderAlgebra.trace j) :
    FramedArrow.mk a (T.map f) = FramedArrow.mk b (T.map g) := by
  subst a b
  rw [H.uniq hl hr j k hj hk zl zr e]

end

private lemma framing_invariant_under_stack {m : ℝ → Framing} (h : SmoothFramingPath m) (e : Offset)
    (he) :
    RestrictsFraming (pathOfUnitFamily (wide_wrap h.west_wide h.east_wide
          (h.underlyingCrossing_wide e he))) :=
  fun t _ => ((h.west_equivalentFramings t).stack (equivalentFramings_underlyingCrossing _ _ e
        he)).stack (h.east_equivalentFramings t)

include T H

lemma no_monodromy : FramedArrow.TrivialMonodromy A := by
  rintro _ _ ⟨m, h, f, rfl, rfl⟩ za zb
  obtain ⟨g, rfl⟩ := (T.embedding_bij (negativeTangle (m 0)) (positiveTangle (m 0))).surjective f
  refine Eq.trans ?_ (congrArg (FramedArrow.mk (m 1)) (T.move (negativeTangle_plot h.plot)
        (positiveTangle_plot h.plot) 0 1 g))
  exact framedArrow_eq T H za zb (h.west_equivalentFramings 1) (h.east_equivalentFramings 1) _ _
    (framing_invariant_under_stack h Crossing.minus minus_neg.ne) (framing_invariant_under_stack h plus plus_pos.ne')
    h.west_straight h.east_straight
    (trace_whiskerHom s h.west_wide h.east_wide (h.underlyingCrossing_wide Crossing.minus minus_neg.ne)
      (h.underlyingCrossing_wide plus plus_pos.ne') g)

theorem crossingArrow (O : A.CrossingTriangles) : Nonempty (CrossingArrow A) := by
  obtain ⟨_, ⟨u⟩⟩ := O.standardCrossing Crossing.minus plus minus_neg plus_pos
  exact FramedArrow.exists_crossingArrow (no_monodromy T H) ⟨standardFraming, u.negativeToPositive⟩
    ⟨u.degree_negativeToPositive, u.leadingClassF.ne⟩

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
