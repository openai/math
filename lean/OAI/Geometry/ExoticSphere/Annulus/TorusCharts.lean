import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.Decomposition.SlotFramings
import OAI.Geometry.ExoticSphere.Detection.SlotWindows
import OAI.Geometry.ExoticSphere.Excision.BoundaryComparison
import OAI.Geometry.Skein.EnhancedSewing.ClosedFilms
import OAI.Topology.LinearSuspension

/-!
Place a thickened torus in each slot and compute the pullback of the two framed sheets.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

namespace Annulus.TorusCharts

open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Manifold.Gluing Manifold.Cutting
open Skein
open Incidence

open Decomposition Skein.TangleCategory Skein.EnhancedSewing Detection.Cutting AnnularWords
open Skein.FramedFamily
open Skein.Retiming

lemma cylinder_w : Topology.IsClosedEmbedding heightSplitting.slotInclusion :=
  HeightCuts.separatorCut.gluing.pushout.closed_right

lemma cylinder_f : Topology.IsClosedEmbedding heightSplitting.seamInclusion :=
  HeightCuts.separatorCut.gluing.pushout.closed_left

abbrev closeCoordinate (w : Band) : ClosedBand := ⟨w.val, w.prop.1.le, w.prop.2.le⟩

lemma slot_inj (s : Slot) {x y : Angles} {v w : ClosedBand}
    (h : Seams.decomposition.inSlot s x v = Seams.decomposition.inSlot s y w) :
    x = y ∧ v = w :=
  Prod.mk.inj (congrArg Prod.snd (Seams.decomposition.slot.union.injective
    (a₁ := (s, x, v)) (a₂ := (s, y, w)) (cylinder_w.injective h)))

def site (M : Models) (s : Slot) :
    Manifold.Collars.OrientedEmbedding M.torus.cylinder.inside heightSplitting.Y where
  f p := Seams.decomposition.inSlot s p.1 (closeCoordinate p.2)
  inj := by
    intro p q h
    obtain ⟨a, b⟩ := slot_inj s h
    exact Prod.ext a (Subtype.ext (congrArg (fun x : ClosedBand => x.val) b))
  preservesOrientation := by
    have e :
        (fun p : M.torus.cylinder.inside.X => Seams.decomposition.inSlot s p.1
            (closeCoordinate p.2))
        = (heightSplitting.slotInclusion ∘ heightSplitting.slotBody.manifold.inner.f) ∘ (Seams.slot s).inside :=
      funext fun p => congrArg heightSplitting.slotInclusion ((Seams.slot s).formula p).symm
    have h := ((Seams.positive_slot s).comp Seams.slotFace_positive).negL
    rw [e, Manifold.Collars.cylinder_orientation, M.torus_dir',
        Manifold.Orientation.rightFirst_neg_left, ←Manifold.Orientation.withBand_eq]
    exact h

abbrev cylinderChart := cylinderEmbedding heightSplitting Fixed.zero Fixed.late

abbrev cylinderArrow (a : SeamTori.TorusFactor) :
    PhasedFilm Khovanov.SignedOperations.ballOperations (s := heightSplitting.positiveBoundary)
      EnhancedSewing.emptyTangle emptyTangle :=
  (Excision.BoundaryComparison.ordinaryComparison.traceMovie a).movie

abbrev cylinder := heightSplitting.positiveBoundary.movieDomain.toOpenManifold

abbrev framedSection := Excision.BoundaryComparison.ambientAtlas closedStage

abbrev frameField (a : SeamTori.TorusFactor) : Frame framedSection := (traceCylinder a).rep.frame

lemma cylinderChart_inj : Injective cylinderChart :=
  (Excision.BoundaryComparison.forwardChart (traceCylinder (.seam 0))).chart.inj

lemma cylinderChart_here (x) : LocalDiffeoAt TorusCharts.cylinder framedSection cylinderChart x :=
  (Excision.BoundaryComparison.forwardChart (traceCylinder (.seam 0))).chart.localDiffeo x

variable (a : SeamTori.TorusFactor)

lemma carries_cylinderArrow :
    RepresentsFilling cylinderChart (traceCylinder a) (cylinderArrow a).toPhasedDiagram :=
  (Excision.BoundaryComparison.ordinaryComparison.realizesCylinder ..).represents (traceCylinder a)

lemma w_cylinderArrow :
    (cylinderArrow a).diagram.w = pullFrame TorusCharts.cylinder cylinderChart (frameField a) :=
  funext (carries_cylinderArrow a).1

lemma plain : (cylinderArrow a).diagram.list = [] := by
  have h := (carries_cylinderArrow a).2.2
  rw [calibratedTori.noInputs] at h
  exact List.length_eq_zero_iff.mp h.length_eq.symm

lemma phase_far (y) (h : y ∉ Seams.decomposition.patch a) (t : OpenUnit) :
    (cylinderArrow a).phase (y, t) = 1 := by
  rw [(carries_cylinderArrow a).2.1]
  exact calibratedTori.phase_off_patch a y h _ (by
    change 0 + t.val * (1/2 - 0) ∈ Icc (0 : ℝ) (1/2)
    constructor <;> linarith [t.prop.1, t.prop.2])

abbrev height (b : Bool) : Band := if b then ⟨1/2, by norm_num⟩ else ⟨-(1/2), by norm_num⟩

abbrev half : OpenUnit := ⟨1/2, by norm_num⟩

abbrev sheetPoint (d : SlotEnd) (z : Angles) :=
  Seams.decomposition.inSlot d.slot z (closeCoordinate (height d.high))

lemma center (d : SlotEnd) : d.outwardHeight 0 = closeCoordinate (height d.high) := by
  apply Subtype.ext
  unfold SlotEnd.outwardHeight
  cases d.high <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero] <;>
    rw [Manifold.Collars.intervalOrZero, dite_eq_left (by constructor <;> norm_num)] <;> rfl

lemma through (d : SlotEnd) (z : Angles) :
    cylinderChart (sheetPoint d z, half) = Seams.decomposition.normalMap d z 0 := by
  change closedStage.collar (0 + 1/2 * (1/2 - 0), sheetPoint d z) =
    closedStage.collar (1/4 + 0, Seams.decomposition.inSlot d.slot z (d.outwardHeight 0))
  rw [center]
  exact congrArg closedStage.collar (Prod.ext (by dsimp; norm_num) rfl)

lemma sheet (y) (t) :
    (y, t) ∈ Skein.TangleCategory.support (cylinderArrow a).diagram.w ↔
    t = half ∧ ∃ d ∈ slotEnds a, ∃ z, sheetPoint d z = y := by
  rw [w_cylinderArrow, (cylinderChart_here _).supp_iff]
  change (traceCylinder a).rep.sheet.frame _ ≠ 0 ↔ _
  rw [(traceCylinder a).rep.sheet.frame_ne, calibratedTori.support_eq]
  constructor
  · rintro ⟨d, h, z, e⟩
    obtain ⟨g, k⟩ := Prod.mk.inj (cylinderChart_inj ((through d z).trans e))
    exact ⟨k.symm, d, h, z, g⟩
  rintro ⟨rfl, d, h, z, rfl⟩
  exact ⟨d, h, z, (through d z).symm⟩

lemma in_patch (d : SlotEnd) (h : d ∈ slotEnds a) (z : Angles) :
    sheetPoint d z ∈ Seams.decomposition.patch a := by
  cases a with
  | slot s =>
    obtain rfl : d.slot = s := h
    refine ⟨z, closeCoordinate (height d.high), ?_, rfl⟩
    change |(height d.high).val| ≤ _
    cases d.high <;> norm_num [height]
  | seam i =>
    exact Or.inr ⟨d, h, z, 0, ⟨by norm_num, by norm_num⟩, by rw [center]⟩

lemma far (y) (h : y ∉ Seams.decomposition.patch a) (t : OpenUnit) :
    (cylinderArrow a).diagram.w (y, t) = 0 ∧ (cylinderArrow a).phase (y, t) = 1 := by
  refine ⟨?_, phase_far a y h t⟩
  by_contra ne
  obtain ⟨_, d, f, z, rfl⟩ := (sheet a y t).mp ne
  exact h (in_patch a d f z)

lemma slot_cont (s : Slot) :
    Continuous (fun p : Angles × ClosedBand => Seams.decomposition.inSlot s p.1 p.2) :=
  cylinder_w.continuous.comp (Seams.decomposition.slot.component s).continuous

abbrev trim := Icc (-(1/2) : ℝ) (1/4)

lemma inc_cont (d : SlotEnd) :
    Continuous (fun t : trim => d.outwardHeight t.val) := by
  let f (t : trim) := if d.high then 1/2 - t.val else -(1/2) + t.val
  have mem (t : trim) : f t ∈ ClosedBand := by
    unfold f
    split <;> constructor <;> linarith [t.prop.1, t.prop.2]
  have c : Continuous f := by
    unfold f
    cases d.high
    · exact continuous_const.add continuous_subtype_val
    exact continuous_const.sub continuous_subtype_val
  refine (c.subtype_mk mem).congr (fun t => ?_)
  exact (dite_eq_left (mem t)).symm

lemma patch_compact : IsCompact (Seams.decomposition.patch a) := by
  cases a with
  | slot s =>
    let f (p : Angles × ClosedBand) := Seams.decomposition.inSlot s p.1 p.2
    let U := {p : Angles × ClosedBand | |p.2.val| ≤ 3/4}
    have e : Seams.decomposition.patch (.slot s) = f '' U :=
      Set.ext (fun _ => ⟨fun ⟨z, h, w, r⟩ => ⟨(z, h), w, r⟩,
        fun ⟨p, w, r⟩ => ⟨p.1, p.2, w, r⟩⟩)
    rw [e]
    exact (isClosed_le (continuous_subtype_val.comp continuous_snd).abs
        continuous_const).isCompact.image
      (slot_cont s)
  | seam i =>
    let f (d : SlotEnd) (p : Angles × trim) :=
      Seams.decomposition.inSlot d.slot p.1 (d.outwardHeight p.2.val)
    let : Finite SlotEnd :=
      Finite.of_surjective (fun p : Slot × Bool => (⟨p.1, p.2⟩ : SlotEnd))
        (fun d => ⟨(d.slot, d.high), rfl⟩)
    unfold SeamDecomposition.patch
    apply IsCompact.union
    · let := (Seams.decomposition.cut.part i).cell.compact
      exact isCompact_range (cylinder_f.continuous.comp (Seams.decomposition.cut.incl i).continuous)
    suffices IsCompact (⋃ d : {d : SlotEnd // d.seam = i}, range (f d.val)) by
      refine Eq.mpr (congrArg IsCompact ?_) this
      ext y
      rw [mem_iUnion]
      exact ⟨fun ⟨dd, h, z, t, k, e⟩ => ⟨⟨dd, h⟩, (z, ⟨t, k⟩), e⟩,
             fun ⟨dd, p, e⟩ => ⟨dd.val, dd.prop, p.1, p.2.val, p.2.prop, e⟩⟩
    apply isCompact_iUnion
    intro d
    apply isCompact_range
    let g : Angles × trim → Angles × ClosedBand := fun p => (p.1, d.val.outwardHeight p.2.val)
    have hg : Continuous g := continuous_fst.prodMk ((inc_cont d.val).comp continuous_snd)
    change Continuous ((fun p : Angles × ClosedBand => Seams.decomposition.inSlot d.val.slot p.1
          p.2) ∘ g)
    exact (slot_cont d.val.slot).comp hg

theorem captured {N : Manifold.Collars.CollaredPiece 2}
    (e : Manifold.Collars.OrientedEmbedding N.inside heightSplitting.Y)
    (cover : Seams.decomposition.patch a ⊆ range e.f) :
    (cylinderArrow a).SupportedIn (M := N) e :=
  ⟨plain a, Seams.decomposition.patch a, patch_compact a, cover, far a⟩

abbrev chartDomain := (Manifold.TorusGluing.smoothTorus.prod openBand).prod openUnitInterval

abbrev time (x : chartDomain.X) : ℝ := x.2.val

abbrev transverse (x : chartDomain.X) : ℝ := x.1.2.val

def sign (b : Bool) : ℝ := if b then -1 else 1

open Manifold.SupportedIsotopy in
def offset (b : Bool) (x : chartDomain.X) :=
  axes.symm ((1/2 : ℝ) * (time x - half.val), sign b * (transverse x - (height b).val))

lemma shift (d : SlotEnd) (x : chartDomain.X) :
    d.outwardHeight (sign d.high * (transverse x - (height d.high).val)) =
      closeCoordinate x.1.2 := by
  have hw : transverse x ∈ ClosedBand := (closeCoordinate x.1.2).prop
  unfold SlotEnd.outwardHeight
  cases d.high
  · change Manifold.Collars.intervalOrZero (-(1/2) + 1 * (transverse x - -(1/2))) = _
    rw [one_mul, add_sub_cancel, Manifold.Collars.intervalOrZero, dite_eq_left hw]
  change Manifold.Collars.intervalOrZero (1/2 - -1 * (transverse x - 1/2)) = _
  rw [neg_one_mul, sub_neg_eq_add, add_sub_cancel, Manifold.Collars.intervalOrZero, dite_eq_left hw]

lemma expose (M : Models) (d : SlotEnd) (x : chartDomain.X) :
    (cylinderChart ∘ Prod.map (site M d.slot).f id) x =
    Seams.decomposition.normalMap d x.1.1 (offset d.high x) := by

  change closedStage.collar (0 + time x * (1/2 - 0), Seams.decomposition.inSlot d.slot x.1.1
      (closeCoordinate x.1.2)) = _
  rw [SeamDecomposition.normalMap, offset, Manifold.SupportedIsotopy.axes_symm_zero, Manifold.SupportedIsotopy.axes_symm_one, TorusCharts.shift]
  exact congrArg closedStage.collar (Prod.ext (by dsimp [half]; ring) rfl)

abbrev dTime : ModelSpace chartDomain →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (ModelSpace (Manifold.TorusGluing.smoothTorus.prod openBand)) ℝ

abbrev dTransverse : ModelSpace chartDomain →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (ModelSpace Manifold.TorusGluing.smoothTorus) ℝ).comp
    (ContinuousLinearMap.fst ℝ (ModelSpace (Manifold.TorusGluing.smoothTorus.prod openBand)) ℝ)

lemma differential {k l : ℕ} {A : OpenManifold k} {B : OpenManifold l} {f : A.X → B.X}
    {x : A.X} {L : ModelSpace A →L[ℝ] ModelSpace B}
    (hf : SmoothAt A B f x) (df : derivAt A B f x = L) :
    HasMFDerivAt A.atlas.I B.atlas.I f x L :=
  df ▸ hf.diff.hasMFDerivAt

lemma differential_time (x) : HasMFDerivAt chartDomain.atlas.I 𝓘(ℝ, ℝ) time x dTime := by
  have h : LocalDiffeoAt openUnitInterval Manifold.Orientation.realLine Subtype.val x.2 :=
    Manifold.Orientation.positive_pos_val.regular x.2
  exact (differential h.smoothAt (Orientation.mfderiv_pos x.2)).comp x
    (differential (A := chartDomain) smoothAt_snd d_snd)

lemma differential_transverse (x) :
    HasMFDerivAt chartDomain.atlas.I 𝓘(ℝ, ℝ) transverse x dTransverse := by
  have h : LocalDiffeoAt openBand Manifold.Orientation.realLine Subtype.val x.1.2 :=
    Manifold.Orientation.positive_band_val.regular x.1.2
  have res := (differential h.smoothAt (Orientation.mfderiv_band x.1.2)).comp x
    ((differential (A := Manifold.TorusGluing.smoothTorus.prod openBand) smoothAt_snd d_snd).comp x
      (differential (A := chartDomain) smoothAt_fst d_fst))
  exact res

lemma differential_sub {f : chartDomain.X → ℝ} {x} {L : ModelSpace chartDomain →L[ℝ] ℝ}
    (h : HasMFDerivAt chartDomain.atlas.I 𝓘(ℝ, ℝ) f x L) (y : ℝ) :
    HasMFDerivAt chartDomain.atlas.I 𝓘(ℝ, ℝ) (f - fun _ => y) x L := by
  have h' := h.sub (hasMFDerivAt_const _ (I' := 𝓘(ℝ, ℝ)) (c := y))
  rwa [sub_zero] at h'

def axesOut (b : Bool) :=
  ((1/2 : ℝ) • dTime).prod ((sign b) • dTransverse)

open Manifold.SupportedIsotopy (axes)

lemma differentialOffset (b x) :
    HasMFDerivAt chartDomain.atlas.I (𝓡 2) (offset b) x
      (axes.symm.toContinuousLinearMap.comp (axesOut b)) := by
  have h : HasMFDerivAt chartDomain.atlas.I (𝓘(ℝ, ℝ × ℝ))
      (fun x => ((1/2 : ℝ) * (time x - half.val), sign b * (transverse x - (height b).val))) x
      (axesOut b) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((differential_sub (differential_time x) half.val).const_smul (1/2)).prodMk
      ((differential_sub (differential_transverse x) (height b).val).const_smul (sign b))
  exact axes.symm.hasFDerivAt.hasMFDerivAt.comp x h

theorem frame (M : Models) (d : SlotEnd) (h : d ∈ slotEnds a)
    (z : Angles) (v : ModelSpace chartDomain) :
    axes (pullFrame chartDomain (Prod.map (site M d.slot).f id)
      (B := TorusCharts.cylinder) (cylinderArrow a).diagram.w ((z, height d.high), half) v) =
    ((1/2 : ℝ) * id (α := ℝ) v.2, sign d.high * id (α := ℝ) v.1.2) := by
  let j := Prod.map (site M d.slot).f (id : OpenUnit → OpenUnit)
  let x : chartDomain.X := ((z, height d.high), half)
  have sj : LocalDiffeoAt chartDomain TorusCharts.cylinder j x :=
    ((site M d.slot).preservesOrientation.regular.prod openUnitInterval.atlas.id_local) x
  have sd := (cylinderChart_here (j x)).smoothAt.comp sj.smoothAt
  have zero : offset d.high x = 0 := by
    unfold offset
    rw [show time x = half.val from rfl, show transverse x = (height d.high).val from rfl,
      sub_self, sub_self, mul_zero, mul_zero]
    exact axes.symm.map_zero
  have ho := differentialOffset d.high x
  have jet := Calibration.frame a h _ sd.diff ho.mdifferentiableAt zero
    (fun x => x.1.1) (Eventually.of_forall (expose M d)) v
  rw [ho.mfderiv] at jet
  rw [w_cylinderArrow, sj.smoothAt.pullFrame_comp (cylinderChart_here (j x)).smoothAt]
  have e :
      pullFrame chartDomain (cylinderChart ∘ j) (frameField a) x v = axes.symm (axesOut d.high v) :=
        jet
  rw [e, axes.apply_symm_apply]
  rfl

variable (M : Models) (s : Slot)

lemma cover :
    Seams.decomposition.patch (.slot s) ⊆ range (site M s).f := by
  rintro y ⟨z, v, h, rfl⟩
  have a : v.val ∈ Band := abs_lt.mp (h.trans_lt (by norm_num))
  exact ⟨(z, ⟨v.val, a⟩), rfl⟩

theorem placed :
    (cylinderArrow (.slot s)).SupportedIn (M := M.torus.cylinder) (site M s) :=
  captured _ _ (cover _ _)

lemma twin_sheet (z) (w) (t) :
    ((z, w), t) ∈ Skein.TangleCategory.support (placed M s).pull.diagram.w ↔
    t = half ∧ (w = height false ∨ w = height true) := by
  rw [(placed M s).pull_supp, sheet]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨⟨s', b⟩, p, u, h⟩
    obtain rfl : s' = s := p
    have eq : (u, height b) = (z, w) :=
      (site M s').inj h
    cases congrArg Prod.snd eq
    cases b
    · left; rfl
    right; rfl
  rintro (rfl | rfl)
  · exact ⟨⟨s, false⟩, rfl, z, rfl⟩
  exact ⟨⟨s, true⟩, rfl, z, rfl⟩

lemma twin : OppositeSheets (M := M) (placed M s).pull := by
  refine ⟨rfl, height false, height true, ?_, half, ?_, 1/2, 1,
    by norm_num, zero_lt_one, ?_, ?_⟩
  · change -(1/2 : ℝ) < 1/2
    norm_num
  · exact Set.ext (fun x => twin_sheet M s x.1.1 x.1.2 x.2)
  · intro z v
    have f := frame (.slot s) M ⟨s, false⟩ rfl z v
    exact ⟨congrArg Prod.fst f, congrArg Prod.snd f⟩
  · intro z v
    have f := frame (.slot s) M ⟨s, true⟩ rfl z v
    exact ⟨congrArg Prod.fst f, congrArg Prod.snd f⟩

def charts : Detection.SlotWindows M Seams.decomposition Excision.boundaryLabels where
  site := site M
  placement_eq _ _ _ := rfl
  exists_movie j := ⟨(placed M j).pull, twin M j, (placed M j).mapsTo⟩

end Annulus.TorusCharts

end

end OAI.Geometry.ExoticSphere
