module

public import OAI.DifferentialTopology.Handles.SeamCrossing

/-! Pairs of attaching collars in a common torus chart. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev thickenedTorus := twoTorus × ℂ
def thickenedAxes (δ : ℝ) : Set thickenedTorus := axes ×ˢ normalSquare δ
def TorusFactor.radialCylinder (r : TorusFactor) (z : unitCircle×ℝ) : thickenedTorus :=
    (r.coordinateCircle z.1, (r.signedDistance z.2 : ℝ))

structure CollarPair {V : Set complexTwoSpace} (a b : Collar V)
    (χ : thickenedTorus → complexTwoSpace) (δ : ℝ) : Prop where
 openDomain : IsOpen V
 radius_pos : 0<δ
 radius_lt : δ<1
 chart : DiffeoOn χ (thickenedAxes δ)
 contained :∀ x ∈ thickenedAxes δ, χ x ∈ V ↔ x.2 ≠ 0
 firstCollar : a.support = (χ ∘ TorusFactor.first.radialCylinder) '' cylinderOver (Ioc 0 δ)
 secondCollar : b.support = (χ ∘ TorusFactor.second.radialCylinder) '' cylinderOver (Ioc 0 δ)
 firstBoundary : SameBoundaryGerm a.boundary.chart (χ ∘ TorusFactor.first.outletCoordinates ∘ radialScaling (1-δ))
 secondBoundary : SameBoundaryGerm b.boundary.chart (χ ∘ TorusFactor.second.outletCoordinates ∘ radialScaling (1-δ))

lemma isCompact_thickenedAxes (δ) : IsCompact (thickenedAxes δ) := isCompact_axes.prod (isCompact_normalSquare δ)
lemma thickenedAxes_mono {δ r : ℝ} (h : δ ≤ r) : thickenedAxes δ ⊆ thickenedAxes r :=
  fun _ x => ⟨x.1, x.2.1.trans h, x.2.2.trans h⟩
namespace TorusFactor
variable {r : TorusFactor} {δ : ℝ}
@[fun_prop] lemma smoothAt_radialCylinder (r : TorusFactor) (z) : SmoothAt r.radialCylinder z := by unfold radialCylinder; fun_prop
lemma radialCylinder_inj (r : TorusFactor) : Injective r.radialCylinder := fun _ _ e => Prod.ext
    (r.coordinateCircle_injective (Prod.mk.inj e).1) (r.injective_signedDistance (Complex.ofReal_injective (Prod.mk.inj e).2))

@[simp] lemma radialCylinder_a (z) : first.radialCylinder z = ((z.1, 1), (z.2 : ℂ)) := rfl
@[simp] lemma radialCylinder_b (z) : second.radialCylinder z = ((1, z.1), - (z.2 : ℂ)) := by simp [radialCylinder, signedDistance]
lemma radialCylinder_thickenedAxes (r : TorusFactor) : MapsTo r.radialCylinder
    (cylinderOver (Icc 0 δ)) (thickenedAxes δ) := by
 intro z h
 refine ⟨coordinateCircle_axes ..,?_⟩
 have d := h.2.1; have w := h.2.2
 cases r <;> simp [radialCylinder_a, radialCylinder_b, normalSquare] <;> exact ⟨abs_le.mpr ⟨by linarith, w⟩, by linarith⟩

lemma chart_rescale_circle (r : TorusFactor) (h : δ<1) (v) :
    r.outletCoordinates (radialScaling (1-δ) (circleInPlane v)) = r.radialCylinder (v, δ) := by
 have w : 0<1-δ := by linarith
 simp only[radialScaling_eq, circleInPlane, outletCoordinates, radialDirection_smul w, norm_smul, Real.norm_eq_abs, abs_of_pos w]
 simp [radialCylinder, coordinateCircle]
end TorusFactor

/-- Read the other factor first (including changing the side). -/
def swapTorusCollars (z : thickenedTorus) : thickenedTorus := (z.1.swap, toComplex (-z.2.re) z.2.im)
@[simp] lemma swap_involutive (z : thickenedTorus) : swapTorusCollars (swapTorusCollars z) = z := by simp [swapTorusCollars]
@[fun_prop] lemma smoothAt_swapTorusCollars (z) : SmoothAt swapTorusCollars z := by unfold swapTorusCollars Prod.swap; fun_prop
lemma thickenedAxes_swapTorusCollars (δ) : MapsTo swapTorusCollars (thickenedAxes δ)
    (thickenedAxes δ) := by
 intro z m
 refine ⟨m.1.symm, ?_⟩
 simpa [swapTorusCollars, normalSquare] using m.2

lemma swapTorusCollars_snd (z : thickenedTorus) :
    (swapTorusCollars z).2 = 0 ↔ z.2 = 0 := by simp [swapTorusCollars, Complex.ext_iff]
lemma swapTorusCollars_localDiffeoAt (z) : LocalDiffeoAt swapTorusCollars z :=
   (show InverseGerms swapTorusCollars swapTorusCollars z from
    ⟨⟨smoothAt_swapTorusCollars _, smoothAt_swapTorusCollars _, Eventually.of_forall swap_involutive⟩,
          Eventually.of_forall swap_involutive⟩).localDiffeoAt

namespace CollarPair
variable {V : Set complexTwoSpace} {a b : Collar V} {χ : thickenedTorus → complexTwoSpace} {δ : ℝ}
lemma flip (d : CollarPair a b χ δ) : CollarPair b a (χ ∘ swapTorusCollars) δ := by
 have e : swapTorusCollars ∘ TorusFactor.first.outletCoordinates = TorusFactor.second.outletCoordinates := by
   ext z : 1
   simp [TorusFactor.outletCoordinates, swapTorusCollars, TorusFactor.signedDistance]
 have f : swapTorusCollars ∘ TorusFactor.second.outletCoordinates = TorusFactor.first.outletCoordinates := by
   ext z : 1
   simp [TorusFactor.outletCoordinates, swapTorusCollars, TorusFactor.signedDistance]
 have i : swapTorusCollars ∘ TorusFactor.first.radialCylinder = TorusFactor.second.radialCylinder := by
   ext z : 1
   simp[swapTorusCollars]
 have j : swapTorusCollars ∘ TorusFactor.second.radialCylinder = TorusFactor.first.radialCylinder := by
   ext z : 1
   simp[swapTorusCollars]

 have s : DiffeoOn swapTorusCollars (thickenedAxes δ) := ⟨fun _ _ => swapTorusCollars_localDiffeoAt _, (show LeftInverse
    swapTorusCollars swapTorusCollars from swap_involutive).injective.injOn⟩
 refine ⟨d.openDomain, d.radius_pos, d.radius_lt, s.join d.chart (thickenedAxes_swapTorusCollars δ),
    fun x h => (d.contained _ (thickenedAxes_swapTorusCollars _ h)).trans (swapTorusCollars_snd x).not,
    by rw[comp_assoc, i, d.secondCollar], by rw[comp_assoc, j, d.firstCollar],?_,?_⟩
 · rw[←comp_assoc, comp_assoc χ swapTorusCollars, e, comp_assoc]; exact d.secondBoundary
 rw [←comp_assoc, comp_assoc χ swapTorusCollars, f, comp_assoc]; exact d.firstBoundary

variable (d : CollarPair a b χ δ)
include d
lemma first_boundaryCircle : a.boundary.circle = circleAtHeight
    (χ ∘ TorusFactor.first.radialCylinder) δ := by
 rw[FramedCircle.circle, d.firstBoundary.circleParam_eq]
 exact funext fun v => congr_arg χ (TorusFactor.first.chart_rescale_circle d.radius_lt v)
lemma second_boundaryCircle : b.boundary.circle = circleAtHeight
    (χ ∘ TorusFactor.second.radialCylinder) δ := by
 rw[FramedCircle.circle, d.secondBoundary.circleParam_eq]
 exact funext fun v => congr_arg χ (TorusFactor.second.chart_rescale_circle d.radius_lt v)

lemma continuousOn_section (r : TorusFactor) : ContinuousOn (χ ∘ r.radialCylinder)
    (cylinderOver (Icc 0 δ)) :=
 d.chart.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (r.smoothAt_radialCylinder _).continuousAt) (r.radialCylinder_thickenedAxes)
lemma injOn_section (r : TorusFactor) : InjOn (χ ∘ r.radialCylinder) (cylinderOver (Icc 0 δ)) :=
    d.chart.injOn.comp r.radialCylinder_inj.injOn r.radialCylinder_thickenedAxes
lemma section_mapsTo (r : TorusFactor) : MapsTo (χ ∘ r.radialCylinder)
    (cylinderOver (Ioc 0 δ)) V := by
 intro z m
 exact (d.contained _ (r.radialCylinder_thickenedAxes (δ := δ) ⟨m.1, m.2.1.le, m.2.2⟩)).mpr (by cases r <;> simp [m.2.1.ne'])

lemma first_openCollar : a.interiorSupport =
    (χ ∘ TorusFactor.first.radialCylinder) '' cylinderOver (Ioo 0 δ) := by
 rw[Collar.interiorSupport, d.firstCollar, FramedCircle.image_eq_range_circle, d.first_boundaryCircle]
 ext y
 constructor
 · rintro ⟨⟨⟨x, t⟩, m, rfl⟩, n⟩
   refine ⟨_, ⟨trivial, m.2.1, lt_of_le_of_ne m.2.2 ?_⟩, rfl⟩
   intro h
   exact n ⟨x, (show δ = t from h.symm) ▸ rfl⟩
 rintro ⟨⟨x, t⟩, m, rfl⟩
 exact ⟨⟨_, ⟨trivial, m.2.1, m.2.2.le⟩, rfl⟩, fun ⟨v, e⟩ =>
   m.2.2.ne <| Prod.mk.inj (d.injOn_section _ (show (x, t) ∈ cylinderOver _ from
    ⟨trivial, m.2.1.le, m.2.2.le⟩) (show (v, δ) ∈ cylinderOver _ from
      ⟨trivial, d.radius_pos.le, le_refl δ⟩) e.symm)|>.2⟩

lemma hasInessentialNeighborhoods (h : TrivialBoundaryTransport V a.boundary.circle) :
    HasInessentialNeighborhoods V a.support := by
 rw[d.first_boundaryCircle] at h
 rw[d.firstCollar]
 exact halfOpenBand_hasInessentialNeighborhoods d.radius_pos.le d.openDomain (d.injOn_section _) (d.continuousOn_section _) (d.section_mapsTo _) h

/-- The second collar truncated at the given radius. -/
def outerCylinder (χ : thickenedTorus → complexTwoSpace) (r δ : ℝ) : Set complexTwoSpace :=
 (χ ∘ TorusFactor.second.radialCylinder) '' cylinderOver (Icc r δ)
def outgoingCircle (χ : thickenedTorus → complexTwoSpace) (r : ℝ) : circleMap :=
    circleAtHeight (χ ∘ TorusFactor.second.radialCylinder) r
/-- Closed cuff region. -/
def thickenedImage (χ : thickenedTorus → complexTwoSpace) (r : ℝ) : Set complexTwoSpace :=
    χ '' thickenedAxes (2*r)

variable {r : ℝ} (i : 0<r) (j : r ≤ δ)

omit d in lemma closedBand_subset_halfOpen {r δ : ℝ} (i : 0<r) : cylinderOver (Icc r δ) ⊆ cylinderOver (Ioc 0 δ) :=
 prod_mono Subset.rfl (Icc_subset_Ioc_left i)
omit d in lemma halfOpenBand_subset_closed {δ : ℝ} : cylinderOver (Ioc 0 δ) ⊆ cylinderOver (Icc 0 δ) :=
 prod_mono Subset.rfl Ioc_subset_Icc_self

include i
lemma outerCylinder_sub : outerCylinder χ r δ ⊆ b.support := by
 rw[d.secondCollar]
 exact image_mono (closedBand_subset_halfOpen i)
lemma isCompact_outerCylinder : IsCompact (outerCylinder χ r δ) := (compact_band _ _).image_of_continuousOn
 ((d.continuousOn_section _).mono ((closedBand_subset_halfOpen i).trans halfOpenBand_subset_closed))
include j
lemma boundary_homotopy : HomotopicOn (outgoingCircle χ r) b.boundary.circle univ
    (outerCylinder χ r δ) := by
 rw[d.second_boundaryCircle]
 exact follow_cylinderOver (left_mem_Icc.mpr j) (right_mem_Icc.mpr j)
     ((d.continuousOn_section _).mono ((closedBand_subset_halfOpen i).trans halfOpenBand_subset_closed))

lemma outerCylinder_inessentialNeighborhood (h : TrivialBoundaryTransport V b.boundary.circle) :
    HasInessentialNeighborhood V (outerCylinder χ r δ) :=
 band_inessentialNeighborhood d.openDomain (right_mem_Icc.mpr j)
   ((d.injOn_section _).mono ((closedBand_subset_halfOpen i).trans halfOpenBand_subset_closed)) ((d.continuousOn_section _).mono ((closedBand_subset_halfOpen i).trans halfOpenBand_subset_closed))
   ((d.section_mapsTo _).mono_left (closedBand_subset_halfOpen i)) (d.second_boundaryCircle ▸ h)
omit j
lemma outerCylinder_parametrizedDimension : CountablyParametrized 2 (outerCylinder χ r δ) :=
    cylinderOver_parametrizedDimension fun _ m => (TorusFactor.second.smoothAt_radialCylinder _).thenComp (d.chart.localDiffeoAt _
     (TorusFactor.second.radialCylinder_thickenedAxes (halfOpenBand_subset_closed (closedBand_subset_halfOpen i m)))).smoothAt

lemma cover_thickenedImage : b.support ⊆ outerCylinder χ r δ ∪ thickenedImage χ r := by
 rw[d.secondCollar]
 rintro _ ⟨z, m, rfl⟩
 by_cases h : r ≤ z.2
 · exact Or.inl ⟨_, ⟨trivial, h, m.2.2⟩, rfl⟩
 exact Or.inr (mem_image_of_mem _ <| TorusFactor.second.radialCylinder_thickenedAxes (by
   refine ⟨trivial, m.2.1.le,?_⟩
   linarith))
omit i
lemma closed_thickenedImage (m : 2*r ≤ δ) :
    IsClosed (thickenedImage χ r) :=
   ((isCompact_thickenedAxes _).image_of_continuousOn (d.chart.cont.mono (thickenedAxes_mono m))).isClosed
lemma free_thickenedImage {C : Set complexTwoSpace} (k : IsCompact C) (c : C ⊆ V) :
   ∀ᶠ r in 𝓝 (0:ℝ),Disjoint (thickenedImage χ r) C :=by
 have y:∀ᶠr in 𝓝 (0:ℝ),∀x∈thickenedAxes r, χ x∉C:= eventually_on_product isCompact_axes ?_

 · filter_upwards[(tendsto_id.const_mul 2).eventually (show ∀ᶠr in 𝓝 (2*(0:ℝ)), _ from
         (mul_zero (2 : ℝ)).symm ▸ y)] with r n
   exact disjoint_left.mpr <| by rintro _ ⟨_, b, rfl⟩; exact n _ b
 intro x m
 have t : (x, (0 : ℂ)) ∈ thickenedAxes δ := ⟨m, by simp [normalSquare, d.radius_pos.le]⟩
 exact (d.chart.localDiffeoAt _ t).smoothAt.continuousAt.eventually (show ∀ᶠz in 𝓝 (χ (x,0)),z∉C from
    k.isClosed.isOpen_compl.mem_nhds fun h => ((d.contained _ t).mp (c h)) rfl)

/-- Radii for thickening the first collar away from the second. -/
structure AdmissibleRadii (a b : Collar V) (χ : thickenedTorus → complexTwoSpace)
  (δ r : ℝ) (W C : Set complexTwoSpace) : Prop extends CollarPair a b χ δ where
 positiveRadius : 0<r
 smallRadius : 2*r<δ
 containsCollar : a.support ⊆ W
 subset_support_union : W ⊆ a.support ∪ C
 openExterior : IsOpen (V\W)
 regularInterior : a.interiorSupport ⊆ regularLocus W
 avoidsSecond : Disjoint b.support W
 compactObstacle : IsCompact C
 disjoint : Disjoint (thickenedImage χ r) C

lemma exists_admissibleRadii {W C : Set complexTwoSpace} (k : IsCompact C) (c : C ⊆ V)
   (u : a.support ⊆ W) (v : W ⊆ a.support ∪ C) (o : IsOpen (V\W)) (h : a.interiorSupport ⊆ regularLocus W)
   (y : Disjoint b.support W) :
  ∃ r, AdmissibleRadii a b χ δ r W C := by

 obtain ⟨r, i, w, p⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually ((d.free_thickenedImage k c).and
     (eventually_lt_nhds (half_pos d.radius_pos)))).exists
 exact ⟨r, d, i, by linarith, u, v, o, h, y, k, w⟩

omit d in lemma AdmissibleRadii.radius_le {C W : Set complexTwoSpace} (p : AdmissibleRadii a b χ δ r W C) : r ≤ δ :=
  have := p.positiveRadius
  have := p.smallRadius
  by linarith

end CollarPair

end DifferentialTopology.Handles

end

end

end OAI
