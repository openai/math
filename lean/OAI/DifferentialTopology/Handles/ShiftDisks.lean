module

public import OAI.DifferentialTopology.Handles.CrossingPaths

/-! Parallel displacement of the capped attaching circles in a collar pair. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HeightTranslation

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 {q : HeightTranslation} {z : X× ℂ}

lemma HeightChart.adapted_composition
  {u : X× ℂ → Y× ℂ} {w : Y× ℂ → complexTwoSpace}
  (a : q.HeightChart w (u z)) (c : ContinuousAt u z) (t : PreservesHeight u)
  (b : LocalDiffeoAt (w ∘ u) z) : q.HeightChart (w ∘ u) z := by
 refine ⟨b, ?_,?_⟩
 · filter_upwards[c.eventually a.height_eq] with p h using h.trans (t.height_eq _)
 filter_upwards[(continuous_fst.continuousAt.prodMk_nhds
   (c.comp continuous_snd.continuousAt)).eventually a.intertwinesTranslations] with p h
 rw[comp_apply, comp_apply, t.commutes]; exact h

end HeightTranslation

namespace TorusFactor
lemma continuousAt_chart (r : TorusFactor) {z} (h : z.1 ≠ 0) : ContinuousAt r.outletCoordinates z :=
 (show SmoothAt r.outletCoordinates z from by unfold outletCoordinates; fun_prop (disch := assumption)).continuousAt
end TorusFactor

namespace CollarPair
open _root_.OAI.DifferentialTopology.Handles.HeightTranslation
variable {V W C : Set complexTwoSpace} {a b : Collar V} {χ : thickenedTorus → complexTwoSpace} {δ r η θ : ℝ}

def outerStrip (r δ : ℝ) : Set thickenedTorus :=
    TorusFactor.second.radialCylinder '' cylinderOver (Icc r δ)
lemma outerCylinder_eq : outerCylinder χ r δ = χ '' outerStrip r δ := by rw[outerCylinder, outerStrip, image_comp]

lemma outerStrip_sub (i : 0<r) : outerStrip r δ ⊆ thickenedAxes δ :=
 (TorusFactor.second.radialCylinder_thickenedAxes.mono_left ((closedBand_subset_halfOpen i).trans halfOpenBand_subset_closed)).image_subset
lemma isCompact_outerStrip (r δ) : IsCompact (outerStrip r δ) := (compact_band _ _).image_of_continuousOn
 (continuousOn_of_forall_continuousAt fun _ _ => (TorusFactor.second.smoothAt_radialCylinder _).continuousAt)
lemma outerStrip_flat (x) (m : x ∈ outerStrip r δ) : x.2.im = 0 := by
 obtain ⟨_, _, rfl⟩ := m; simp

lemma adaptedCircle {q : HeightTranslation}
   (d : CollarPair a b χ δ)
   (j : r ≤ δ)
   (h :∀ x ∈ outerStrip r δ, q.HeightChart χ x) :
   q.AdaptedCircle b.boundary := by
 rintro _ ⟨v, rfl⟩

 have c := d.secondBoundary.compactOpenNhds (circleInPlane_attachingCircle v)
 refine ((h _ ⟨(v, δ), ⟨trivial, j, le_rfl⟩,
      (TorusFactor.second.chart_rescale_circle d.radius_lt v).symm⟩).adapted_composition (u := TorusFactor.second.outletCoordinates ∘ radialScaling (1-δ))
       ?_ ((show HeightTranslation.PreservesHeight (radialScaling (1-δ)) from ⟨fun _ => rfl, fun _ _ => rfl⟩).comp TorusFactor.second.preservesHeight)
       ((b.boundary.diffeoOn.localDiffeoAt _ (circleInPlane_attachingCircle v)).congrNear c.symm)).congrNear c
 refine (TorusFactor.second.continuousAt_chart ?_).comp (radialScaling _).continuous.continuousAt
 simp only[radialScaling_eq, circleInPlane]
 exact smul_ne_zero (sub_ne_zero.mpr d.radius_lt.ne') v.ne

/-- A height translation adapted to the pair of collars. -/
structure PairedExtensions (q : HeightTranslation) (χ : thickenedTorus → complexTwoSpace)
    (r δ : ℝ) : Prop where
 adapted :∀ x ∈ outerStrip r δ, q.HeightChart χ x
 translatesNear : q.TranslatesNear (outerCylinder χ r δ) (outerCylinder χ r δ)
lemma exists_pairedExtensions (d : CollarPair a b χ δ) (i : 0<r) :∃ q, PairedExtensions q χ r δ := by
 obtain ⟨q, h, z⟩ := exists_adapted_translation (d.chart.mono (outerStrip_sub i)) (isCompact_outerStrip r δ) outerStrip_flat
 exact ⟨q, h, by rwa[outerCylinder_eq]⟩

/-- Heights at which translation agrees with the normal coordinate shift on the outer strip. -/
def admissibleHeights (q : HeightTranslation) (χ : thickenedTorus → complexTwoSpace) (r δ : ℝ) :
    Set ℝ :=
 {η|∀ z ∈ outerStrip r δ, q.shift η (χ z) = χ (translateHeight η z)}

def twoSidedHeights (q : HeightTranslation) (χ : thickenedTorus → complexTwoSpace) (r δ : ℝ) :
    Set ℝ :=
 Ioc 0 r ∩ {η|∀ i : Bool, signedValue η i ∈ admissibleHeights q χ r δ}

variable {q : HeightTranslation}
lemma small_twoSidedHeights (s : PairedExtensions q χ r δ) (i : 0<r) :
    twoSidedHeights q χ r δ ∈ 𝓝[>] 0 := by
 have h : admissibleHeights q χ r δ ∈ 𝓝 0 := (isCompact_outerStrip r δ).eventually_uniform_on_compact fun x m => (s.adapted x m).intertwinesTranslations
 exact inter_mem (Ioc_mem_nhdsGT i) (nhdsWithin_le_nhds (by
    filter_upwards[h, (continuous_neg.tendsto' _ _ neg_zero).eventually h] with η y z i
    cases i; exact z; exact y))

def translatedSecond (η : ℝ) (z : unitCircle×ℝ) : thickenedTorus := ((1, z.1), toComplex (-z.2) η)
lemma lift_thickenedAxes (i : 0<r) (h : |η| ≤ δ) :
    MapsTo (translatedSecond η) (cylinderOver (Icc r δ)) (thickenedAxes δ) :=
 fun z m => ⟨Or.inl rfl, by
   have t := i.trans_le m.2.1
   change 0<z.2 at t
   simpa [translatedSecond, normalSquare, abs_of_pos t] using And.intro m.2.2 h⟩

lemma lift_translateHeight (η z) : translatedSecond η z = translateHeight η
    (TorusFactor.second.radialCylinder z) := by
 simp [translatedSecond, translateHeight, Complex.ext_iff]

namespace AdmissibleRadii
variable (p : AdmissibleRadii a b χ δ r W C)
lemma translate_secondSection {z} (h : η ∈ twoSidedHeights q χ r δ)
    (m : z ∈ cylinderOver (Icc r δ)) (i : Bool) :
      q.shift (signedValue η i) ((χ ∘ TorusFactor.second.radialCylinder) z) = χ (translatedSecond (signedValue η i) z) := by
 rw[lift_translateHeight]; exact h.2 i _ (mem_image_of_mem _ m)
include p
lemma offset_le (h : η ∈ twoSidedHeights q χ r δ) (i : Bool) : |signedValue η i| ≤ δ :=
  (abs_le.mpr (signedValue_ok h.1.1 h.1.2 i)).trans p.radius_le

lemma translated_boundaryCircle (h : η ∈ twoSidedHeights q χ r δ) (i : Bool) :
    q.shift (signedValue η i) ∘ outgoingCircle χ r = endCircle χ r η i := by
 ext v : 1
 change q.shift _ ((χ ∘ TorusFactor.second.radialCylinder) (v, r)) = χ (crossingParam r η (v, _))
 rw[translate_secondSection h (show (v, r) ∈ cylinderOver _ from ⟨trivial, le_rfl, p.radius_le⟩) i, shiftedEnds_end]
 rfl

lemma disjoint_translated_collar (h : η ∈ twoSidedHeights q χ r δ) (i : Bool) :
   Disjoint (q.shift (signedValue η i) '' outerCylinder χ r δ) b.support := by
 rw[p.secondCollar]
 apply disjoint_left.mpr
 rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩ ⟨w, l, t⟩

 rw[translate_secondSection h m i] at t
 have g : translatedSecond (signedValue η i) z = TorusFactor.second.radialCylinder w :=
   p.chart.injOn (lift_thickenedAxes p.positiveRadius (p.offset_le h i) m) (TorusFactor.second.radialCylinder_thickenedAxes (halfOpenBand_subset_closed l)) t.symm
 have e := congrArg (fun x : thickenedTorus => x.2.im) g
 cases i <;> simp [translatedSecond] at e <;> exact h.1.1.ne' e

lemma mem_translated_circle (h : η ∈ twoSidedHeights q χ r δ) (w : θ ∈ twoSidedHeights q χ r δ)
   (i : Bool) {x : complexTwoSpace}
   (m : x ∈ crossingBand χ r η)
   (n : x ∈ q.shift (signedValue θ i) '' outerCylinder χ r δ) :
   η = θ ∧ x ∈ range (q.shift (signedValue θ i) ∘ outgoingCircle χ r) := by
 obtain ⟨_, ⟨⟨v, t⟩, l, rfl⟩, rfl⟩ := n
 obtain ⟨z, m, y⟩ := m
 rw[translate_secondSection w l i] at y
 have g := p.chart.injOn (p.mapsTo_panel h.1.1 h.1.2 m) (lift_thickenedAxes p.positiveRadius (p.offset_le w i) l) y
 obtain ⟨k, u, _⟩ := arc_boundary_parameters h.1.1 h.1.2 w.1.1 m.2 l.2.1 _ (Prod.mk.inj g).2
 change t = r at u
 subst t
 exact ⟨k, v, rfl⟩

omit p
lemma disjointCopies {t : CollaredTower V}
   (p : AdmissibleRadii a t.collar χ δ r W C)
   (s : PairedExtensions q χ r δ)
   (u : TrivialBoundaryTransport V t.collar.boundary.circle) :
   t.DisjointCopies W a.interiorSupport (outerCylinder χ r δ) (thickenedImage χ r) (outgoingCircle χ r) q := by
 refine CollaredTower.disjointCopies_of_disjoint_translates (x := crossingCenter χ r) (L := crossingBand χ r)
    (small_twoSidedHeights s p.positiveRadius) (fun _ m => m.1.1)
    (fun η h => ?_)
    (fun _ h _ k => p.crossingBand_each h.1.1 h.1.2 k.1.1 k.1.2)
    (fun _ h => ⟨p.surjectiveDifferential h.1.1 h.1.2, square_subset h.1.1 h.1.2, p.crossingBand_disjoint_second h.1.1 h.1.2⟩)
    (fun η h i => Subset.antisymm (fun _ z => (p.mem_translated_circle h h i z.1 z.2).2) ?_)
    (fun _ h => p.disjoint_translated_collar h)
    (fun _ h _ k n i => disjoint_left.mpr fun _ x y => n (p.mem_translated_circle h k i x y).1)
 · simp_rw[p.translated_boundaryCircle h]
   exact p.meridianNeighborhood h.1.1 h.1.2 u
 rintro _ ⟨v, rfl⟩
 exact ⟨by rw[p.translated_boundaryCircle h]; exact ⟨_, ⟨trivial, parameter_mem_interval i⟩, rfl⟩,
    mem_image_of_mem _ ⟨(v, r), ⟨trivial, le_rfl, p.radius_le⟩, rfl⟩⟩
end AdmissibleRadii

lemma hasFiniteDisjointSupports {t : CollaredTower V} {d : t.TerminalFamily}
   (x : CollarPair a t.collar χ δ)
   (s : t.AdmissibleCaps d)
   (j : a.support ⊆ W)
   (o : IsOpen (V\W))
   (w :∃ K ⊆ V, IsCompact K ∧ W ⊆ a.support ∪ K)
   (f : Disjoint W (t.singletonFamily.cappedSupport d))
   (g : a.interiorSupport ⊆ regularLocus W)
   (c : AgreeNear a.interiorSupport a.interiorSupport W) :
   HasFiniteDisjointSupports V W (admissibleObstacles t W) a.interiorSupport := by
 obtain ⟨K, m, k, h⟩ := w
 obtain ⟨r, p⟩ := x.exists_admissibleRadii (k.union s.compact)
   (union_subset m (CollaredTower.cappedSupport_subset.trans s.terminals.support_subset_ambient))
   j (h.trans (union_subset_union_right _ subset_union_left)) o g
   (f.symm.mono_left <| t.collarAgreement.trans <| t.singletonFamily_w.symm ▸ subset_union_left)
 obtain ⟨q, y⟩ := p.exists_pairedExtensions p.positiveRadius
 have d_ : TrivialBoundaryTransport V t.collar.boundary.circle := (s.terminals.inlet_trivialBoundaryTransport ()).mono s.terminals.support_subset_ambient
 have l : t.CompactSupport d (outerCylinder χ r δ) (thickenedImage χ r) (outgoingCircle χ r) q :=
    ⟨p.isCompact_outerCylinder p.positiveRadius, p.outerCylinder_parametrizedDimension p.positiveRadius, p.outerCylinder_inessentialNeighborhood p.positiveRadius p.radius_le d_, p.outerCylinder_sub p.positiveRadius,
      p.boundary_homotopy p.positiveRadius p.radius_le, y.translatesNear, p.adaptedCircle p.radius_le y.adapted,
      p.closed_thickenedImage p.smallRadius.le,
      p.disjoint.mono_right subset_union_right, p.cover_thickenedImage p.positiveRadius⟩
 exact l.finiteDisjointSupports (p.disjointCopies y d_) s o f x.openDomain (h.trans (union_subset a.subset m))
    ⟨g, c⟩ a.connected

lemma pairedBoundaryData (x : CollarPair a b χ δ) : PairedBoundaryData a b := by
 refine ⟨x.openDomain, x.hasInessentialNeighborhoods,?_,?_⟩
 · intro t h d
   subst b
   exact x.flip.circleParam
 intro t h d s _
 subst b
 exact x.hasFiniteDisjointSupports s
end CollarPair

end DifferentialTopology.Handles

end

end

end OAI
