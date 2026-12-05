module

public import OAI.DifferentialTopology.Handles.PairedCollars

/-! Paths and transverse squares across a pair of attaching collars. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace CollarPair

def crossingAnnulus (χ : thickenedTorus → complexTwoSpace) (r η : ℝ) :
    unitCircle×ℝ → complexTwoSpace := χ ∘ crossingParam r η
def crossingBand (χ : thickenedTorus → complexTwoSpace) (r η : ℝ) : Set complexTwoSpace :=
    crossingAnnulus χ r η '' cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)
def crossingCenter (χ : thickenedTorus → complexTwoSpace) (r η : ℝ) : complexTwoSpace :=
    crossingAnnulus χ r η (1, 0)
def endCircle (χ : thickenedTorus → complexTwoSpace) (r η : ℝ) (i : Bool) : circleMap :=
    circleAtHeight (crossingAnnulus χ r η) (signedEndpoint i)
def crossingChart (χ : thickenedTorus → complexTwoSpace) (r η : ℝ) := χ ∘ crossingCoordinatesLift r η

variable {V W C : Set complexTwoSpace} {a b : Collar V} {χ : thickenedTorus → complexTwoSpace} {δ r η θ : ℝ}
lemma crossingParam_thickenedAxes (e : 0<η) (h : η ≤ r) : MapsTo (crossingParam r η)
    (cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)) (thickenedAxes (2*r)) := by
 intro z m
 have ⟨⟨i, j⟩, k⟩ := crossingArc_fit m.2 e h
 exact ⟨Or.inl rfl, (show |(crossingArc r η z.2).re| ≤ _ from abs_le.mpr ⟨by linarith, by linarith⟩),
   k.trans (by linarith)⟩

lemma crossingCenter_eq : crossingCenter χ r η = χ
    (TorusFactor.first.radialCylinder (1, r+η)) := by simp [crossingCenter, crossingAnnulus, crossingParam]
lemma crossingCenter_crossingChart :
    crossingCenter χ r η = crossingChart χ r η 0 := by simp [crossingCenter, crossingAnnulus, crossingChart, crossingCoordinatesLift]
lemma crossingBand_in : MapsTo (crossingChart χ r η) centeredSquare (crossingBand χ r η) := fun _ m => ⟨_, ⟨trivial, m.2⟩, rfl⟩

namespace AdmissibleRadii
variable (p : AdmissibleRadii a b χ δ r W C)
include p

lemma offset_mem {η : ℝ} (e : 0<η) (h : η ≤ r) : r+η ∈ Ioo 0 δ :=
    ⟨add_pos p.positiveRadius e, (by linarith [p.smallRadius])⟩

lemma mapsTo_panel (e : 0<η) (h : η ≤ r) :
    MapsTo (Handles.crossingParam r η) (cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)) (thickenedAxes δ) :=
      (crossingParam_thickenedAxes e h).mono_right (thickenedAxes_mono p.smallRadius.le)
omit p in lemma square_subset (e : 0<η) (h : η ≤ r) : crossingBand χ r η ⊆ thickenedImage χ r := by
 rintro _ ⟨_, m, rfl⟩; exact mem_image_of_mem _ (crossingParam_thickenedAxes e h m)
lemma mapsTo_panel_of_square (e : 0<η) (h : η ≤ r) : MapsTo
    (crossingCoordinatesLift r η) centeredSquare (thickenedAxes δ) :=
 fun _ m => p.mapsTo_panel e h ⟨trivial, m.2⟩

variable (e : 0<η) (h : η ≤ r)
include e h
lemma surjectiveDifferential :
    crossingCenter χ r η ∈ a.interiorSupport := by rw[p.first_openCollar, crossingCenter_eq]; exact ⟨_, ⟨trivial, p.offset_mem e h⟩, rfl⟩
lemma regularSheetPoint : RegularSheetPoint W (crossingCenter χ r η) :=
    p.regularInterior (p.surjectiveDifferential e h)

lemma continuousOn_crossingAnnulus : ContinuousOn (crossingAnnulus χ r η)
    (cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)) :=
 p.chart.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (smoothAt_crossingParam ..).continuousAt)
    (p.mapsTo_panel e h)
lemma isCompact_crossingBand : IsCompact (crossingBand χ r η) :=
 (compact_band ..).image_of_continuousOn (p.continuousOn_crossingAnnulus e h)

lemma mapsTo_ambient : MapsTo (crossingAnnulus χ r η)
    (cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)) V :=
 fun _ m => (p.contained _ (p.mapsTo_panel e h m)).mpr (crossingArc_ne p.positiveRadius e)
lemma crossingBand_sub : crossingBand χ r η ⊆ V := (p.mapsTo_ambient e h).image_subset
lemma injective_crossingAnnulus : InjOn (crossingAnnulus χ r η)
    (cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)) :=
 p.chart.injOn.comp (crossingParam_inj e).injOn (p.mapsTo_panel e h)

lemma unique_intersection {z : unitCircle×ℝ}
    (m : z ∈ cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint))
   (w : crossingAnnulus χ r η z ∈ W) : z = (1, 0) := by
 have y : crossingAnnulus χ r η z ∈ a.support := Or.resolve_right (p.subset_support_union w)
     (disjoint_left.mp p.disjoint (square_subset e h <| mem_image_of_mem _ m))
 rw[p.firstCollar] at y
 obtain ⟨u, n, k⟩ := y
 have b : TorusFactor.first.radialCylinder u = crossingParam r η z := p.chart.injOn (TorusFactor.first.radialCylinder_thickenedAxes (halfOpenBand_subset_closed n)) (p.mapsTo_panel e h m) k
 exact Prod.ext (Prod.mk.inj (Prod.mk.inj b).1).2.symm
    (crossingArc_real e <| by simpa using congr_arg Complex.im (Prod.mk.inj b.symm).2)

omit p e h in lemma zero_mem_parameterSquare : (0 : coordinatePlane) ∈ centeredSquare := ⟨by constructor <;> norm_num [halfInterval], by constructor <;> norm_num [halfInterval]⟩
lemma puncturedSquare_mapsTo : MapsTo (crossingChart χ r η) (punctureOrigin centeredSquare)
    (V\W) := by
 intro z m
 refine ⟨p.mapsTo_ambient e h ⟨trivial, m.1.2⟩,?_⟩
 intro w
 have g := Prod.mk.inj (p.unique_intersection e h ⟨trivial, m.1.2⟩ w)
 exact m.2 (Prod.ext (parameter_eq_zero m.1 g.1) g.2)

lemma local_sheet_eq :
    ∀ᶠ y in 𝓝 (crossingCoordinatesLift r η 0), χ y∈W↔ y.1.2=1 ∧ y.2.im=0:=by
 have j : (0 : coordinatePlane) ∈ centeredSquare := zero_mem_parameterSquare
 have k := p.mapsTo_panel_of_square e h j
 obtain ⟨N, u, l, s⟩ := p.chart.extends_to_open (isCompact_thickenedAxes _)
 have near:∀ᶠ y in 𝓝 (crossingCoordinatesLift r η 0), y.2.re∈Ioo 0 δ:=
   (Complex.continuous_re.comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by simpa using p.offset_mem e h))
 filter_upwards[near, u.eventually_mem (l k), (p.chart.localDiffeoAt _ k).smoothAt.continuousAt.eventually
    (show ∀ᶠx in 𝓝 (χ (crossingCoordinatesLift r η 0)), x∉C from
       p.compactObstacle.isClosed.isOpen_compl.mem_nhds
          (disjoint_left.mp p.disjoint (square_subset e h (crossingBand_in j))))] with y z n f
 constructor

 · intro m
   have a := Or.resolve_right (p.subset_support_union m) f
   rw[p.firstCollar] at a
   obtain ⟨_, i, h⟩ := a
   rw[←s.injOn (l (TorusFactor.first.radialCylinder_thickenedAxes (halfOpenBand_subset_closed i))) n h]
   simp
 rintro ⟨i, g⟩
 refine p.containsCollar <| p.firstCollar.symm ▸ ⟨(y.1.1, y.2.re), ⟨trivial, z.1, z.2.le⟩,?_⟩
 exact congr_arg χ (Prod.ext (Prod.ext rfl i.symm) (Complex.ext (by simp) (by simp [g])))

lemma transverseSquare : TransverseSquare W (crossingCenter χ r η) (crossingChart χ r η) := by
 rw[crossingCenter_crossingChart]
 exact TransverseSquare.transverseSquare_at_offset e (p.chart.localDiffeoAt _ (p.mapsTo_panel_of_square e h zero_mem_parameterSquare))
    (p.chart.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (smoothAt_crossingCoordinatesLift ..).continuousAt) (p.mapsTo_panel_of_square e h))
    ((p.puncturedSquare_mapsTo e h).mono_right inter_subset_right) (p.local_sheet_eq e h)

/-- Crossing a collar at the attaching circle. -/
def shiftedEnds (r : ℝ) (z : unitCircle×ℝ) : thickenedTorus := ((1, z.1), toComplex (-r) z.2)
omit p e h
@[fun_prop] lemma smoothAt_shiftedEnds r z : SmoothAt (shiftedEnds r) z := by unfold shiftedEnds; fun_prop
lemma shiftedEnds_mid (r) (v) : shiftedEnds r (v, 0) = TorusFactor.second.radialCylinder
    (v, r) := by simp [shiftedEnds]
lemma shiftedEnds_end (r η) (i) (v) :
    crossingParam r η (v, signedEndpoint i) = shiftedEnds r (v, signedValue η i) := by simp [crossingParam, shiftedEnds, crossingArc_end]

include p
lemma shiftedEnds_thickenedAxes : MapsTo (shiftedEnds r) (cylinderOver (Icc (-r) r))
    (thickenedAxes (2*r)) := by
 intro z m
 refine ⟨Or.inl rfl,?_⟩
 have := abs_le.mpr (show z.2 ∈ Icc (-r) r from m.2)
 simp [normalSquare, shiftedEnds, abs_of_pos p.positiveRadius]; constructor <;>linarith [p.positiveRadius]

lemma mapsTo_complement :
    MapsTo (χ ∘ shiftedEnds r) (cylinderOver (Icc (-r) r)) (V\W) := by
 intro z t
 have i := thickenedAxes_mono p.smallRadius.le (p.shiftedEnds_thickenedAxes t)
 refine ⟨(p.contained _ i).mpr (fun j => p.positiveRadius.ne' <| by simpa[shiftedEnds] using congr_arg Complex.re j),
      fun j =>?_⟩
 have y : (χ ∘ shiftedEnds r) z ∉ C := disjoint_left.mp p.disjoint ⟨_, p.shiftedEnds_thickenedAxes t, rfl⟩
 have x := Or.resolve_right (p.subset_support_union j) y

 rw[p.firstCollar] at x
 obtain ⟨w, m, g⟩ := x
 have h : w.2 = -r := by
   have b : TorusFactor.first.radialCylinder w = shiftedEnds r z := p.chart.injOn (TorusFactor.first.radialCylinder_thickenedAxes (halfOpenBand_subset_closed m)) i g
   simpa [shiftedEnds, TorusFactor.signedDistance] using congr_arg Complex.re (Prod.mk.inj b).2
 linarith [p.positiveRadius, m.2.1]

include e h
omit p in lemma signedValue_ok (i : Bool) : signedValue η i ∈ Icc (-r) r := by
 cases i<;> simp only [signedValue_false, signedValue_true, mem_Icc]<;>constructor<;>linarith
lemma homotopic_to_boundary (i : Bool) : HomotopicOn (endCircle χ r η i) b.boundary.circle univ
    (V\W) := by
 have x : endCircle χ r η i = circleAtHeight (χ ∘ shiftedEnds r) (signedValue η i) :=
    funext fun _ => congr_arg χ (shiftedEnds_end ..)
 have y : outgoingCircle χ r = circleAtHeight (χ ∘ shiftedEnds r) 0 :=
    funext fun _ => congr_arg χ (shiftedEnds_mid ..).symm
 rw[x]
 refine HomotopicOn.trans (g := outgoingCircle χ r) ?_ ((p.boundary_homotopy p.positiveRadius p.radius_le).weaken Subset.rfl
     ((p.outerCylinder_sub p.positiveRadius).trans <| subset_sdiff.mpr ⟨b.subset, p.avoidsSecond⟩)
     Subset.rfl)
 rw[y]
 exact (follow_cylinderOver (signedValue_ok e h i) (show 0 ∈ Icc (-r) r from by simp[p.positiveRadius.le])
    (p.chart.cont.comp (continuousOn_of_forall_continuousAt fun _ _ => (smoothAt_shiftedEnds ..).continuousAt)
       (p.shiftedEnds_thickenedAxes.mono_right (thickenedAxes_mono p.smallRadius.le)))).weaken Subset.rfl
       (p.mapsTo_complement.image_subset) Subset.rfl

lemma trivialMeridian_of_trivialBoundaryTransport
    (u : TrivialBoundaryTransport (V\W) b.boundary.circle) :
     HasTrivialMeridian V W (crossingCenter χ r η) :=
  (p.transverseSquare e h).trivialMeridian (p.openDomain.mem_nhds (a.subset (p.surjectiveDifferential e h).1))
     (crossingBand_in.mono_right (p.crossingBand_sub e h)) (p.regularSheetPoint e h)
     (TransverseSquare.finiteDisjointSupports_center (c := Function.curry (crossingAnnulus χ r η)) (fun _ => rfl)
       (TrivialBoundaryTransport.of_homotopic (p.homotopic_to_boundary e h false) u) (TrivialBoundaryTransport.of_homotopic (p.homotopic_to_boundary e h true) u))

lemma meridianNeighborhood
    (u : TrivialBoundaryTransport V b.boundary.circle) :
    MeridianNeighborhood V W (crossingCenter χ r η) (crossingBand χ r η) (endCircle χ r η) := by
 refine MeridianNeighborhood.meridianNeighborhood_of_extension (c := Function.curry (crossingAnnulus χ r η)) p.openDomain p.openExterior (p.regularSheetPoint e h) (p.isCompact_crossingBand e h)
     (band_inessentialNeighborhood p.openDomain (parameter_mem_interval false) (p.injective_crossingAnnulus e h)
       (p.continuousOn_crossingAnnulus e h) (p.mapsTo_ambient e h)
       (TrivialBoundaryTransport.of_homotopic ((p.homotopic_to_boundary e h false).weaken Subset.rfl sdiff_subset Subset.rfl) u))
     (p.transverseSquare e h) (fun _ => rfl) crossingBand_in ?_ rfl rfl
 rintro _ ⟨⟨z, m, rfl⟩, v⟩
 rw[p.unique_intersection e h m v]
 exact ⟨_, zero_mem_parameterSquare, crossingCenter_crossingChart.symm⟩

lemma crossingBand_disjoint_second : Disjoint (crossingBand χ r η) b.support := by
 rw[p.secondCollar]
 refine disjoint_left.mpr ?_
 rintro _ ⟨z, l, rfl⟩ ⟨w, m, k⟩
 have b : crossingParam r η z = TorusFactor.second.radialCylinder w := p.chart.injOn (p.mapsTo_panel e h l) (TorusFactor.second.radialCylinder_thickenedAxes (halfOpenBand_subset_closed m)) k.symm
 obtain v | v := arc_avoids_cut (s := z.2) p.positiveRadius e
 · have : (crossingArc r η z.2).re = -w.2 := by simpa [TorusFactor.signedDistance] using congr_arg Complex.re (Prod.mk.inj b).2
   linarith [m.2.1]
 exact v (by simpa using congr_arg Complex.im (Prod.mk.inj b).2)

lemma crossingBand_each (k : 0<θ) (j : θ ≤ r) (n : η ≠ θ) : Disjoint (crossingBand χ r η)
    (crossingBand χ r θ) := by
 refine disjoint_left.mpr ?_
 rintro _ ⟨z, m, rfl⟩ ⟨w, l, t⟩
 exact n <| offset_unique p.positiveRadius e k m.2 l.2
     (Prod.mk.inj (p.chart.injOn (p.mapsTo_panel e h m) (p.mapsTo_panel k j l) t.symm)).2

end AdmissibleRadii

/-- The cylinder transports triviality from the boundary circle to the transverse meridian. -/
lemma circleParam {t : CollaredTower V} (p : CollarPair t.collar b χ δ) {d : t.TerminalFamily}
    (s : t.AdmissibleCaps d)
    (j : Disjoint b.support (t.singletonFamily.cappedSupport d))
    (h : TrivialBoundaryTransport (V\t.singletonFamily.cappedSupport d) b.boundary.circle) :
    LiftsMeridians (V\t.singletonFamily.cappedSupport d) V := by

 have u : t.singletonFamily.cappedSupport d = t.collar.support ∪ t.cappedSupport d := by rw[TowerFamily.cappedSupport, t.singletonFamily_w, CollaredTower.support, union_assoc]; rfl
 obtain ⟨r, tg⟩ := p.exists_admissibleRadii s.compact (CollaredTower.cappedSupport_subset.trans s.terminals.support_subset_ambient)
      (u.symm ▸ subset_union_left) u.le (s.terminals.proper p.openDomain)
      (s.terminals.propagates.collar_subset_regularLocus ()) j
 apply s.terminals.propagates.pulls p.openDomain tg.openExterior s.terminals.support_subset_ambient
 exact fun _ => ⟨_, tg.trivialMeridian_of_trivialBoundaryTransport tg.positiveRadius le_rfl h, tg.surjectiveDifferential tg.positiveRadius le_rfl⟩

end CollarPair

end DifferentialTopology.Handles

end

end

end OAI
