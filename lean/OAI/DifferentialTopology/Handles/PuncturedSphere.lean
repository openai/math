module

public import OAI.DifferentialTopology.Handles.SlitTorus

namespace OAI

@[expose] public section

/-! Closing up to a punctured sphere. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma torusSlit_axes : torusSlit ⊆ axes := fun _ h => Or.inr h
lemma torusSlit_puncturedTorus : torusSlit ⊆ torusChartSource :=
    torusSlit_axes.trans (axes_subset_puncturedTorus.trans puncturedTorus_subset_chart)
lemma diskInTorus_slitDomain {x} (m : x ∈ openSeamAnnulus) : diskInTorus x ∈ slitDomain :=
    ⟨openSeamAnnulus_diskInTorus m, (diskInTorus_avoids_axes m.2.le).2⟩
lemma isCompact_torusSlit : IsCompact torusSlit :=
    (isClosed_eq continuous_snd continuous_const).isCompact
lemma slitDomain_open : IsOpen slitDomain := open_torusChartSource.sdiff isCompact_torusSlit.isClosed
lemma range_coordinateCircle :
    range TorusFactor.first.coordinateCircle = torusSlit := by ext u; cases u; simp[torusSlit, eq_comm]

namespace SlitCompactification

inductive GluingRelation (l : SlitCompactification) (C : HandleSites) : C.ambientSurface → modelSphere → Prop where
 | start {w} (i : w ∈ C.sphereChartSource) : GluingRelation l C (C.sphereInclusion w) w
 | whisk {p h} (i : p ∈ C.sites) (k : h ∈ slitDomain) : GluingRelation l C (C.torusInclusion p h) (splitSphere.stereographic (p.parametrize (l.chart h)))

variable {l : SlitCompactification} {C : HandleSites} {p : ScaledDisk} {w : modelSphere} {x : ℂ} {h : twoTorus}

lemma sphere_torus_eq_iff (l : SlitCompactification) (i : w ∈ C.sphereChartSource)
    (j : p ∈ C.sites) (q : h ∈ slitDomain) :
    C.sphereInclusion w = C.torusInclusion p h ↔ w = splitSphere.stereographic (p.parametrize (l.chart h)) := by
 rw[C.sphere_eq_torus_iff j i q.1]
 constructor
 · intro n
   obtain ⟨z, u, rfl, rfl⟩ := C.exists_seam_parametrization j i q.1 n
   rw[l.center _ (inversion_mem_openSeamAnnulus u), inversion_inversion]
 rintro rfl

 have t : l.chart h ∈ openSeamAnnulus :=
  ⟨(C.mem_planeChartSource_iff j (l.mapsTo _ q).1.le).mp (C.sphereChartSource_stereographic.mp i), (l.mapsTo _ q).1⟩
 exact ⟨_, openSeamAnnulus_closedSeamAnnulus t, rfl, l.embedding.injOn (diskInTorus_slitDomain (inversion_mem_openSeamAnnulus t)) q
      ((l.center _ (inversion_mem_openSeamAnnulus t)).trans (inversion_inversion _))⟩

lemma GluingRelation.eq_iff_of_gluingRelation {v u s} (a : GluingRelation l C v w)
    (b : GluingRelation l C u s) : v = u ↔ w = s := by
 rcases a with ⟨i⟩|⟨i, k⟩ <;> rcases b with ⟨j⟩|⟨j, m⟩
 · exact ⟨C.diffeoOn_sphereInclusion.injOn i j, congrArg _⟩
 · exact sphere_torus_eq_iff l i j m
 · rw [eq_comm, sphere_torus_eq_iff l j i k, eq_comm]
 refine ⟨fun e =>?_, fun e =>?_⟩
 · obtain ⟨rfl, rfl⟩ := C.torusInclusion_eq i j k.1 m.1 e
   rfl
 have d := splitSphere.stereographic_inj e
 have r := C.disjoint.elim i j fun h => disjoint_left.mp h (ScaledDisk.parametrize_mem_doubleDisk _ (l.mapsTo _ k).1.le)
    (d.symm ▸ ScaledDisk.parametrize_mem_doubleDisk _ (l.mapsTo _ m).1.le)
 cases r; cases l.embedding.injOn k m (ScaledDisk.injective_parametrize _ d)
 rfl

open Classical in
def gluedMap (l : SlitCompactification) (C : HandleSites) (v : C.ambientSurface) :
    modelSphere := if h :∃ w, GluingRelation l C v w then h.choose else splitSphere.pole

lemma GluingRelation.gluedMap_eq {v} (a : GluingRelation l C v w) : l.gluedMap C v = w :=
  have h :∃ w, GluingRelation l C v w := ⟨_, a⟩
  (dite_eq_left h).trans ((h.choose_spec.eq_iff_of_gluingRelation a).mp rfl)
variable (l : SlitCompactification)
lemma from_sphereInclusion (i : w ∈ C.sphereChartSource) :
  l.gluedMap C (C.sphereInclusion w) = w := (GluingRelation.start i).gluedMap_eq
lemma from_torusInclusion (i : p ∈ C.sites) (k : h ∈ slitDomain) :
  l.gluedMap C (C.torusInclusion p h) = splitSphere.stereographic (p.parametrize (l.chart h)) := (GluingRelation.whisk i k).gluedMap_eq

end SlitCompactification

namespace HandleSites
variable (C : HandleSites) {z : C.ambientSurface} {v : modelSphere} {x : ℂ} {u : twoTorus} {p : ScaledDisk}
def slits : Set C.ambientSurface := ⋃p ∈ C.sites, C.torusInclusion p '' torusSlit

lemma isCompact_slits : IsCompact C.slits := C.finite.isCompact_biUnion (fun _ i =>
    isCompact_torusSlit.image_of_continuousOn ((C.diffeoOn_torusInclusion i).cont.mono torusSlit_puncturedTorus))
lemma slits_subset_axisCircles : C.slits ⊆ C.axisCircles :=
    iUnion₂_mono fun _ _ => image_mono torusSlit_axes
lemma slits_range : C.slits =⋃p ∈ C.sites, range
    (C.generatingCircle p .first) := by simp [slits, generatingCircle,←range_coordinateCircle, range_comp]

lemma torusInclusion_slits (i : p ∈ C.sites) (h : u ∈ torusChartSource) :
    C.torusInclusion p u ∈ C.slits ↔ u ∈ torusSlit := by

 refine ⟨fun e =>?_, fun d => mem_iUnion₂.mpr ⟨_, i, _, d, rfl⟩⟩
 obtain ⟨q, g, b, w, e⟩ := mem_iUnion₂.mp e
 exact (C.torusInclusion_eq g i (torusSlit_puncturedTorus w) h e).2 ▸ w

lemma sphereInclusion_avoids_axes (m : v ∈ C.sphereChartSource) :
    C.sphereInclusion v ∉ C.axisCircles := by
 intro e
 obtain ⟨p, i, t, d, g⟩ := mem_iUnion₂.mp e
 have u := (puncturedTorus_subset_chart (axes_subset_puncturedTorus d))
 obtain ⟨x, a, rfl, rfl⟩ := C.exists_seam_parametrization i m u ((C.sphere_eq_torus_iff i m u).mp g.symm)
 exact diskInTorus_not_mem_axes (inversion_mem_openSeamAnnulus a).2.le d

lemma exists_image_off_slits (l : SlitCompactification) (i : z ∉ C.slits) :
    ∃ v, l.GluingRelation C z v := by
 rcases C.charts_cover z with ⟨_, m, rfl⟩|⟨p, b, t, k, rfl⟩
 · exact ⟨_,.start m⟩
 exact ⟨_,.whisk b ⟨k, fun e => i ((C.torusInclusion_slits b k).mpr e)⟩⟩

end HandleSites

namespace SlitCompactification

variable (l : SlitCompactification) (C : HandleSites) {p : ScaledDisk}

lemma diffeoOn : DiffeoOn (l.gluedMap C) C.slitsᶜ := by
 constructor
 · intro z i
   obtain ⟨_, a⟩ := C.exists_image_off_slits l i
   cases a with
   | start m =>
     apply LocalDiffeoAt.of_comp_localDiffeoAt _ (C.diffeoOn_sphereInclusion.localDiffeoAt _ m)
     exact (LocalDiffeoAt.id _).congrNear ((C.open_sphereChartSource.eventually_mem m).mono fun _ p => l.from_sphereInclusion p)

   | @whisk p _ g k =>
     apply LocalDiffeoAt.of_comp_localDiffeoAt _ ((C.diffeoOn_torusInclusion g).localDiffeoAt _ k.1)
     exact ((l.embedding.localDiffeoAt _ k).join ((p.diffeo.localDiffeoAt _).join (splitSphere.inverseGerms_stereographic _).localDiffeoAt)).congrNear
       ((slitDomain_open.eventually_mem k).mono fun _ h => l.from_torusInclusion g h)
 intro z i y u h
 obtain ⟨_, a⟩ := C.exists_image_off_slits l i
 obtain ⟨_, b⟩ := C.exists_image_off_slits l u
 exact (a.eq_iff_of_gluingRelation b).mpr (a.gluedMap_eq.symm.trans (h.trans b.gluedMap_eq))

def positiveChart (l : SlitCompactification) (p : ScaledDisk) : ℂ → modelSphere :=
    splitSphere.stereographic ∘ p.parametrize ∘ l.positiveSide
def negativeChart (l : SlitCompactification) (p : ScaledDisk) : ℂ → modelSphere :=
    splitSphere.stereographic ∘ p.parametrize ∘ l.negativeSide

lemma positiveChart_localDiffeoAt (p : ScaledDisk) : LocalDiffeoAt (l.positiveChart p) 0 :=
  l.positiveSmooth.join ((p.diffeo.localDiffeoAt _).join (splitSphere.inverseGerms_stereographic _).localDiffeoAt)
lemma negativeChart_localDiffeoAt (p : ScaledDisk) : LocalDiffeoAt (l.negativeChart p) 0 :=
  l.negativeSmooth.join ((p.diffeo.localDiffeoAt _).join (splitSphere.inverseGerms_stereographic _).localDiffeoAt)

lemma distinct_chart_centers (p : ScaledDisk) : l.positiveChart p 0 ≠ l.negativeChart p 0 := fun h => l.distinct (p.injective_parametrize (splitSphere.stereographic_inj h))

lemma gluedMap_mem_unit_chart {z : C.ambientSurface} (u : z ∉ C.slits) (m : z ∈ C.interior) :
   l.gluedMap C z ∈ splitSphere.stereographic '' ball 0 1 := by
 rcases C.mem_surface_iff.mp m.1 with ⟨x, d, rfl⟩|⟨q, g, t, d, rfl⟩
 · exact ⟨x, mem_ball_zero_iff.mpr ((C.planeInclusion_mem_interior_iff (C.puncturedDisk_subset_chart d)).mp m),
        (l.from_sphereInclusion (C.sphereChartSource_stereographic.mpr (C.puncturedDisk_subset_chart d))).symm⟩
 have r : t ∈ slitDomain := ⟨puncturedTorus_subset_chart d, fun e => u ((C.torusInclusion_slits g (puncturedTorus_subset_chart d)).mpr e)⟩
 exact ⟨_, mem_ball_zero_iff.mpr (C.norm_lt_one_on_doubleDisk g (q.parametrize_mem_doubleDisk (l.mapsTo _ r).1.le)), (l.from_torusInclusion g r).symm⟩

lemma gluedMap_avoids_site_point {y : ℂ} (m :‖y‖<1/2) (n :∀ x ∈ slitDomain, l.chart x ≠ y)
    {p : ScaledDisk} (i : p ∈ C.sites) {z : C.ambientSurface} (u : z ∉ C.slits) : l.gluedMap C z ≠ splitSphere.stereographic (p.parametrize y) := by
 have v :‖y‖ ≤ 2 := m.le.trans (by norm_num)
 obtain ⟨_, a⟩ := C.exists_image_off_slits l u
 cases a with
 | start j =>
    rw [l.from_sphereInclusion j]
    rintro rfl
    exact m.not_gt ((C.mem_planeChartSource_iff i v).mp (C.sphereChartSource_stereographic.mp j))
 | @whisk q t j k =>
    intro t
    rw [l.from_torusInclusion j k] at t
    have h := splitSphere.stereographic_inj t
    cases C.disjoint.elim j i (fun w => disjoint_left.mp w
        (q.parametrize_mem_doubleDisk (l.mapsTo _ k).1.le) (h.symm ▸ p.parametrize_mem_doubleDisk v))
    exact n _ k (ScaledDisk.injective_parametrize _ h)

lemma gluedMap_avoids_centers (i : p ∈ C.sites) {z : C.ambientSurface} (u : z ∉ C.slits) :
    l.gluedMap C z ≠ l.positiveChart p 0 ∧ l.gluedMap C z ≠ l.negativeChart p 0 :=
  ⟨l.gluedMap_avoids_site_point C l.contained.1 (fun _ k => (l.mapsTo _ k).2.1) i u,
   l.gluedMap_avoids_site_point C l.contained.2 (fun _ k => (l.mapsTo _ k).2.2) i u⟩

end SlitCompactification

lemma cylinderParam_localDiffeoAt (s) : LocalDiffeoAt cylinderParam s :=
    LocalDiffeoAt.prodMap (f := id) (l := circleParam) (LocalDiffeoAt.id _) (localDiffeoAt_circleParam _)

lemma cylinderParam_mem_chart: ∀ᶠt in 𝓝 (0:ℝ),∀u:unitCircle,
     cylinderParam (u, t) ∈ torusChartSource ∧ (t ≠ 0 → cylinderParam (u, t) ∈ slitDomain) := by
 filter_upwards [isCompact_univ.eventually_uniform_on_compact (q := fun t u => cylinderParam (u, t) ∈ torusChartSource)
    (fun u _=> show ∀ᶠz:ℝ×unitCircle in 𝓝 (0,u), cylinderParam z.swap∈torusChartSource from
      continuous_swap.continuousAt.eventually (p := fun z => cylinderParam z ∈ torusChartSource) ((cylinderParam_localDiffeoAt (u, 0)).smoothAt.continuousAt.eventually
       (open_torusChartSource.eventually_mem (by rw[cylinderParam_coordinateCircle]; exact torusSlit_puncturedTorus rfl)))),
    (show ContinuousAt abs (0 : ℝ) from by fun_prop).eventually (gt_mem_nhds (by simp : |(0 : ℝ)|<1))] with t a b u
 refine ⟨a _ trivial, fun n => ⟨a _ trivial,?_⟩⟩
 change circleParam t ≠ 1
 rw [←circleParam_zero]
 exact mt (circleParam_eq_of_close (by simpa using b :|t-0|<1)).mp n

abbrev openCylinder := unitCircle × ℝ
namespace HandleSites
variable (C : HandleSites) (p : ScaledDisk)
def cylinderMap : openCylinder → C.ambientSurface := C.torusInclusion p ∘ cylinderParam
@[simp] lemma cylinderMap_zero (u) : C.cylinderMap p (u, 0) = C.generatingCircle p .first u := by simp [cylinderMap, generatingCircle]
lemma localDiffeoAt_cylinderMap (i : p ∈ C.sites) (u) : LocalDiffeoAt (C.cylinderMap p)
    (u, 0) := (cylinderParam_localDiffeoAt _).join
  ((C.diffeoOn_torusInclusion i).localDiffeoAt _ (by rw [cylinderParam_coordinateCircle]; exact torusSlit_puncturedTorus rfl))
end HandleSites

lemma SlitCompactification.gluedMap_cylinder_formula
    (l:SlitCompactification)(C:HandleSites){p:ScaledDisk}(i:p∈C.sites): ∀ᶠt in 𝓝 (0:ℝ),∀u:unitCircle,
    (t ≠ 0 → C.cylinderMap p (u, t) ∉ C.slits)
     ∧ (0<t → l.gluedMap C (C.cylinderMap p (u, t)) = l.positiveChart p (t • u.val))
     ∧ (t<0 → l.gluedMap C (C.cylinderMap p (u, t)) = l.negativeChart p (-t • u.val)) := by
 filter_upwards [cylinderParam_mem_chart, l.positive_eq, l.negative_eq] with t w a b u
 exact ⟨fun n h => (w u|>.2 n).2 ((C.torusInclusion_slits i (w u).1).mp h),
   fun h => by rw[HandleSites.cylinderMap, comp_apply, l.from_torusInclusion i ((w u).2 h.ne'), a u h]; rfl,
   fun h => by rw[HandleSites.cylinderMap, comp_apply, l.from_torusInclusion i ((w u).2 h.ne), b u h]; rfl⟩

end DifferentialTopology.Handles

end

end

end OAI
