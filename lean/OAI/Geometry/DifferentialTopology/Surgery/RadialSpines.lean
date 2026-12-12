import OAI.Geometry.DifferentialTopology.Surgery.SurfaceCompression

/-!
Construct a radial graph on a punctured surface and absorb its image into a neighborhood with
trivial loop transport. This gives the required grope spines.
-/

/-! Radial coordinates on the disk with handles. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open GraphNeighborhood
namespace PuncturedDisk

variable (C : PuncturedDisk) {p q : DiskPatch} {x y z w : ℂ}

lemma notMem_punctures_of_openPlane(h : x ∈ C.openPlane) : x ∉ C.punctures := by
 rintro ⟨p, j, rfl⟩
 exact C.omitPatches_iff.mp h p j (by rw[←p.chart_zero, p.inverse_chart];simp)

lemma avoids_punctures (j : p ∈ C.patches) (m : ‖x‖ ≤ 2) (n : x ≠ 0) : p.chart x ∉ C.punctures := by
 rintro ⟨q, u, e⟩
 cases C.eq_of_mem_doubleDisk j u (p.mem_image_disk m) (e ▸ q.center_mem)
 exact n (p.inj (p.chart_zero.trans e)).symm

lemma exists_innerPatch (h : x ∉ C.openPlane) :
    ∃p ∈ C.patches, x ∈ p.chart '' complexDisk (1/2) := by
 simpa using mem_iUnion₂.mp (notMem_compl_iff.mp h)

open Classical in
def radialChart(x : ℂ) : C.Surface :=
 if h : x ∈ C.openPlane then C.planarChart x else
 let p := (C.exists_innerPatch h).choose
 C.torusChart p (GraphNeighborhood.torusChart (inversion (p.inverse.chart x)))

lemma radialChart_openPlane (h : x ∈ C.openPlane) : C.radialChart x = C.planarChart x :=
  dite_eq_left h

lemma radialChart_eq_collar (j : p ∈ C.patches) (u : ‖x‖ < 2) :
 C.radialChart (p.chart x) = C.torusChart p (GraphNeighborhood.torusChart (inversion x)) := by

 by_cases h : p.chart x ∈ C.openPlane
 · have w : x ∈ openOverlapAnnulus := ⟨(C.openPlane_beside j u.le).mp h, u⟩
   rw[C.radialChart_openPlane h, C.charts_agree j w, exact_torusPatch
       (openOverlapAnnulus_inversion w).2.le]

 rw[radialChart, dite_eq_right h]
 have z := (C.exists_innerPatch h).choose_spec
 have v := C.eq_of_mem_doubleDisk z.1 j (image_mono (closedBall_subset_closedBall
    (by norm_num : (1:ℝ)/2 ≤ 2)) z.2) (p.mem_image_disk u.le)
 change C.torusChart _ (GraphNeighborhood.torusChart _) = _
 rw [v, p.inverse_chart]

lemma torusParam_inversion_mem {x : ℂ} (u : ‖x‖ < 2) (n : x ≠ 0) :
    GraphNeighborhood.torusChart (inversion x) ∈ OpenPuncturedTorus := by
   rintro ⟨y, m, h⟩
   replace m := complexDisk_mem.mp m
   rw[←exact_torusPatch (m.trans (by norm_num))] at h
   cases torusChart_inj h
   rw [norm_inversion] at m
   have a := (inv_lt_inv₀ zero_lt_two (norm_pos_iff.mpr n)).mpr u
   linarith

lemma patch_coords (h : x ∉ C.openPlane) (n : x ∉ C.punctures) :
 ∃ (p : DiskPatch) (z : ℂ), p ∈ C.patches ∧ ‖z‖ < 2 ∧ z ≠ 0 ∧ p.chart z = x := by
 obtain ⟨p, j, z, k, rfl⟩ := C.exists_innerPatch h
 exact ⟨_, _, j, (complexDisk_mem.mp k).trans_lt (by norm_num),
    fun e => n ⟨_, j, (e.symm ▸ p.chart_zero).symm⟩, rfl⟩

lemma radialChart_mem_iff (n : x ∉ C.punctures) :
   RegularAt C.radialChart x ∧ (C.radialChart x ∈ C.surfaceRegion ↔ ‖x‖ ≤ 1) ∧ C.radialChart x ∉
     C.axes := by

 by_cases a : x ∈ C.openPlane
 · rw[C.radialChart_openPlane a]
   exact ⟨(C.regular_planarChart.regularAt _ a).congr ((C.open_OpenPlane.eventually_mem a).mono
         fun _ h => C.radialChart_openPlane h),
     (C.planarChart_F a).trans mem_closedUnitDisk, C.planarChart_off a⟩

 obtain ⟨p, z, j, u, d, rfl⟩ := C.patch_coords a n
 have q := torusParam_inversion_mem u d
 rw [radialChart_eq_collar _ j u]
 refine ⟨?_, iff_of_true (C.torusChart_F j q) (C.norm_lt_one j (p.mem_image_disk u.le)).le,
   mt (C.torusChart_axes j q).mp (clear_torusChart _)⟩
 refine ((p.inverse.isDiffeomorphism.regularAt (p.chart z)).compWith
     (show RegularAt (C.torusChart p∘ GraphNeighborhood.torusChart∘ inversion)
     (p.inverse.chart (p.chart z)) by
       rw[p.inverse_chart]
       exact (smoothInverseAt_inversion d).regularAt.compWith ((regularAt_torusChart _).compWith ((C.regular_torusChart j).regularAt _ q)))).congr ?_
 have h:‖p.inverse.chart (p.chart z)‖<2:=by rwa[p.inverse_chart]
 filter_upwards[(p.inverse.cont_chart.norm.continuousAt.eventually (gt_mem_nhds h))] with x e
 exact (congrArg _ (p.chart_inverse x)).symm.trans (C.radialChart_eq_collar j e)

lemma radialChart_inj_at_edge (j : p ∈ C.patches) (a : x ∈ C.openPlane) (u : ‖z‖ < 2) (d : z ≠ 0)
 (e : C.radialChart x = C.radialChart (p.chart z)) : x = p.chart z := by
 rw[C.radialChart_eq_collar j u, C.radialChart_openPlane a] at e
 obtain ⟨w, v, rfl, h⟩ := C.overlap_annulus j a (torusParam_inversion_mem u d) e
 rw[←exact_torusPatch (openOverlapAnnulus_inversion v).2.le] at h
 have a' := congrArg inversion (torusChart_inj h)
 rw[inversion_inversion, inversion_inversion] at a'
 rw [a']

lemma regular_radialChart : InjectiveRegularOn C.radialChart C.puncturesᶜ := by
 refine ⟨fun _ h => (C.radialChart_mem_iff h).1, fun x u y v e => ?_⟩
 by_cases s : x ∈ C.openPlane
 · by_cases t : y ∈ C.openPlane
   · rw [radialChart_openPlane _ s, radialChart_openPlane _ t] at e;exact C.regular_planarChart.inj s t e
   obtain ⟨_, _, j, k, d, rfl⟩ := C.patch_coords t v
   exact C.radialChart_inj_at_edge j s k d e
 obtain ⟨p, z, i, l, k, rfl⟩ := C.patch_coords s u
 by_cases t : y ∈ C.openPlane
 · exact (C.radialChart_inj_at_edge i t l k e.symm).symm
 obtain ⟨_, _, j, a, d, rfl⟩ := C.patch_coords t v
 rw [radialChart_eq_collar _ i l, radialChart_eq_collar _ j a] at e
 obtain ⟨rfl, h⟩ :=
   C.torusChart_eq i j (torusParam_inversion_mem l k) (torusParam_inversion_mem a d) e
 have r := congrArg inversion (torusChart_inj h)
 rw [inversion_inversion, inversion_inversion] at r
 rw[r]

lemma radialChart_all :
 C.radialChart '' (closedUnitDisk \ C.punctures) = C.surfaceRegion \ C.axes := by
 refine Subset.antisymm ?_ ?_
 · rintro _ ⟨x, m, rfl⟩
   exact ⟨(C.radialChart_mem_iff m.2).2.1.mpr (mem_closedUnitDisk.mp m.1),
       (C.radialChart_mem_iff m.2).2.2⟩
 rintro y ⟨d, n⟩
 rcases C.mem_region.mp d with ⟨x,u,rfl⟩| ⟨p,j,t,v,rfl⟩
 · exact ⟨_, ⟨u.1, C.notMem_punctures_of_openPlane (planarRegion_subset C u)⟩,
       C.radialChart_openPlane (planarRegion_subset C u)⟩
 obtain ⟨x, rfl⟩ := every_torusChart (mt (C.torusChart_axes j (puncturedTorus_sub v)).mpr n)

 have z : 1 ≤ ‖x‖ := le_of_not_gt (fun e => v
    ⟨_, mem_ball_zero_iff.mpr e, (exact_torusPatch (e.le.trans one_le_two)).symm⟩)
 have l : ‖inversion x‖ < 2 := by
    rw[norm_inversion];exact (inv_le_one_of_one_le₀ z).trans_lt one_lt_two

 refine ⟨_, ⟨mem_closedUnitDisk.mpr ((C.norm_lt_one j (p.mem_image_disk l.le)).le),
    C.avoids_punctures j l.le (inversion_ne (norm_pos_iff.mp (one_pos.trans_le z)))⟩, ?_⟩
 rw[radialChart_eq_collar _ j l, inversion_inversion]

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable {X : Type}[TopologicalSpace X][SmoothRetract X]
  {f : ℝ→ X}{T : Set ℝ}{A : Set X}

def ExtendsAcross (f : ℝ→X) (A : Set X) (x : ℝ) : Prop :=
   ∃g, ImmersionAt g x ∧ g x ∈ A ∧ f=ᶠ[𝓝[≠] x]g

lemma extend_immersion (j : T.Finite) (p : ∀x, x ∉ T → ImmersionAt f x)
   (w : ∀x ∈ T, ExtendsAcross f A x) :
   ∃g, (∀x, ImmersionAt g x) ∧ MapsTo g T A ∧ EqOn g f Tᶜ := by
 classical
 let g(x) := if h : x ∈ T then (w x h).choose x else f x
 have a : EqOn g f Tᶜ := fun _ h => dite_eq_right h
 refine ⟨g, ?_, fun x h => by rw[show g x = _ from dite_eq_left h];exact (w x h).choose_spec.2.1, a⟩
 intro x
 by_cases k : x ∈ T
 · obtain ⟨q, v, b⟩ := (w x k).choose_spec
   refine q.congr ?_
   rw[eventuallyEq_nhdsWithin_iff] at b
   filter_upwards[b, (j.sdiff (t := {x})).isClosed.isOpen_compl.eventually_mem
        (show x∈ (T\{x})ᶜ by simp)] with y h u
   by_cases n : y = x
   · subst y;exact dite_eq_left k
   exact (a (fun t => u ⟨t, n⟩)).trans (h n)
 exact (p x k).congr ((j.isClosed.isOpen_compl.eventually_mem k).mono (fun _ h => a h))

/-- Parametrize a radius. -/
def ray (x : UnitCircle) (t : ℝ) := t • x.val

@[simp] lemma norm_ray(x)(t):‖ray x t‖= |t|:=by simp[ray]

lemma ray_injectiveImmersionOn (x) (A) : InjectiveImmersionOn (ray x) A := by
   let g := fun y => (y*x.val⁻¹).re
   have h (t): g (ray x t)=t:=by simp only[g,ray, smul_mul_assoc,mul_inv_cancel₀ (UnitSphere.coe_ne_zero x),Complex.smul_re, Complex.one_re,smul_eq_mul,mul_one]
   exact ⟨fun _ _ => SmoothLeftInverseAt.immersionAt (g := g)
      ⟨by unfold ray;fun_prop,by unfold g;fun_prop,
        Eventually.of_forall h⟩, (LeftInverse.injective h).injOn⟩

variable (C : PuncturedDisk) {x : UnitCircle} {t : ℝ} {p : DiskPatch}

lemma extends_at_puncture (d : p ∈ C.patches) (h : p.center = ray x t) :
 ExtendsAcross (C.radialChart ∘ ray x) C.axes t := by

 let y := p.radius⁻¹ • x.val
 have n : y ≠ 0 := smul_ne_zero (inv_ne_zero p.pos.ne') (UnitSphere.coe_ne_zero x)
 have e(u) : ray x u = p.chart ((u-t) • y) := by
    rw[DiskPatch.chart, h, ray, smul_comm p.radius, smul_inv_smul₀ p.pos.ne']
    rw[sub_smul, ray];abel

 obtain ⟨g, q, r, m⟩ := extends_torusChart (inversion_ne n)
 have a := q.compWith
    ((C.regular_torusChart d).toInjectiveImmersionOn.immersionAt _ (puncturedTorus_sub (axes_sub r)))

 let f(w : ℝ) := w-t
 have v : f t = 0 := sub_self _
 have u : ImmersionAt f t :=
    SmoothLeftInverseAt.immersionAt (g := fun r => r+t)
      ⟨by unfold f;fun_prop, by fun_prop, Eventually.of_forall fun z => sub_add_cancel ..⟩
 refine ⟨_, u.compWith (v ▸ a :
    ImmersionAt (C.torusChart p ∘ g) (f t)), ?_, ?_⟩

 · simp only[comp_apply, v]
   exact mem_iUnion₂.mpr ⟨_, d, _, r, rfl⟩
 rw [eventuallyEq_nhdsWithin_iff]
 have g':ContinuousAt f t:=by unfold f;fun_prop

 have h':ContinuousAt (fun r=>‖f r • y‖) t:=by fun_prop
 filter_upwards[g'.eventually (v.symm ▸ m), h'.eventually (gt_mem_nhds (a := _) (show ‖_‖ < 2 from by rw[v];simp))]
 rintro w q a l
 change C.radialChart (ray x w) = C.torusChart p (g (f w))
 rw[v] at q
 rw [← q (sub_ne_zero.mpr l), e, C.radialChart_eq_collar d a, inversion_smul]

lemma finite_ray_fiber (x) :
   (ray x ⁻¹' C.punctures).Finite := Set.Finite.preimage (ray_injectiveImmersionOn .. |>.inj)
     C.finite_punctures

def radialPath (x) :=
 Classical.choose <|
   extend_immersion (A := C.axes) (f := C.radialChart ∘ ray x) (finite_ray_fiber C x)
    (fun t k => ((ray_injectiveImmersionOn x univ).immersionAt t trivial).compWith
        (C.regular_radialChart.toInjectiveImmersionOn.immersionAt _ k))
    (fun _ ⟨_, p, e⟩ => extends_at_puncture C p e)

lemma radialPath_eq (x) : (∀t, ImmersionAt (radialPath C x) t) ∧
    MapsTo (radialPath C x) (ray x ⁻¹' C.punctures) C.axes ∧
    EqOn (radialPath C x) (C.radialChart∘ray x) (ray x ⁻¹' C.punctures)ᶜ :=
 Classical.choose_spec <|
   extend_immersion (A := C.axes) (f := C.radialChart ∘ ray x) (finite_ray_fiber C x)
    (fun t k => ((ray_injectiveImmersionOn x univ).immersionAt t trivial).compWith
        (C.regular_radialChart.toInjectiveImmersionOn.immersionAt _ k))
    (fun _ ⟨_, p, e⟩ => extends_at_puncture C p e)

lemma continuous_radialPath (x) : Continuous (radialPath C x) :=
 continuous_iff_continuousAt.mpr fun _ => ((radialPath_eq C x).1 _).smoothAt.cont

lemma radialPath_mapsTo (x) : MapsTo (radialPath C x) timeInterval C.surfaceRegion := by
 intro r j
 by_cases u : r ∈ ray x ⁻¹' C.punctures
 · exact (C.axes_in ((radialPath_eq C x).2.1 u)).1
 rw[(radialPath_eq C x).2.2 u, comp_apply];exact (C.radialChart_mem_iff u).2.1.mpr
   (by rw[norm_ray, abs_of_nonneg j.1];exact j.2)

def radialSegment (x) := radialPath C x '' timeInterval

lemma isCompact_radialSegment (x) : IsCompact (radialSegment C x) :=
   isCompact_Icc.image (continuous_radialPath C x)

lemma radialSegment_sub(x) : radialSegment C x ⊆ C.surfaceRegion :=
  image_subset_iff.mpr (radialPath_mapsTo C x)

lemma mem_radialSegment (w : t ∈ timeInterval) (u : ray x t ∉ C.punctures) :
   C.radialChart (ray x t) ∈ radialSegment C x :=
 ⟨t, w, (radialPath_eq C x).2.2 u⟩

lemma notMem_radialSegment {z : ℂ} (u : z ∉ C.punctures) (n : z ≠ 0) (v : direction z ≠ x) :
   C.radialChart z ∉ radialSegment C x := by
 rintro ⟨t, w, e⟩
 have p : ray x t ∉ C.punctures := fun g =>
   (C.radialChart_mem_iff u).2.2 (e ▸ (radialPath_eq C x).2.1 g)
 have k : (C.radialChart ∘ ray x) t = C.radialChart z := ((radialPath_eq C x).2.2 p).symm.trans e
 cases C.regular_radialChart.inj p u k
 exact v (direction_ofPolar (q := (x, t)) (lt_of_le_of_ne w.1 (by
    intro e;change 0 = t at e;subst t;simp[ray] at n)))

lemma radialSegment_constantIndex(x) : (radialSegment C x ∩ C.axes).Finite := by
  refine ((finite_ray_fiber C x).image (radialPath C x)).subset ?_
  rintro _ ⟨⟨r, _, rfl⟩, g⟩
  refine ⟨_, ?_, rfl⟩
  by_contra k
  rw [(radialPath_eq C x).2.2 k] at g
  exact (C.radialChart_mem_iff k).2.2 g

def radialGraph (P : Set UnitCircle):=⋃i ∈ P, radialSegment C i

lemma isCompact_radialGraph{P} (f : P.Finite) : IsCompact (radialGraph C P) :=
 f.isCompact_biUnion fun _ _ => isCompact_radialSegment C _

lemma radialGraph_sub(P) : radialGraph C P ⊆ C.surfaceRegion :=
  iUnion₂_subset fun _ _ => radialSegment_sub C _

lemma radialGraph_constantIndex{P} (f : P.Finite) : (radialGraph C P∩ C.axes).Finite := by
 simp only[radialGraph, iUnion_inter]
 exact f.biUnion fun _ _ => radialSegment_constantIndex C _

variable {P : Set UnitCircle}

lemma absorbable_radialSegment{t : FramedSurface} :
    Absorbable (t.embedding '' radialSegment t.base x) := by
 rw [radialSegment, ←image_comp]
 refine absorbable_image isCompact_Icc (fun _ u => ⟨_, ?_, .rfl⟩)
 exact ((radialPath_eq t.base x).1 _).compWith (t.injectiveImmersion.immersionAt _
     (radialPath_mapsTo t.base x u))

lemma radialGraph_absorbable{t : FramedSurface} (f : P.Finite) :
    Absorbable (t.embedding '' radialGraph t.base P) := by
 simp only [radialGraph, image_iUnion]
 intro U N q h
 exact Absorbs.many f (fun i w => absorbable_radialSegment q ((subset_biUnion_of_mem w).trans h))

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

namespace OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open OAI.Topology.EmbeddedArc Manifold.LocalDiffeomorphism
open scoped ContDiff unitInterval

variable (C : PuncturedDisk) (t : FramedSurface) {P : Set UnitCircle}

abbrev RadialCoords := ℝ × (UnitCircle × ℂ)

def radialMap(z : RadialCoords) : ComplexPlanePair := (ray z.2.1 z.1, z.2.2)

def otherDirections(P : Set UnitCircle) : Set (UnitCircle × ℂ) := Pᶜ×ˢ{0}

def puncturedSector(P : Set UnitCircle) := Ioc (0 : ℝ) 1 ×ˢ otherDirections P

lemma radialMap_injectiveRegularOn : InjectiveRegularOn radialMap {p|0<p.1}:=by
   let g : ComplexPlanePair→RadialCoords := fun x => (‖x.1‖, direction x.1, x.2)
   have u(z : RadialCoords)(v : 0 < z.1) : g (radialMap z) = z :=
      Prod.ext (norm_ofPolar (q := (z.2.1, z.1)) v.le) (Prod.ext (direction_ofPolar (q := (z.2.1, z.1)) v) rfl)
   refine ⟨?_, LeftInvOn.injOn (f₁' := g) (fun _ v => u _ v)⟩
   intro z v
   have n : (radialMap z).1 ≠ 0 := ofPolar_ne (q := (z.2.1, z.1)) v
   exact (SmoothLeftInverseAt.immersionAt (g := g)
      ⟨by unfold radialMap ray;fun_prop,by unfold g; fun_prop,
      (continuousAt_fst.eventually (lt_mem_nhds v)).mono u⟩).regular_of_dim
     (by simp [localDim_split, localDim_unitCircle, localDim_low])

def axisGraph(P : Set UnitCircle) := radialGraph C P∪ C.axes

lemma axisGraph_sub(P) : axisGraph C P ⊆ C.surfaceRegion := union_subset (radialGraph_sub ..)
    (C.axes_in.trans sdiff_subset)

lemma isCompact_axisGraph(f : P.Finite) : IsCompact (axisGraph C P) :=
 (isCompact_radialGraph C f).union C.isCompact_axes

def radialSurface := Prod.map C.radialChart id ∘radialMap

def CoversDirections(P : Set UnitCircle) := direction '' C.punctures ⊆ P

lemma radialMap_mem (v : CoversDirections C P) {z} (i : z ∈ puncturedSector P) :
 (radialMap z).1 ∉ C.punctures ∧ (radialSurface C z).1 ∈ C.surfaceRegion \ axisGraph C P ∧
    (radialSurface C z).2 = 0 := by
 have n : direction (radialMap z).1 ∉ P := by
    rw [show direction (radialMap z).1 = _ from direction_ofPolar (q := (z.2.1, z.1)) i.1.1];exact i.2.1
 have h : (radialMap z).1 ∉ C.punctures := fun m => n (v (mem_image_of_mem _ m))
 have n' : (radialMap z).1 ≠ 0 := ofPolar_ne (q := (z.2.1, z.1)) i.1.1
 have d : ‖(radialMap z).1‖ ≤ 1 := (norm_ofPolar (q := (z.2.1, z.1)) i.1.1.le).trans_le i.1.2
 refine ⟨h, ⟨(C.radialChart_mem_iff h).2.1.mpr d, not_or.mpr ⟨?_, (C.radialChart_mem_iff h).2.2⟩⟩,
     i.2.2⟩
 intro g
 obtain ⟨x, w, m⟩ := mem_iUnion₂.mp g
 exact notMem_radialSegment C h n' (fun u => n (u.symm ▸ w)) m

lemma radialSurface_injectiveRegularOn (v : CoversDirections C P) :
    InjectiveRegularOn (radialSurface C) (puncturedSector P) :=
 (radialMap_injectiveRegularOn.mono (fun _ (h : _ ∈ puncturedSector P) => h.1.1)).compWith
   (C.regular_radialChart.prodMap (InjectiveRegularOn.id univ))
     (fun _ i => ⟨(radialMap_mem C v i).1, trivial⟩)

lemma radialSurface_map(v : CoversDirections C P) :
    MapsTo (radialSurface C) (puncturedSector P) C.zeroSection :=
 fun _ i => ⟨(radialMap_mem C v i).2.1.1, (radialMap_mem C v i).2.2⟩

lemma radialSurface_all (v : CoversDirections C P) (n : 1 ∈ P) :
 radialSurface C '' puncturedSector P = (C.surfaceRegion \ axisGraph C P) ×ˢ {0} := by
 refine Subset.antisymm (image_subset_iff.mpr fun _ i =>
   ⟨(radialMap_mem C v i).2.1, (radialMap_mem C v i).2.2⟩) ?_
 rintro ⟨x, w⟩ ⟨h, rfl⟩
 obtain ⟨y, j, rfl⟩ := C.radialChart_all.ge ⟨h.1, fun m => h.2 (Or.inr m)⟩
 have p : ∀x ∈ P, C.radialChart y ∉ radialSegment C x := fun _ w u => h.2 (Or.inl
   (mem_iUnion₂.mpr ⟨_, w, u⟩))
 have l {x t}(e : ray x t = y)(u : x ∈ P)(t' : t ∈ timeInterval) : False :=
   p x u (e ▸ mem_radialSegment C (x := x) t' (e ▸ j.2))
 have q : ‖y‖ ∈ timeInterval := ⟨norm_nonneg _, mem_closedUnitDisk.mp j.1⟩

 refine ⟨(‖y‖, direction y, 0),
   ⟨⟨norm_pos_iff.mpr (fun e => l (by simp [ray, e] : ray 1 0 = y) n zero_mem_timeInterval), q.2⟩,
    (fun u => l (scale_direction y) u q), rfl⟩, ?_⟩
 simp [radialSurface, radialMap, ray]

lemma compresses_to_graph(f : P.Finite) (v : CoversDirections t.base P) (n : 1 ∈ P) :
   CompressesTo t.support (t.embedding '' axisGraph t.base P) := by

 have k : (t.chart ∘ radialSurface t.base) '' puncturedSector P =
         t.support \ t.embedding '' axisGraph t.base P := by
    rw [image_comp, radialSurface_all _ v n, FramedSurface.support,
        ←t.injectiveImmersion.inj.image_sdiff_subset (axisGraph_sub t.base P)]
    ext
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, w⟩, ⟨u, j⟩, rfl⟩
      cases j
      exact ⟨_, u, rfl⟩
    rintro ⟨x, i, rfl⟩;exact ⟨(x, 0), ⟨i, rfl⟩, rfl⟩
 have u := axisGraph_sub t.base P
 refine compresses_of_radial t.isCompact_support ((isCompact_axisGraph _ f).image_of_continuousOn
     (t.cont.mono u))
    (image_mono u) ((radialSurface_injectiveRegularOn _ v).compWith t.regular (radialSurface_map _ v)) ?_ k
 intro z i
 have G := (radialSurface_injectiveRegularOn _ v).smoothAt _ i
 have E := image_mem_iff t.regular t.base.isCompact_zeroSection (radialSurface_map _ v i)
 rw [FramedSurface.support_eq]

 have d : ContinuousAt (fun y => (radialMap y).1) z :=
   (radialMap_injectiveRegularOn.smoothAt _ i.1.1).cont.fst
 filter_upwards[G.cont.eventually E,
    d.eventually (t.base.finite_punctures.isClosed.isOpen_compl.eventually_mem (radialMap_mem t.base v i).1),
    (continuousAt_snd.fst.eventually (f.isClosed.isOpen_compl.eventually_mem i.2.1)),
    continuousAt_fst.eventually (lt_mem_nhds i.1.1)]
    with y e j h g

 have q : PuncturedDisk.radialChart t.base (radialMap y).1 ∈ t.base.surfaceRegion ↔ y.1 ≤ 1 :=
    (t.base.radialChart_mem_iff j).2.1.trans (by rw [show ‖(radialMap y).1‖ = _ from norm_ofPolar (q := (y.2.1, y.1)) g.le])
 exact e.trans (and_congr q (and_iff_right h).symm)

lemma axes_eq_union : t.embedding '' t.base.axes = ⋃i, exit t i := by
 simp_rw[exit, FramedLoop.image_eq_range, t.circle_exit, range_comp]
 ext
 refine ⟨?_, ?_⟩
 · rintro ⟨x, d, rfl⟩
   obtain ⟨_, p, r, u, e⟩ := t.base.axes_iff.mp d
   exact mem_iUnion.mpr ⟨(⟨_, p⟩, r), _, ⟨_, e⟩, rfl⟩
 intro h
 obtain ⟨⟨p, r⟩, x, ⟨u, j⟩, v⟩ := mem_iUnion.mp h
 exact ⟨_, t.base.axes_iff.mpr ⟨_, p.prop, r, u, j⟩, v⟩

lemma boundary_mem {x : UnitCircle} : C.boundaryLoop x ∈ radialSegment C x := by
 have u := C.planarRegion_subset (C.planarRegion_side (mem_unitCircleSet.mpr (UnitSphere.unit x)))
 have v:ray x 1=x.val:=by simp[ray]
 change C.planarChart x.val ∈ _
 exact C.radialChart_openPlane u ▸ v ▸ mem_radialSegment C (x := x) one_mem_timeInterval
   (v ▸ C.notMem_punctures_of_openPlane u)

theorem surface_spine_exists : SurfaceSpineExistence := by
 intro t M h f
 let P := insert 1 (direction '' t.base.punctures ∪ t.root.circle ⁻¹' M)
 have p : P.Finite :=
   ((t.base.finite_punctures.image _).union (f.preimage t.root.injective_circle.injOn)).insert 1
 have n : radialGraph t.base P ⊆ t.base.surfaceRegion := radialGraph_sub ..
 refine ⟨_, (isCompact_radialGraph _ p).image_of_continuousOn (t.cont.mono n),
    radialGraph_absorbable p, ?_, ?_, ?_⟩
 · rw[t.root.image_eq_range] at h
   intro x m
   obtain ⟨z, rfl⟩ := h m
   exact ⟨_, mem_iUnion₂.mpr ⟨z, Or.inr (Or.inr m), boundary_mem t.base⟩, rfl⟩

 · have j := (radialGraph_constantIndex _ p).image t.embedding
   rw[t.injectiveImmersion.inj.image_inter n (t.base.axes_in.trans sdiff_subset),
       axes_eq_union] at j
   exact fun i => j.subset (inter_subset_inter_right _ (subset_iUnion _ i))
 have k := compresses_to_graph t p (fun _ v => Or.inr (Or.inl v)) (mem_insert ..)
 rw [axisGraph, image_union, axes_eq_union] at k
 exact k

theorem grope_spine_exists : GropeThickening.GropeSpineExistence :=
  grope_spine_of_surface surface_spine_exists compressible_root

end

end OAI.Geometry.DifferentialTopology.Surgery.GraphNeighborhood
