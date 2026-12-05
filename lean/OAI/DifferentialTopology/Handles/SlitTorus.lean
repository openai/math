module

public import OAI.DifferentialTopology.Handles.ExtendFramedGerm
public import OAI.DifferentialTopology.IncreasingExtensions

namespace OAI

@[expose] public section

/-! Smooth compactification of the slit torus (outside its seams first). -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

lemma exists_radial_blowup_profile :
    ∃ r : ℝ → ℝ, (∀ x ∈ Ioo (0 : ℝ) 1, IncreasingAt r x ∧ 0<r x) ∧
       r =ᶠ[𝓝 0] id ∧ r =ᶠ[𝓝 1] fun x=>(1-x)⁻¹ :=by
 obtain ⟨b, s, i, j⟩ := increasingAt_pair (f := fun x => (1+x)⁻¹ * x) (x := 0) (g := fun y => (2-y)⁻¹) (y := 1)
      (show IncreasingAt _ _ from ⟨by fun_prop (disch := norm_num), by have : (1 : ℝ)+0 ≠ 0 := (by norm_num); simp [differentialProc, tangentProjection_eq_id]⟩)
      (show IncreasingAt _ _ from ⟨by fun_prop (disch := norm_num), by have : (2 : ℝ)-1 ≠ 0 := (by norm_num); simp [differentialProc, tangentProjection_eq_id]⟩)
      zero_lt_one (by norm_num)
 refine ⟨(fun y => (1-y)⁻¹*y) ∘ ⇑b,?_,?_,?_⟩
 · have b0 : b 0 = 0 := by simpa using i.eq_of_nhds
   have b1 : b 1 = 1 := by norm_num [j.eq_of_nhds]
   intro x h
   have t : b x ∈ Ioo (0 : ℝ) 1 := ⟨b0 ▸ s.increasing h.1, b1 ▸ s.increasing h.2⟩
   have u : 0<1-b x := sub_pos.mpr t.2
   refine ⟨(s.increasingAt _).join ⟨by fun_prop (disch := positivity),?_⟩, mul_pos (inv_pos.mpr u) t.1⟩
   have : 1-b x ≠ 0 := u.ne'
   simp [differentialProc, tangentProjection_eq_id]
   exact add_pos (inv_pos.mpr u) (mul_pos t.1 (by positivity))

 · filter_upwards [i, eventually_gt_nhds (by norm_num : (-1 : ℝ)<0)] with x e p
   simp only [comp_apply, e, id]
   have q : 1+x ≠ 0 := by linarith
   have v : 1-(1+x)⁻¹*x ≠ 0 := by field_simp; ring_nf; simp_all
   field_simp
   ring
 filter_upwards [j, eventually_lt_nhds (one_lt_two : (1 : ℝ)<2)] with x e p
 simp only [comp_apply, e]
 have q : 2-x ≠ 0 := by linarith
 field_simp
 ring

def torusSlit : Set twoTorus := {x|x.2 = 1}
def cylinderParam (u : unitCircle ×ℝ) : twoTorus := (u.1, circleParam u.2)
@[simp] lemma cylinderParam_coordinateCircle (v) : cylinderParam (v, 0) = TorusFactor.first.coordinateCircle v := by simp [cylinderParam]
def slitDomain : Set twoTorus := torusChartSource \ torusSlit

def radialSphereChart (r : ℝ → ℝ) : twoTorus → modelSphere :=
  splitSphere.stereographic ∘ fromPolar ∘ Prod.map id (r ∘ argumentLift 0)

structure SlitChart (j : twoTorus → modelSphere) : Prop where
   chart : DiffeoOn j torusSlitᶜ
   avoids : ∀ x ∈ torusSlitᶜ, j x ≠ splitSphere.pole ∧ j x ≠ splitSphere.reflect.pole
   positiveEnd : ∀ᶠt in 𝓝 (0:ℝ),∀u:unitCircle,0<t → j (cylinderParam (u,t))=splitSphere.stereographic (t • u.val)
   negativeEnd: ∀ᶠt in 𝓝 (0:ℝ),∀u:unitCircle,t<0 → j (cylinderParam (u,t))=splitSphere.reflect.stereographic (-t • u.val)

lemma exists_slitChart : ∃ j, SlitChart j := by
 obtain ⟨r, m, i, k⟩ := exists_radial_blowup_profile
 have r0 : r 0 = 0 := i.eq_of_nhds
 let q := fun u : unitCircle => u ≠ 1
 let w {v : unitCircle} (n : q v) : v ≠ circleParam 0 := by simpa using n
 have a {v} (n : q v) : argumentLift 0 v ∈ Ioo (0 : ℝ) 1 := by simpa using argumentLift_gt (w n)

 have b : DiffeoOn (Prod.map (id : unitCircle → unitCircle) (r ∘ argumentLift 0)) torusSlitᶜ := by
    refine ⟨fun x n => LocalDiffeoAt.prodMap (LocalDiffeoAt.id _) ((localDiffeoAt_argumentLift (w n)).join (m _ (a n)).1.localDiffeoAt),?_⟩
    intro x n y t e
    have l := congrArg Prod.fst e
    exact Prod.ext l (by
      rw [←circleParam_argumentLift (a := 0) (z := x.2),←circleParam_argumentLift (a := 0) (z := y.2),
        (IncreasingAt.diffeoOn (convex_Ioo _ _) (fun _ h => (m _ h).1)).injOn (a n) (a t) (congrArg Prod.snd e)])
 refine ⟨radialSphereChart r, (b.join ((diffeoOn_fromPolar ℂ).join splitSphere.diffeoOn_stereographic (mapsTo_univ ..))
              (fun _ h => (m _ (a h)).2)),?_,?_,?_⟩
 · intro x n
   have t := norm_fromPolar (q := (x.1, r (argumentLift 0 x.2))) (m _ (a n)).2.le
   rw [←splitSphere.zero_stereographic]
   exact ⟨fun h => norm_pos_iff.mp (t.symm ▸ (m _ (a n)).2) (splitSphere.stereographic_inj h), splitSphere.stereographic_ne _⟩
 · filter_upwards [i, eventually_lt_nhds (zero_lt_one : (0 : ℝ)<1)] with t e p u h
   simp [radialSphereChart, cylinderParam, fromPolar, argumentLift_circleParam (show t ∈ Ico (0 : ℝ) (0+1) by simpa using And.intro h.le p), e]
 have s : Tendsto (fun t => 1+t) (𝓝 (0 : ℝ)) (𝓝 1) := by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add 1
 filter_upwards [s.eventually k, eventually_gt_nhds (by norm_num : (-1 : ℝ)<0)] with t e p u h

 have e': argumentLift 0 (circleParam t) = 1+t := by rw [←one_mul (circleParam t),←circleParam_one,←circleParam_add, argumentLift_circleParam ⟨by linarith, by linarith⟩]
 have g : -t • u.val ≠ 0 := smul_ne_zero (neg_ne_zero.mpr h.ne) (unitSphere.ne _)
 rw [←splitSphere.reflect.reflect_stereographic g, inversion_smul]
 simp[radialSphereChart, cylinderParam, fromPolar, e', e, sphereInversion]

lemma preconnected_modelSphere : IsPreconnected (univ : Set modelSphere) := by
 have a {q : OrthogonalSplit (euclidean 3) ℂ ℝ} : IsPreconnected (range q.stereographic) := by
   rw [←image_univ]
   exact isPreconnected_univ.image _ q.diffeoOn_stereographic.cont
 have m : splitSphere.stereographic 1 = splitSphere.reflect.stereographic 1 := by simpa [sphereInversion] using (splitSphere.reflect_stereographic (v := 1) one_ne_zero).symm
 have h := (a (q := splitSphere)).union' ⟨_, mem_range_self 1, m.symm ▸ mem_range_self (f := splitSphere.reflect.stereographic) 1⟩
    (a (q := splitSphere.reflect))
 have t : range splitSphere.stereographic ∪ range splitSphere.reflect.stereographic = univ := by
   refine eq_univ_iff_forall.mpr fun x => or_iff_not_imp_left.mpr ?_
   intro i
   rw [splitSphere.range_stereographic] at i
   rw[mem_singleton_iff.mp (notMem_compl_iff.mp i),←splitSphere.reflect.zero_stereographic]
   exact mem_range_self 0
 exact t ▸ h

lemma exists_sphere_diffeomorphism_of_sign (t : ℤˣ) :
 ∃ d : modelSphere → modelSphere, IsDiffeomorphism d ∧ ∀ x, orientationSign modelOrientation modelOrientation d x = t := by
 rcases Int.units_eq_one_or t with rfl|rfl
 · exact ⟨id, ⟨LocalDiffeoAt.id, bijective_id⟩, orientationSign_id modelOrientation⟩
 obtain ⟨b, g⟩ := flip_det (E := euclidean 3)
 refine ⟨sphereIsometry b, ⟨fun x => (inverseGerms_sphereIsometry b x).localDiffeoAt,?_, fun x => ⟨_, (inverseGerms_sphereIsometry b.symm x).leftInverse_apply⟩⟩,?_⟩
 · exact LeftInverse.injective (fun x => (inverseGerms_sphereIsometry b x).leftInverse_apply)
 intro x
 rw [modelOrientation, orientationSign_sphereIsometry]
 exact detSign_minus g

lemma SlitChart.straighten_disk_chart {j} (q : SlitChart j) :
 ∃ d : modelSphere → modelSphere, IsDiffeomorphism d ∧ EqOn (d ∘ j ∘ diskInTorus) splitSphere.reflect.stereographic (closedDisk 2) := by
 have h := diffeoOn_diskInTorus.join q.chart (fun z p => (diskInTorus_avoids_axes (closedDisk_mem.mp p)).2)
 have b := splitSphere.reflect.diffeoOn_stereographic.mono (subset_univ (closedDisk 2))
 let f := j ∘ diskInTorus
 obtain ⟨d, s, e⟩ := exists_sphere_diffeomorphism_of_sign (orientationSign (.std ℂ) modelOrientation f 0 * orientationSign (.std ℂ) modelOrientation splitSphere.reflect.stereographic 0)
 have m : 0 ∈ (closedDisk 2) := by simp
 have a := h.join (s.diffeoOn univ) (mapsTo_univ ..)
 obtain ⟨l, t, _, g⟩ := move_starConvex (isCompact_closedDisk _) ((convex_closedBall 0 2).starConvex m)
    m a b preconnected_modelSphere univ_mem (mapsTo_univ ..) (mapsTo_univ ..) modelOrientation (by
      rw [← orientationSign_read _ (a.localDiffeoAt _ m),← orientationSign_read _ (b.localDiffeoAt _ m), orientationSign_join _ modelOrientation _ (h.localDiffeoAt _ m) (s.localDiffeoAt _), e,←mul_assoc, Int.units_mul_self, one_mul])
 exact ⟨_, s.join t.diffeo, fun _ p => (g.filter_mono (nhds_le_nhdsSet p)).eq_of_nhds⟩

structure SlitCompactification where
    chart : twoTorus → ℂ
    positiveSide : ℂ → ℂ
    negativeSide : ℂ → ℂ
    positiveSmooth : LocalDiffeoAt positiveSide 0
    negativeSmooth : LocalDiffeoAt negativeSide 0
    distinct : positiveSide 0 ≠ negativeSide 0
    contained : ‖positiveSide 0‖< 1/2 ∧ ‖negativeSide 0‖<1/2
    embedding : DiffeoOn chart slitDomain
    mapsTo : ∀ x ∈ slitDomain, ‖chart x‖<2 ∧ chart x ≠ positiveSide 0 ∧ chart x ≠ negativeSide 0
    center : ∀ y ∈ openSeamAnnulus, chart (diskInTorus y) = sphereInversion y
    positive_eq : ∀ᶠt in 𝓝 (0:ℝ),∀u:unitCircle,0<t → chart (cylinderParam (u,t))=positiveSide (t • u.val)
    negative_eq : ∀ᶠt in 𝓝 (0:ℝ),∀u:unitCircle,t<0 → chart (cylinderParam (u,t))=negativeSide (-t • u.val)

-- image control lemma
lemma projection_bound_off_reflected_disk {x : modelSphere} {r s : ℝ} (hp : 0<s) (iq : r = s⁻¹)
    (b : x ∉ splitSphere.reflect.stereographic '' closedDisk r) :
    x ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection x‖<s := by
 subst r
 have n : x ≠ splitSphere.reflect.pole := fun h => b ⟨0, by simp [hp.le], splitSphere.reflect.zero_stereographic.trans h.symm⟩
 refine ⟨n, lt_of_not_ge fun h => b ⟨sphereInversion (splitSphere.projection x), closedDisk_mem.mpr ?_,?_⟩⟩
 · rw [norm_inversion]; exact inv_le_inv₀ (hp.trans_le h) hp |>.mpr h
 rw[splitSphere.reflect_stereographic (norm_pos_iff.mp (hp.trans_le h)), splitSphere.stereographic_projection n]

instance : Nonempty SlitCompactification := by
 obtain ⟨j, h⟩ := exists_slitChart
 obtain ⟨d, s, e⟩ := h.straighten_disk_chart
 have r {x} (p : x ∈ slitDomain) : d (j x) ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection (d (j x))‖<2 := by
    apply projection_bound_off_reflected_disk (r := 1/2) (by norm_num) (by norm_num)
    rintro ⟨y, m, t⟩
    have u := closedDisk_mem.mp m
    have g := s.bijective.1 ((e (closedDisk_mem.mpr (u.trans (by norm_num)))).trans t)
    exact p.1 ⟨_, m, h.chart.injOn ((diskInTorus_avoids_axes (u.trans (by norm_num))).2) p.2 g⟩

 have atPole (w : modelSphere) (g :∀ x ∈ torusSlitᶜ, j x ≠ w) :
    d w ≠ splitSphere.reflect.pole ∧ ‖splitSphere.projection (d w)‖<1/2 := by
   apply projection_bound_off_reflected_disk (r := 2) (by norm_num) (by norm_num)
   rintro ⟨y, m, t⟩
   exact g _ ((diskInTorus_avoids_axes (closedDisk_mem.mp m)).2) (s.bijective.1 ((e m).trans t))
 have a := atPole _ (fun x i => (h.avoids x i).1)
 have b := atPole (splitSphere.reflect.stereographic 0) (fun x i t => (h.avoids x i).2 (t.trans splitSphere.reflect.zero_stereographic))

 let f := splitSphere.projection ∘ d
 have l {x y} (u : d x ≠ splitSphere.reflect.pole) (v : d y ≠ splitSphere.reflect.pole) (g : f x = f y) : x = y :=
   s.bijective.1 ((splitSphere.stereographic_projection u).symm.trans ((congrArg splitSphere.stereographic g).trans (splitSphere.stereographic_projection v)))
 have japple {x} (u : d x ≠ splitSphere.reflect.pole) : LocalDiffeoAt f x := (s.localDiffeoAt _).join (splitSphere.localDiffeoAt_projection u)
 rw [← splitSphere.zero_stereographic] at a
 refine ⟨⟨f ∘ j, f ∘ splitSphere.stereographic, f ∘ splitSphere.reflect.stereographic,
    (splitSphere.inverseGerms_stereographic _).localDiffeoAt.join (japple a.1),
    (splitSphere.reflect.inverseGerms_stereographic _).localDiffeoAt.join (japple b.1),
    fun g => splitSphere.stereographic_ne _ ((l a.1 b.1 g).trans splitSphere.reflect.zero_stereographic),
    ⟨a.2, b.2⟩,
    ⟨fun x p => (h.chart.localDiffeoAt x p.2).join (japple (r p).1),
      fun x p y q b => h.chart.injOn p.2 q.2 (l (r p).1 (r q).1 b)⟩,
    fun x p => ⟨(r p).2,
       fun g => (h.avoids _ p.2).1 ((l (r p).1 a.1 g).trans splitSphere.zero_stereographic),
       fun g => (h.avoids _ p.2).2 ((l (r p).1 b.1 g).trans splitSphere.reflect.zero_stereographic)⟩,
    ?_,

    h.positiveEnd.mono fun _ i u t => congrArg f (i u t),
    h.negativeEnd.mono fun _ i u t => congrArg f (i u t)⟩⟩
 intro x p
 have n := closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus p)
 exact (congrArg splitSphere.projection (e (closedDisk_mem.mpr p.2.le))).trans (by rw[← splitSphere.reflect.reflect_stereographic n, splitSphere.reflect_reflect]; exact splitSphere.projection_stereographic _)

end DifferentialTopology.Handles

end

end

end OAI
