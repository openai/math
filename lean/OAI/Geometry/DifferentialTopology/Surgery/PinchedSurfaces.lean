import OAI.Geometry.DifferentialTopology.Surgery.FramedSurfaces

/-!
Collapse the slits in the inserted tori to pairs of marked points on the sphere. Away from the slits
the collapse map is injective and regular.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {d : ℂ→ComplexPlanePair} {g : ChartMap}

lemma frame_cap
    (e : ∀x ∈ unitCircleSet, ThickeningAt g d x)
    (u : ∀x ∈ closedUnitDisk, ImmersionAt d x) :
    ∃ (a : UnitCircle→UnitCircle) (h : ChartMap), (∀x, SmoothAt a x) ∧
      (∀x ∈ closedUnitDisk, ThickeningAt h d x) ∧ AgreesNearCircle h (g∘twistNormal a) := by
 obtain ⟨w, p⟩ := exists_thickening u
 have m (x : UnitCircle) : SmoothAt (normalTransition g w) x.val :=
   (e _ x.prop).normalTransition_smoothAt (p _ (circle_mem_disk x))
 obtain ⟨a, y, -, M, l, r⟩ :=
   homotopy_rotation (B := normalTransition g w ∘ (Subtype.val : UnitCircle→ℂ))
     (C := fun _ => 1) isOpen_upperArc upperArc_nonempty
    (continuous_iff_continuousAt.mpr fun x => (m x).cont.comp continuous_subtype_val.continuousAt)
    continuous_const (fun x => (e _ x.prop).invert (p _ (circle_mem_disk x))) (fun _ => invertible_one _)
 let v := g ∘ twistNormal a
 let A := rotation ∘ a ∘ (direction : ℂ→UnitCircle)
 have q : ∀x ∈ unitCircleSet, ThickeningAt v d x := by
    intro x i
    have n : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne (mem_unitCircleSet.mp i) one_ne_zero)
    exact (e _ i).reframe (M := A) (by unfold A;fun_prop) (invertible_rotation _)

 have k :
     DifferentialTopology.HomotopicOn (normalTransition v w) (fun _ => M)
       (unitCircleSet∩closedUnitDisk) (invertibles ℂ ℂ) := by
   let arg : ContinuousOn (direction : ℂ→UnitCircle) (unitCircleSet∩closedUnitDisk) := fun _ i =>
      (SmoothAt.direction_smoothAt (UnitSphere.coe_ne_zero (⟨_, i.1⟩ : UnitCircle))).cont.continuousWithinAt
   refine (r.precomp arg (mapsTo_univ ..)).congr ?_ (fun _ _ => rfl)
   intro x i
   rw[←(e x i.1).normalTransition_comp (p _ i.2),
        show v = reframe g A from rfl, (e _ i.1).normalTransition_reframe A, comp_apply, comp_apply]
   have n:(direction x).val=x:=by rw[←scale_direction x,show direction (‖x‖ • _)=direction x by rw[scale_direction],
         mem_unitCircleSet.mp i.1, one_smul]
   rw[n];rfl

 obtain ⟨h, m, s, _⟩ :=
   thickeningAt_handle isCompact_closedUnitDisk p isCompact_unitCircleSet q
     (mem_invertibles.mp l) k.swap
 exact ⟨_, h, y, m, mem_nhdsSet_iff_forall.mpr (by rintro _ ⟨x, rfl⟩;exact s _ x.prop)⟩

variable {C : PuncturedDisk}

lemma empty_patches (e : C.patches=∅) :
    C.openPlane = univ ∧ C.planarRegion = closedUnitDisk ∧ C.surfaceRegion =
      C.planarChart '' closedUnitDisk := by
  simp [PuncturedDisk.openPlane, PuncturedDisk.omitPatches, PuncturedDisk.planarRegion,
      PuncturedDisk.closedPlane, PuncturedDisk.surfaceRegion, PuncturedDisk.torusRegion, e]

lemma empty_framedSurface
    (q : InjectiveRegularOn g (zeroSection closedUnitDisk)) :
    ∃t : FramedSurface, t.base.patches=∅ ∧ AgreesNearCircle t.root.chart g ∧ t.support =
      g '' zeroSection closedUnitDisk := by
 let C := PuncturedDisk.empty
 have w := empty_patches (C := C) rfl
 have d : InjectiveRegularOn C.entrance univ :=
   by convert! (C.regular_planarChart.mono w.1.ge).prodMap (InjectiveRegularOn.id univ); ext; simp
 let f := g ∘ invFunOn C.entrance univ
 have e : f∘C.entrance = g := funext fun _ => congr_arg _ (d.inj.leftInvOn_invFunOn trivial)
 have z : C.entrance '' zeroSection closedUnitDisk = C.zeroSection := by
   simp [PuncturedDisk.zeroSection, w.2.2, PuncturedDisk.entrance, zeroSection, prodMap_image_prod]
 have r : InjectiveRegularOn f C.zeroSection := by
    rw[←z]
    constructor
    · rintro _ ⟨x, m, rfl⟩
      exact RegularAt.of_comp_regular (f := C.entrance) ((e ▸ q).regularAt x m)
        (d.regularAt x trivial)
    rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ h; exact congr_arg _ ((e ▸ q).inj m n h)

 let y : DiskCap g univ := ⟨q.regularAt, by simp⟩
 let t : FramedSurface := ⟨C, f, r, e.symm ▸ y.untwisted, fun _ _ _ => 1, by simp [C, PuncturedDisk.empty], by simp [C, PuncturedDisk.empty]⟩
 exact ⟨t, rfl, e ▸ AgreesNearCircle.rfl, t.support_eq.trans
   (show f '' C.zeroSection=_ by rw[←z,←image_comp, e])⟩

lemma exists_framed_cap (u : InjectiveImmersionOn d closedUnitDisk)
    (e : ∀x ∈ unitCircleSet, ThickeningAt g d x) :
    ∃a : UnitCircle→UnitCircle, (∀v, SmoothAt a v) ∧ Untwisted (g∘twistNormal a) ∧
      ∃t : FramedSurface, t.base.patches=∅ ∧ AgreesNearCircle t.root.chart (g∘twistNormal a) ∧
        t.support = d '' closedUnitDisk := by
 obtain ⟨a, h, y, m, w⟩ := frame_cap e u.immersionAt
 obtain ⟨t, n, r, z⟩ := empty_framedSurface (thickeningAt_injectiveRegularOn m u.inj)
 have l := r.chain w
 have : h '' zeroSection closedUnitDisk = d '' closedUnitDisk := by
   ext
   refine ⟨?_, ?_⟩
   · rintro ⟨⟨_, _⟩, ⟨b, rfl⟩, rfl⟩; exact ⟨_, b, (m _ b).apply_zero.symm⟩
   rintro ⟨x, b, rfl⟩;exact ⟨(x, 0), ⟨b, rfl⟩, (m x b).apply_zero⟩
 exact ⟨a, y, l.sym.left_untwisted, t, n, l, z.trans this⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Extend a prescribed thickening along a torus curve. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk
variable (C : PuncturedDisk)
variable {p : DiskPatch} {a b : C.Surface × ℂ→ComplexPlanePair} {f : C.Surface→ComplexPlanePair}
variable {R : Set C.Surface}

lemma interpolate_on_axis
    (h : ∀v, ThickeningAt a f v)
    (i : p ∈ C.patches) (r : TorusAxis)
    (c : ∀v, ThickeningAt b f (C.axisLoop p r v))
    (s : detSign (normalTransition b a (C.axisLoop p r 1)) = 1)
    (k : IsCompact R) (n : R ⊆ C.sphereChart '' C.openSpherePart ∪ C.axes)
    (l : Disjoint R (C.torusChart p '' OpenPuncturedTorus)) :
    ∃w : C.Surface × ℂ→ComplexPlanePair, (∀v, ThickeningAt w f v) ∧
      (∀v ∈ R, w=ᶠ[𝓝 (v, 0)]a) ∧
      ∀v, w=ᶠ[𝓝 (C.axisLoop p r v, 0)] b := by
 let g := C.axisLoop p r
 let V := rotation_loop (A := normalTransition b a ∘ g)
   (continuous_iff_continuousAt.mpr fun x =>
     ((c x).normalTransition_smoothAt (h _)).cont.comp ((C.axisLoop_injectiveImmersionOn i r).immersionAt _ trivial).smoothAt.cont)
   (fun x => (c x).invert (h _)) s isOpen_upperArc upperArc_nonempty
 obtain ⟨j, t, m, e⟩ := V
 obtain ⟨u, d, z, v, o⟩ := C.modify_near_axis i r t m
 let U := rotation ∘ u
 have E {x} (y : x ∈ R) : U x = 1 := by
   refine Eq.trans (congr_arg rotation (show u x = 1 from ?_)) rotation_one
   rcases n y with ⟨_,i',rfl⟩|d
   · exact (v _ i').eq_of_nhds

   obtain ⟨q, m, j, w, rfl⟩ := C.axes_iff.mp d
   have t' : p ≠ q :=
     fun e => disjoint_left.mp l y (e ▸ ⟨_, puncturedTorus_sub (axes_sub (arc_axes j w)), rfl⟩)
   exact (o q m j (Or.inl t') w).eq_of_nhds

 have x : IsCompact (range g) :=
   isCompact_range (continuousOn_univ.mp (C.axisLoop_injectiveImmersionOn i r).cont)
 have y:Disjoint R (range g):=l.mono_right (by rintro _ ⟨h,rfl⟩; exact
     ⟨_, puncturedTorus_sub (axes_sub (arc_axes _ h)), rfl⟩)
 obtain ⟨D, F, G⟩ := glue_germs (f := a) (g := b)
   (k.prod (isCompact_singleton (x := (0 : ℂ)))) (x.prod (isCompact_singleton (x := (0 : ℂ))))
   (fun _ j => (disjoint_left.mp y j.1.1 j.2.1).elim)
 let A := fun z (v : z ∈ R) => F.filter_mono (nhds_le_nhdsSet (show (z, 0) ∈ _ from ⟨v, rfl⟩))
 let B := fun v => G.filter_mono (nhds_le_nhdsSet (show (g v, 0) ∈ _
       from ⟨mem_range_self _, rfl⟩))

 have q :
     DifferentialTopology.HomotopicOn U (normalTransition D a) (R∪range g) (invertibles _ _) := by
   apply HomotopicOn.disj k x y
   · exact ((HomotopicOn.refl (f := fun _ => 1) continuousOn_const
           (fun _ _ => invertible_one _))).congr
         (fun _ g => E g) fun _ i => (normalTransition_congr_left (A _ i) a).trans ((h _).normalTransition_self)
   have pg := C.axisLoop_injectiveImmersionOn i r
   rw [←z, show rotation ∘ u ∘ C.axisLoop p r = U∘g from rfl] at e
   rw [←image_univ]
   have ⟨inv, m, l⟩ := inv_comp isCompact_univ pg.cont pg.inj
   refine (e.swap.precomp inv m).congr (fun x i => congr_arg U (l i))
       (fun x i => (congr_arg (normalTransition D a) (l i)).trans (normalTransition_congr_left (B _) a))

 have o : ∀u ∈ R∪range g, ThickeningAt D f u := by
   rintro _ (w|⟨j,rfl⟩)
   · exact (h _).congr (A _ w)
   exact (c j).congr (B j)

 obtain ⟨_, T, Q⟩ := HomotopicOn.extend isCompact_univ (k.union x)
     (show ContinuousOn U univ from fun _ _ => ((d _).compWith (rotation_smoothAt _)).cont.continuousWithinAt) invertibles_open (v := fun _ _ => invertible_rotation _) (fun _ _ => rfl) q
 obtain ⟨w, I, Y, _⟩ :=
   thickeningAt_extend isCompact_univ (k.union x) (fun x _ => h x) o T.swap.cont
     T.swap.maps (Q.mono inter_subset_right)
 exact ⟨w,fun v=>I v trivial,fun v i=>(Y _ <| Or.inl i).trans (A _ i),
   fun y => (Y _ (Or.inr (mem_range_self _))).trans (B y)⟩

lemma interpolate_up_to_reflection
    (h : ∀v, ThickeningAt a f v)
    (i : p ∈ C.patches) (r : TorusAxis)
    (c : ∀v, ThickeningAt b f (C.axisLoop p r v))
    (k : IsCompact R) (n : R ⊆ C.sphereChart '' C.openSpherePart ∪ C.axes)
    (l : Disjoint R (C.torusChart p '' OpenPuncturedTorus)) :
    ∃M ∈ ({1, Complex.conjCLE.toContinuousLinearMap} : Set (ℂ→L[ℝ] ℂ)), ∃w : C.Surface ×
      ℂ→ComplexPlanePair,
      (∀v, ThickeningAt w f v) ∧
      (∀v ∈ R, w=ᶠ[𝓝 (v, 0)]a) ∧
      ∀v, w=ᶠ[𝓝 (C.axisLoop p r v, 0)] reframe b (fun _ => M) := by
 rcases Int.units_eq_one_or (detSign (normalTransition b a (C.axisLoop p r 1))) with e|e
 · exact ⟨1, .inl rfl, C.interpolate_on_axis h i r c e k n l⟩
 refine ⟨_, .inr rfl, C.interpolate_on_axis h i r
   (fun v => (c v).reframe (SmoothAt.away ..) ContinuousLinearMap.isInvertible_equiv) ?_ k n l⟩
 rw [← (c 1).normalTransition_comp (h _), (c 1).normalTransition_reframe,
    detSign_comp ((c 1).invert (h _)) ContinuousLinearMap.isInvertible_equiv,
    e, detSign_conj, Int.units_mul_self]

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Smooth compactification of the slit torus (outside its seams first). -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

private lemma exists_radial_profile :
    ∃r : ℝ→ℝ, (∀x ∈ Ioo (0 : ℝ) 1, IncreasingAt r x ∧ 0 < r x) ∧
       r =ᶠ[𝓝 0] id ∧ r =ᶠ[𝓝 1] fun x => (1-x)⁻¹ := by
 obtain ⟨b, s, i, j⟩ :=
   increasingAt_pair (f := fun x => (1+x)⁻¹ * x) (x := 0) (g := fun y => (2-y)⁻¹) (y := 1)
      (show IncreasingAt _ _ from ⟨by fun_prop (disch := norm_num), by have : (1 : ℝ)+0 ≠ 0 := (by norm_num); simp [ambientDerivProc, tangentProj_euclidean]⟩)
      (show IncreasingAt _ _ from ⟨by fun_prop (disch := norm_num), by have : (2 : ℝ)-1 ≠ 0 := (by norm_num); simp [ambientDerivProc, tangentProj_euclidean]⟩)
      zero_lt_one (by norm_num)
 refine ⟨(fun y => (1-y)⁻¹*y) ∘ ⇑b, ?_, ?_, ?_⟩
 · have b0:b 0=0:=by simpa using i.eq_of_nhds
   have b1:b 1=1:=by norm_num [j.eq_of_nhds]
   intro x h
   have t : b x ∈ Ioo (0 : ℝ) 1 := ⟨b0 ▸ s.increasing h.1, b1 ▸ s.increasing h.2⟩
   have u : 0 < 1-b x := sub_pos.mpr t.2
   refine ⟨(s.increasingAt _).compWith ⟨by fun_prop (disch := positivity), ?_⟩,
       mul_pos (inv_pos.mpr u) t.1⟩
   have : 1-b x ≠ 0 := u.ne'
   simp [ambientDerivProc, tangentProj_euclidean]
   exact add_pos (inv_pos.mpr u) (mul_pos t.1 (by positivity))

 · filter_upwards [i, eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with x e p
   simp only [comp_apply, e, id]
   have q:1+x≠0:=by linarith
   have v:1-(1+x)⁻¹*x≠0:=by field_simp;ring_nf;simp_all
   field_simp
   ring
 filter_upwards [j, eventually_lt_nhds (one_lt_two : (1 : ℝ) < 2)] with x e p
 simp only [comp_apply, e]
 have q:2-x≠0:=by linarith
 field_simp
 ring

def slit : Set TwoTorus:= {x|x.2=1}

def cylinderParam (u : UnitCircle ×ℝ) : TwoTorus := (u.1, circleParam u.2)

@[simp] lemma cylinderParam_arc (v): cylinderParam (v,0)=TorusAxis.first.loop v:=by simp [cylinderParam]

def cutTorus : Set TwoTorus := OpenPuncturedTorus \ slit

private def polarChart (r : ℝ→ℝ) : TwoTorus→SphereModel :=
  complexSplit.invStereo ∘ ofPolar ∘ Prod.map id (r∘angle 0)

structure SlitChart (j : TwoTorus→SphereModel) : Prop where
   regular : InjectiveRegularOn j slitᶜ
   avoids_poles : ∀x ∈ slitᶜ, j x ≠ complexSplit.pole ∧ j x ≠ complexSplit.negateRight.pole
   near_positive : ∀ᶠt in 𝓝 (0 : ℝ), ∀u : UnitCircle, 0 < t → j (cylinderParam (u, t)) = complexSplit.invStereo (t • u.val)
   near_negative : ∀ᶠt in 𝓝 (0 : ℝ), ∀u : UnitCircle, t < 0 → j (cylinderParam (u, t)) = complexSplit.negateRight.invStereo (-t • u.val)

lemma exists_slitChart : ∃j, SlitChart j := by
 obtain ⟨r, m, i, k⟩ := exists_radial_profile
 have r0 : r 0 = 0 := i.eq_of_nhds
 let q := fun u : UnitCircle => u ≠ 1
 let w {v:UnitCircle} (n:q v):v≠circleParam 0:= by simpa using n
 have a {v} (n:q v): angle 0 v∈Ioo (0:ℝ) 1:=by simpa using angle_gt (w n)

 have b : InjectiveRegularOn (Prod.map (id : UnitCircle→UnitCircle) (r ∘ angle 0)) slitᶜ := by
    refine ⟨fun x n => RegularAt.prodMap (RegularAt.id _) ((regularAt_angle (w n)).compWith
          (m _ (a n)).1.regularAt), ?_⟩
    intro x n y t e
    have l := congrArg Prod.fst e
    exact Prod.ext l (by
      rw [←circleParam_angle (a := 0) (z := x.2), ←circleParam_angle (a := 0) (z := y.2),
        (IncreasingAt.injectiveRegularOn (convex_Ioo _ _) (fun _ h => (m _ h).1)).inj (a n) (a t) (congrArg Prod.snd e)])
 refine ⟨polarChart r, (b.compWith ((injectiveRegularOn_ofPolar ℂ).compWith
         complexSplit.injectiveRegularOn_invStereo (mapsTo_univ ..))
              (fun _ h => (m _ (a h)).2)), ?_, ?_, ?_⟩
 · intro x n
   have t := norm_ofPolar (q := (x.1, r (angle 0 x.2))) (m _ (a n)).2.le
   rw [←complexSplit.zero_invStereo]
   exact ⟨fun h => norm_pos_iff.mp (t.symm ▸ (m _ (a n)).2) (complexSplit.invStereo_inj h),
       complexSplit.invStereo_ne _⟩
 · filter_upwards [i, eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)] with t e p u h
   simp [polarChart, cylinderParam, ofPolar, angle_circleParam (show t ∈
         Ico (0 : ℝ) (0+1) by simpa using And.intro h.le p), e]
 have s:Tendsto (fun t=>1+t) (𝓝 (0:ℝ)) (𝓝 1):=by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).const_add 1
 filter_upwards [s.eventually k, eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0)] with t e p u h

 have e':angle 0 (circleParam t)=1+t:=by rw [←one_mul (circleParam t),←circleParam_one,←circleParam_add,angle_circleParam ⟨by linarith,by linarith⟩]
 have g : -t • u.val ≠ 0 := smul_ne_zero (neg_ne_zero.mpr h.ne) (UnitSphere.coe_ne_zero _)
 rw [←complexSplit.negateRight.negateRight_invStereo g, inversion_smul]
 simp[polarChart, cylinderParam, ofPolar, e', e, inversion]

private lemma sphereParam : IsPreconnected (univ : Set SphereModel) := by
 have a{q : OrthogonalSplit (Euclidean 3) ℂ ℝ} : IsPreconnected (range q.invStereo) := by
   rw [←image_univ]
   exact isPreconnected_univ.image _ q.injectiveRegularOn_invStereo.cont
 have m:complexSplit.invStereo 1=complexSplit.negateRight.invStereo 1:=by simpa [inversion] using (complexSplit.negateRight_invStereo (v:=1) one_ne_zero).symm
 have h :=
   (a (q := complexSplit)).union' ⟨_, mem_range_self 1, m.symm ▸ mem_range_self
       (f := complexSplit.negateRight.invStereo) 1⟩
    (a (q := complexSplit.negateRight))
 have t : range complexSplit.invStereo ∪ range complexSplit.negateRight.invStereo = univ := by
   refine eq_univ_iff_forall.mpr fun x => or_iff_not_imp_left.mpr ?_
   intro i
   rw [complexSplit.range_invStereo] at i
   rw[mem_singleton_iff.mp (notMem_compl_iff.mp i), ←complexSplit.negateRight.zero_invStereo]
   exact mem_range_self 0
 exact t ▸ h

private lemma exists_sphere_diffeo_of_sign (t : ℤˣ) :
 ∃d : SphereModel→SphereModel, IsDiffeomorphism d ∧ ∀x, localSign modelOrientation modelOrientation
   d x = t := by
 rcases Int.units_eq_one_or t with rfl|rfl
 · exact ⟨id, ⟨RegularAt.id, bijective_id⟩, localSign_id modelOrientation⟩
 obtain ⟨b, g⟩ := exists_isometry_det_neg (E := Euclidean 3)
 refine ⟨sphereIsometry b, ⟨fun x => (smoothInverseAt_sphereIsometry b x).regularAt, ?_,
       fun x => ⟨_, (smoothInverseAt_sphereIsometry b.symm x).left_apply⟩⟩, ?_⟩
 · exact LeftInverse.injective (fun x => (smoothInverseAt_sphereIsometry b x).left_apply)
 intro x
 rw [modelOrientation, localSign_sphereIsometry]
 exact detSign_minus g

lemma SlitChart.align {j} (q : SlitChart j) :
 ∃d : SphereModel→SphereModel, IsDiffeomorphism d ∧ EqOn (d ∘ j ∘ torusPatch)
   complexSplit.negateRight.invStereo (complexDisk 2) := by
 have h :=
   injectiveRegularOn_torusPatch.compWith q.regular
     (fun z p => (axes_avoid (complexDisk_mem.mp p)).2)
 have b := complexSplit.negateRight.injectiveRegularOn_invStereo.mono (subset_univ (complexDisk 2))
 let f := j ∘ torusPatch
 obtain ⟨d, s, e⟩ :=
   exists_sphere_diffeo_of_sign (localSign (.std ℂ) modelOrientation f 0 *
       localSign (.std ℂ) modelOrientation complexSplit.negateRight.invStereo 0)
 have m:0∈(complexDisk 2):=by simp
 have a := h.compWith (s.injectiveRegularOn univ) (mapsTo_univ ..)
 obtain ⟨l, t, _, g⟩ :=
   isotopicOn_star_of_sign (isCompact_complexDisk _) ((convex_closedBall 0 2).starConvex m)
    m a b sphereParam univ_mem (mapsTo_univ ..) (mapsTo_univ ..) modelOrientation (by
      rw [← localSign_read _ (a.regularAt _ m), ← localSign_read _ (b.regularAt _ m), localSign_compWith _ modelOrientation _ (h.regularAt _ m) (s.regularAt _), e, ←mul_assoc, Int.units_mul_self, one_mul])
 exact ⟨_, s.compWith t.isDiffeomorphism, fun _ p => (g.filter_mono (nhds_le_nhdsSet p)).eq_of_nhds⟩

structure SlitCompactification where
    chart : TwoTorus→ℂ
    upper : ℂ→ℂ
    lower : ℂ→ℂ
    regular_upper : RegularAt upper 0
    regular_lower : RegularAt lower 0
    disjoint : upper 0 ≠ lower 0
    near_origin : ‖upper 0‖ < 1/2 ∧ ‖lower 0‖ < 1/2
    regular : InjectiveRegularOn chart cutTorus
    mapsTo : ∀x ∈ cutTorus, ‖chart x‖ < 2 ∧ chart x ≠ upper 0 ∧ chart x ≠ lower 0
    inversion_eq : ∀y ∈ openOverlapAnnulus, chart (torusPatch y) = inversion y
    near_upper : ∀ᶠt in 𝓝 (0 : ℝ), ∀u : UnitCircle, 0 < t → chart (cylinderParam (u, t)) = upper (t • u.val)
    near_lower : ∀ᶠt in 𝓝 (0 : ℝ), ∀u : UnitCircle, t < 0 → chart (cylinderParam (u, t)) = lower (-t • u.val)

private lemma stereo_mem {x : SphereModel} {r s : ℝ} (hp : 0 < s) (iq : r = s⁻¹)
    (b : x ∉ complexSplit.negateRight.invStereo '' complexDisk r) :
    x ≠ complexSplit.negateRight.pole ∧ ‖complexSplit.stereo x‖ < s := by
 subst r
 have n : x ≠ complexSplit.negateRight.pole :=
   fun h => b ⟨0, by simp [hp.le], complexSplit.negateRight.zero_invStereo.trans h.symm⟩
 refine ⟨n, lt_of_not_ge fun h => b ⟨inversion (complexSplit.stereo x), complexDisk_mem.mpr ?_, ?_⟩⟩
 · rw [norm_inversion];exact inv_le_inv₀ (hp.trans_le h) hp |>.mpr h
 rw[complexSplit.negateRight_invStereo (norm_pos_iff.mp (hp.trans_le h)),
     complexSplit.invStereo_stereo n]

instance : Nonempty SlitCompactification := by
 obtain ⟨j, h⟩ := exists_slitChart
 obtain ⟨d, s, e⟩ := h.align
 have r {x} (p : x ∈ cutTorus) :
     d (j x) ≠ complexSplit.negateRight.pole ∧ ‖complexSplit.stereo (d (j x))‖ < 2 := by
    apply stereo_mem (r := 1/2) (by norm_num) (by norm_num)
    rintro ⟨y, m, t⟩
    have u := complexDisk_mem.mp m
    have g := s.bij.1 ((e (complexDisk_mem.mpr (u.trans (by norm_num)))).trans t)
    exact p.1 ⟨_, m, h.regular.inj ((axes_avoid (u.trans (by norm_num))).2) p.2 g⟩

 have atPole (w : SphereModel)(g : ∀x ∈ slitᶜ, j x ≠ w) :
    d w ≠ complexSplit.negateRight.pole ∧ ‖complexSplit.stereo (d w)‖ < 1/2 := by
   apply stereo_mem (r := 2) (by norm_num) (by norm_num)
   rintro ⟨y, m, t⟩
   exact g _ ((axes_avoid (complexDisk_mem.mp m)).2) (s.bij.1 ((e m).trans t))
 have a := atPole _ (fun x i => (h.avoids_poles x i).1)
 have b :=
   atPole (complexSplit.negateRight.invStereo 0) (fun x i t => (h.avoids_poles x i).2
       (t.trans complexSplit.negateRight.zero_invStereo))

 let f := complexSplit.stereo ∘ d
 have l {x y}(u : d x ≠ complexSplit.negateRight.pole)(v : d y ≠ complexSplit.negateRight.pole)(g :
       f x = f y) :
     x = y :=
   s.bij.1 ((complexSplit.invStereo_stereo u).symm.trans ((congrArg complexSplit.invStereo g).trans (complexSplit.invStereo_stereo v)))
 have japple {x}(u : d x ≠ complexSplit.negateRight.pole) : RegularAt f x :=
   (s.regularAt _).compWith (complexSplit.regularAt_stereo u)
 rw [← complexSplit.zero_invStereo] at a
 refine ⟨⟨f∘j, f∘complexSplit.invStereo, f∘complexSplit.negateRight.invStereo,
    (complexSplit.smoothInverseAt_invStereo _).regularAt.compWith (japple a.1),
    (complexSplit.negateRight.smoothInverseAt_invStereo _).regularAt.compWith (japple b.1),
    fun g => complexSplit.invStereo_ne _ ((l a.1 b.1 g).trans complexSplit.negateRight.zero_invStereo),
    ⟨a.2, b.2⟩,
    ⟨fun x p => (h.regular.regularAt x p.2).compWith (japple (r p).1),
      fun x p y q b => h.regular.inj p.2 q.2 (l (r p).1 (r q).1 b)⟩,
    fun x p => ⟨(r p).2,
       fun g => (h.avoids_poles _ p.2).1 ((l (r p).1 a.1 g).trans complexSplit.zero_invStereo),
       fun g => (h.avoids_poles _ p.2).2 ((l (r p).1 b.1 g).trans complexSplit.negateRight.zero_invStereo)⟩,
    ?_,

    h.near_positive.mono fun _ i u t => congrArg f (i u t),
    h.near_negative.mono fun _ i u t => congrArg f (i u t)⟩⟩
 intro x p
 have n := closedOverlapAnnulus_ne (openOverlapAnnulus_closedOverlapAnnulus p)
 exact (congrArg complexSplit.stereo (e (complexDisk_mem.mpr p.2.le))).trans (by rw[← complexSplit.negateRight.negateRight_invStereo n, complexSplit.negateRight_negateRight];exact complexSplit.stereo_invStereo _)

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Closing up to a punctured sphere. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma slit_axes : slit ⊆ axes := fun _ h => Or.inr h

lemma slit_subset_interior : slit ⊆ OpenPuncturedTorus :=
  slit_axes.trans (axes_sub.trans puncturedTorus_sub)

lemma torusPatch_cutTorus {x} (m : x ∈ openOverlapAnnulus) : torusPatch x ∈ cutTorus :=
  ⟨openOverlapAnnulus_torusPatch m, (axes_avoid m.2.le).2⟩

lemma isCompact_slit : IsCompact slit := (isClosed_eq continuous_snd continuous_const).isCompact

lemma cutTorus_open : IsOpen cutTorus := open_OpenPuncturedTorus.sdiff isCompact_slit.isClosed

lemma range_arc:range TorusAxis.first.loop=slit:=by ext u;cases u;simp[slit,eq_comm]

namespace SlitCompactification

inductive ClosingRelation (l : SlitCompactification) (C : PuncturedDisk) :
    C.Surface→SphereModel→Prop where
 | sphere {w}(i:w∈C.openSpherePart):ClosingRelation l C (C.sphereChart w) w
 | torus {p h}(i:p∈C.patches)(k:h∈cutTorus): ClosingRelation l C (C.torusChart p h) (complexSplit.invStereo (p.chart (l.chart h)))

variable {l : SlitCompactification} {C : PuncturedDisk} {p : DiskPatch} {w : SphereModel} {x : ℂ}
  {h : TwoTorus}

private lemma collar_iff (l : SlitCompactification) (i : w ∈ C.openSpherePart) (j : p ∈ C.patches)
    (q : h ∈ cutTorus) :
    C.sphereChart w = C.torusChart p h ↔ w = complexSplit.invStereo (p.chart (l.chart h)) := by
 rw[C.attach j i q.1]
 constructor
 · intro n
   obtain ⟨z, u, rfl, rfl⟩ := C.overlap_coords j i q.1 n
   rw[l.inversion_eq _ (openOverlapAnnulus_inversion u), inversion_inversion]
 rintro rfl

 have t : l.chart h ∈ openOverlapAnnulus :=
  ⟨(C.openPlane_beside j (l.mapsTo _ q).1.le).mp (C.mem_openSpherePart_iff.mp i), (l.mapsTo _ q).1⟩
 exact ⟨_, openOverlapAnnulus_closedOverlapAnnulus t, rfl, l.regular.inj
     (torusPatch_cutTorus (openOverlapAnnulus_inversion t)) q
      ((l.inversion_eq _ (openOverlapAnnulus_inversion t)).trans (inversion_inversion _))⟩

lemma ClosingRelation.iff {v u s} (a : ClosingRelation l C v w) (b : ClosingRelation l C u s) :
    v = u ↔ w = s := by
 rcases a with ⟨i⟩|⟨i,k⟩ <;> rcases b with ⟨j⟩|⟨j,m⟩
 · exact ⟨C.regular_sphereChart.inj i j, congrArg _⟩
 · exact collar_iff l i j m
 · rw [eq_comm, collar_iff l j i k, eq_comm]
 refine ⟨fun e => ?_, fun e => ?_⟩
 · obtain ⟨rfl, rfl⟩ := C.torusChart_eq i j k.1 m.1 e
   rfl
 have d := complexSplit.invStereo_inj e
 have r :=
   C.disjoint.elim i j fun h => disjoint_left.mp h (DiskPatch.mem_image_disk _ (l.mapsTo _ k).1.le)
    (d.symm ▸ DiskPatch.mem_image_disk _ (l.mapsTo _ m).1.le)
 cases r; cases l.regular.inj k m (DiskPatch.inj _ d)
 rfl

open Classical in
def collapseSlits (l : SlitCompactification) (C : PuncturedDisk) (v : C.Surface) : SphereModel :=
  if h : ∃w, ClosingRelation l C v w then h.choose else complexSplit.pole

lemma ClosingRelation.map_eq {v} (a : ClosingRelation l C v w) : l.collapseSlits C v = w :=
  have h : ∃w, ClosingRelation l C v w := ⟨_, a⟩
  (dite_eq_left h).trans ((h.choose_spec.iff a).mp rfl)

variable (l : SlitCompactification)

lemma from_start (i : w ∈ C.openSpherePart) :
  l.collapseSlits C (C.sphereChart w) = w := (ClosingRelation.sphere i).map_eq

lemma map_on_collar (i : p ∈ C.patches) (k : h ∈ cutTorus) :
  l.collapseSlits C (C.torusChart p h) = complexSplit.invStereo (p.chart (l.chart h)) :=
    (ClosingRelation.torus i k).map_eq

end SlitCompactification

namespace PuncturedDisk
variable (C : PuncturedDisk) {z : C.Surface} {v : SphereModel} {x : ℂ} {u : TwoTorus}
  {p : DiskPatch}

def slits : Set C.Surface := ⋃p ∈ C.patches, C.torusChart p '' slit

lemma slits_range:C.slits=⋃p∈C.patches,range (C.axisLoop p .first):= by simp [slits,axisLoop,←range_arc,range_comp]

lemma torusChart_slits(i : p ∈ C.patches) (h : u ∈ OpenPuncturedTorus) :
    C.torusChart p u ∈ C.slits ↔ u ∈ slit := by

 refine ⟨fun e => ?_, fun d => mem_iUnion₂.mpr ⟨_, i, _, d, rfl⟩⟩
 obtain ⟨q, g, b, w, e⟩ := mem_iUnion₂.mp e
 exact (C.torusChart_eq g i (slit_subset_interior w) h e).2 ▸ w

lemma exists_closingRelation (l : SlitCompactification) (i : z ∉ C.slits) :
    ∃v, l.ClosingRelation C z v := by
 rcases C.cover z with ⟨_,m,rfl⟩|⟨p,b,t,k,rfl⟩
 · exact ⟨_, .sphere m⟩
 exact ⟨_, .torus b ⟨k, fun e => i ((C.torusChart_slits b k).mpr e)⟩⟩

end PuncturedDisk

namespace SlitCompactification

variable (l : SlitCompactification) (C : PuncturedDisk) {p : DiskPatch}

lemma injectiveRegularOn : InjectiveRegularOn (l.collapseSlits C) C.slitsᶜ := by
 constructor
 · intro z i
   obtain ⟨_, a⟩ := C.exists_closingRelation l i
   cases a with
   | sphere m=>
     apply RegularAt.of_comp_regular _ (C.regular_sphereChart.regularAt _ m)
     exact (RegularAt.id _).congr ((C.open_OpenSpherePart.eventually_mem m).mono fun _
         p => l.from_start p)

   | @torus p _ g k=>
     apply RegularAt.of_comp_regular _ ((C.regular_torusChart g).regularAt _ k.1)
     exact ((l.regular.regularAt _ k).compWith ((p.isDiffeomorphism.regularAt _).compWith
           (complexSplit.smoothInverseAt_invStereo _).regularAt)).congr
       ((cutTorus_open.eventually_mem k).mono fun _ h => l.map_on_collar g h)
 intro z i y u h
 obtain ⟨_, a⟩ := C.exists_closingRelation l i
 obtain ⟨_, b⟩ := C.exists_closingRelation l u
 exact (a.iff b).mpr (a.map_eq.symm.trans (h.trans b.map_eq))

def upperChart (l : SlitCompactification) (p : DiskPatch) : ℂ→SphereModel :=
  complexSplit.invStereo ∘ p.chart ∘ l.upper

def lowerChart (l : SlitCompactification) (p : DiskPatch) : ℂ→SphereModel :=
  complexSplit.invStereo ∘ p.chart ∘ l.lower

lemma upperChart_regularAt(p : DiskPatch) : RegularAt (l.upperChart p) 0 :=
  l.regular_upper.compWith ((p.isDiffeomorphism.regularAt _).compWith
      (complexSplit.smoothInverseAt_invStereo _).regularAt)

lemma lowerChart_regularAt(p : DiskPatch) : RegularAt (l.lowerChart p) 0 :=
  l.regular_lower.compWith ((p.isDiffeomorphism.regularAt _).compWith
      (complexSplit.smoothInverseAt_invStereo _).regularAt)

lemma endpoints_ne(p : DiskPatch) : l.upperChart p 0 ≠ l.lowerChart p 0 :=
  fun h => l.disjoint (p.inj (complexSplit.invStereo_inj h))

lemma interior_mem{z : C.Surface} (u : z ∉ C.slits) (m : z ∈ C.interior) :
   l.collapseSlits C z ∈ complexSplit.invStereo '' ball 0 1 := by
 rcases C.mem_region.mp m.1 with ⟨x,d,rfl⟩|⟨q,g,t,d,rfl⟩
 · exact ⟨x, mem_ball_zero_iff.mpr ((C.planarChart_Interior (C.planarRegion_subset d)).mp m),
        (l.from_start (C.mem_openSpherePart_iff.mpr (C.planarRegion_subset d))).symm⟩
 have r : t ∈ cutTorus :=
   ⟨puncturedTorus_sub d, fun e => u ((C.torusChart_slits g (puncturedTorus_sub d)).mpr e)⟩
 exact ⟨_, mem_ball_zero_iff.mpr (C.norm_lt_one g (q.mem_image_disk (l.mapsTo _ r).1.le)),
     (l.map_on_collar g r).symm⟩

lemma miss_zero_aux {y : ℂ} (m : ‖y‖ < 1/2) (n : ∀x ∈ cutTorus, l.chart x ≠ y)
    {p : DiskPatch}(i : p ∈ C.patches){z : C.Surface}(u : z ∉ C.slits) : l.collapseSlits C z ≠
      complexSplit.invStereo (p.chart y) := by
 have v : ‖y‖ ≤ 2 := m.le.trans (by norm_num)
 obtain ⟨_, a⟩ := C.exists_closingRelation l u
 cases a with
 | sphere j=>
    rw [l.from_start j]
    rintro rfl
    exact m.not_gt ((C.openPlane_beside i v).mp (C.mem_openSpherePart_iff.mp j))
 | @torus q t j k=>
    intro t
    rw [l.map_on_collar j k] at t
    have h := complexSplit.invStereo_inj t
    cases C.disjoint.elim j i (fun w => disjoint_left.mp w
        (q.mem_image_disk (l.mapsTo _ k).1.le) (h.symm ▸ p.mem_image_disk v))
    exact n _ k (DiskPatch.inj _ h)

lemma miss_zero(i : p ∈ C.patches) {z : C.Surface} (u : z ∉ C.slits) :
    l.collapseSlits C z ≠ l.upperChart p 0 ∧ l.collapseSlits C z ≠ l.lowerChart p 0 :=
  ⟨l.miss_zero_aux C l.near_origin.1 (fun _ k => (l.mapsTo _ k).2.1) i u,
   l.miss_zero_aux C l.near_origin.2 (fun _ k => (l.mapsTo _ k).2.2) i u⟩

end SlitCompactification

lemma cylinderParam_regularAt(s) : RegularAt cylinderParam s :=
  RegularAt.prodMap (f := id) (l := circleParam) (RegularAt.id _) (regularAt_circleParam _)

lemma cylinderParam_mem : ∀ᶠt in 𝓝 (0 : ℝ), ∀u : UnitCircle,
     cylinderParam (u, t) ∈ OpenPuncturedTorus ∧ (t ≠ 0 → cylinderParam (u, t) ∈ cutTorus) := by
 filter_upwards [OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_univ
     (q := fun t u => cylinderParam (u, t) ∈ OpenPuncturedTorus)
    (fun u _ => show ∀ᶠz : ℝ×UnitCircle in 𝓝 (0, u), cylinderParam z.swap ∈ OpenPuncturedTorus from
      continuous_swap.continuousAt.eventually (p := fun z => cylinderParam z ∈ OpenPuncturedTorus) ((cylinderParam_regularAt (u, 0)).smoothAt.cont.eventually
       (open_OpenPuncturedTorus.eventually_mem (by rw[cylinderParam_arc]; exact slit_subset_interior rfl)))),
    (show ContinuousAt abs (0:ℝ) from by fun_prop).eventually (gt_mem_nhds (by simp: |(0:ℝ)|<1))] with t a b u
 refine ⟨a _ trivial, fun n => ⟨a _ trivial, ?_⟩⟩
 change circleParam t ≠ 1
 rw [←circleParam_zero]
 exact mt (circleParam_eq_of_close (by simpa using b:|t-0|<1)).mp n

abbrev CylinderModel := UnitCircle × ℝ

namespace PuncturedDisk
variable (C : PuncturedDisk) (p : DiskPatch)

def cylinderChart : CylinderModel→C.Surface := C.torusChart p ∘ cylinderParam

@[simp] lemma cylinderChart_zero(u):C.cylinderChart p (u,0)=C.axisLoop p .first u:=by simp [cylinderChart,axisLoop]

lemma cylinderChart_app(i : p ∈ C.patches) (u) : RegularAt (C.cylinderChart p) (u, 0) :=
  (cylinderParam_regularAt _).compWith
  ((C.regular_torusChart i).regularAt _ (by rw [cylinderParam_arc];exact slit_subset_interior rfl))

end PuncturedDisk

lemma SlitCompactification.collapse_on_strip (l : SlitCompactification) (C : PuncturedDisk)
    {p : DiskPatch} (i : p ∈ C.patches) :
    ∀ᶠt in 𝓝 (0 : ℝ), ∀u : UnitCircle,
    (t ≠ 0 → C.cylinderChart p (u, t) ∉ C.slits)
    ∧ (0 < t → l.collapseSlits C (C.cylinderChart p (u, t)) = l.upperChart p (t•u.val))
    ∧ (t < 0 → l.collapseSlits C (C.cylinderChart p (u, t)) = l.lowerChart p (-t•u.val)) := by
 filter_upwards [cylinderParam_mem, l.near_upper, l.near_lower] with t w a b u
 exact ⟨fun n h => (w u|>.2 n).2 ((C.torusChart_slits i (w u).1).mp h),
   fun h=> by rw[PuncturedDisk.cylinderChart,comp_apply,l.map_on_collar i ((w u).2 h.ne'),a u h];rfl,
   fun h=> by rw[PuncturedDisk.cylinderChart,comp_apply,l.map_on_collar i ((w u).2 h.ne),b u h];rfl⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
