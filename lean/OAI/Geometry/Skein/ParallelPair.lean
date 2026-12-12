import OAI.Geometry.Skein.ConnectedComplement
import OAI.Geometry.Skein.ThomCollapse

/-!
Folding the normal disk gives a compactly supported nullhomotopy for the collapse map of two
parallel tori with opposite normal orientations.
-/

namespace OAI.Geometry.Skein.ThomCollapse.ParallelPair

open scoped _root_.Topology ContDiff _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {X W : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]
  [TopologicalSpace W] [ChartedSpace AmbientSpace W]

abbrev diskOffset (s : Bool) := ParallelTori.coord 0 s
abbrev normalOffset (s : Bool) : Euclidean 2 := (diskOffset s).val
abbrev FrameEquiv := Euclidean 2 ≃L[ℝ] Euclidean 2

/-- Use exactly the conormal change used by `Parallel`. -/
def reflection : FrameEquiv := Classical.choose (exists_negative_det (Euclidean 2))
lemma det_reflection_neg : reflection.toContinuousLinearMap.det < 0 := Classical.choose_spec (exists_negative_det (Euclidean 2))

def frames : Bool → FrameEquiv
  | true => ContinuousLinearEquiv.refl ℝ _
  | false => reflection

lemma axis_val (s : Bool) : ParallelTori.axis 0 s = if s then 1/2 else - (1/2) := by
  cases s <;> simp [ParallelTori.axis]
lemma offset_eq (s : Bool) : normalOffset s = Manifold.SupportedIsotopy.axes.symm (ParallelTori.axis 0 s,0) := by
  ext i; fin_cases i <;> simp [normalOffset, diskOffset,ParallelTori.coord]
lemma offsets_ne : diskOffset true ≠ diskOffset false := fun h => Bool.noConfusion (ParallelTori.coord_inj h).2

variable (T : FramedTube X) (s : Bool)

def torus : CompactSurface X where
  sheet := (T.parallelTorus (diskOffset s)).changeFrame (frames s)
  compact := T.parallelTorus_compact _

abbrev parameter : Torus → X := fun z => T.chart (z,normalOffset s)
lemma parameter_support : (torus T s).support = range (parameter T s) := T.parallelTorus_support _

lemma torus_disjoint : Disjoint (torus T true).support (torus T false).support := T.parallelTorus_disj offsets_ne
lemma parameter_mem (v : Torus) : (parameter T s) v ∈ (torus T s).support := by
  rw [parameter_support]; exact mem_range_self _
lemma mem_torus_iff {x : TorusTube} (h : x ∈ T.chart.source) :
    T.chart x ∈ (torus T s).support ↔ x.2 = normalOffset s := (torusSlice _).mem_pushforward_apply _ h
lemma torus_frame (z : Torus) (w : TubeModel) :
    (torus T s).sheet.frame (parameter T s z) (T.chart.tangent (z,normalOffset s) w) = frames s w.2 :=
  congrArg (frames s) (T.parallelTorus_frame _ z w)

section
variable [T2Space X]

def pair : CompactSurface X := (torus T true).union (torus T false) (torus_disjoint T)
lemma support_pair : (pair T).support = (torus T true).support ∪ (torus T false).support := by
  simp [pair]
lemma mem_pair_iff (x : X) : x ∈ (pair T).support ↔ ∃ a : Bool, ∃ y : Torus, parameter T a y = x := by
  rw [support_pair]; simp [parameter_support,or_comm]

lemma pair_frame (v : Torus) (w : TubeModel) :
    (pair T).sheet.frame (parameter T s v) (T.chart.tangent (v,normalOffset s) w) = frames s w.2 := by
  cases s with
  | true => rw [pair,CompactSurface.frame_left _ _ _ (parameter_mem T true v), torus_frame]
  | false => rw [pair,CompactSurface.frame_right _ _ _ (parameter_mem T false v), torus_frame]

end

-- Chart with first factor the given torus coordinates, second factor shifted disk coordinates.
def centerAt (y : Euclidean 2) : Manifold.SmoothPartialEquiv (Euclidean 2) (Euclidean 2) (Euclidean 2) (Euclidean 2) :=
  let g : Euclidean 2 ≃ₘ[ℝ] Euclidean 2 := {
    toFun := fun x => x - y
    invFun := fun x => x + y
    left_inv := fun _ => sub_add_cancel _ _
    right_inv := fun _ => add_sub_cancel_right _ _
    contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  g.toPartialDiffeomorph

lemma tangent_centerAt (y z : Euclidean 2) :
    (centerAt y).tangent z = ContinuousLinearMap.id ℝ _ := by
  rw [tangent,mfderiv_eq_fderiv]
  change fderiv ℝ (fun x => id x-y) z = _
  rw [fderiv_sub_const,fderiv_id]

abbrev normalCoordinates (D : FrameEquiv) := (centerAt (normalOffset s)).trans (ofLinearEquiv D)

variable (a : Manifold.SmoothChart TorusModel Torus) (D : FrameEquiv)
/-- Use these frames to read orientations or Thom maps. -/
def adaptedChart : Manifold.SmoothPartialEquiv AmbientSpace (SliceModel 2) X (SliceModel 2) :=
  T.chart.symm.trans ((Manifold.SupportedIsotopy.fullProduct a (normalCoordinates s D)).trans
    (ofLinearEquiv ((Manifold.SupportedIsotopy.joinAxes 1 1).prodCongr (ContinuousLinearEquiv.refl ℝ _))))

lemma adaptedChart_mem {x : Torus} {z : Euclidean 2} (hx : x ∈ a.source) (h : (x,z) ∈ T.chart.source) :
    T.chart (x,z) ∈ (adaptedChart T s a D).source := by
  refine ⟨T.chart.mem_target h,?_⟩
  change T.chart.symm (T.chart _) ∈ ((Manifold.SupportedIsotopy.fullProduct _ _).trans _).source
  rw [T.chart.symm_apply_apply h]; exact ⟨⟨hx, by simp [normalCoordinates,centerAt]⟩,by trivial⟩

lemma adaptedChart_apply {x : Torus} {z : Euclidean 2} (h : (x,z) ∈ T.chart.source) :
    adaptedChart T s a D (T.chart (x,z)) = ((Manifold.SupportedIsotopy.joinAxes 1 1) (a x), D (z-normalOffset s)) := by
  rw [adaptedChart,trans_apply,T.chart.symm_apply_apply h]; rfl

private lemma mfderiv_normalProjection (x : TorusTube) :
    mfderiv 𝓘(ℝ,TubeModel) (𝓡 2) (Prod.snd : TorusTube → Euclidean 2) x =
      ContinuousLinearMap.snd ℝ TorusModel (Euclidean 2) := by
  have h := mfderiv_snd (I := 𝓘(ℝ,TorusModel)) (I' := 𝓡 2) (x := x)
  rw [← modelWithCornersSelf_prod] at h
  exact h

lemma adaptedChart_derivative {x : Torus} {z : Euclidean 2} (hx : x ∈ a.source)
    (h : (x,z) ∈ T.chart.source) (w : TubeModel) :
    ((adaptedChart T s a D).tangent (T.chart (x,z)) (T.chart.tangent (x,z) w)).2 = D w.2 := by
  let c := T.chart.trans (adaptedChart T s a D)
  have hc := tangent_trans T.chart (adaptedChart T s a D) (x := (x,z)) ⟨h,adaptedChart_mem T s a D hx h⟩
  let g := (normalCoordinates s D)
  have hg : g.tangent z = D.toContinuousLinearMap := by
    rw [tangent_trans _ _ (x := z) (by simp [centerAt]), tangent_ofLinearEquiv, tangent_centerAt,
      ContinuousLinearMap.comp_id]
  have ht : c.tangent (x,z) w = _ := DFunLike.congr_fun hc w
  change (normalProjection 2) ((adaptedChart T s a D).tangent _ (T.chart.tangent _ _)) = _
  refine Eq.trans (congrArg _ ht.symm) ?_
  have he : ((normalProjection 2 : SliceModel 2 → Euclidean 2) ∘ (c : TorusTube → SliceModel 2)) =ᶠ[𝓝 (x,z)]
      (g : Euclidean 2 → Euclidean 2) ∘ Prod.snd := by
    filter_upwards [T.chart.open_source.mem_nhds h] with ⟨y,u⟩ hu
    change (adaptedChart T s a D (T.chart (y,u))).2 = _
    rw [adaptedChart_apply _ _ _ _ hu]; rfl
  have sdiff : MDifferentiableAt 𝓘(ℝ,TubeModel) (𝓡 2) (Prod.snd : TorusTube → Euclidean 2) (x,z) := by
    have h : MDifferentiableAt (𝓘(ℝ,TorusModel).prod (𝓡 2)) (𝓡 2)
        (Prod.snd : TorusTube → Euclidean 2) (x,z) := mdifferentiableAt_snd
    rwa [← modelWithCornersSelf_prod] at h
  have eq := he.mfderiv_eq (I := 𝓘(ℝ,TubeModel)) (I' := 𝓡 2)
  rw [mfderiv_comp _ ((normalProjection 2).contMDiff.mdifferentiable (n:=∞) (by simp) _)
        (Manifold.PartialDiffeomorph.mdifferentiableAt c ⟨h,adaptedChart_mem _ _ _ _ hx h⟩),
      mfderiv_comp _ (Manifold.PartialDiffeomorph.mdifferentiableAt g (by simp [g,normalCoordinates,centerAt])) sdiff,
      mfderiv_eq_fderiv, (normalProjection 2).hasFDerivAt.fderiv, mfderiv_normalProjection] at eq
  change _ = (g.tangent z).comp _ at eq
  rw [hg] at eq
  exact DFunLike.congr_fun eq w

end

end OAI.Geometry.Skein.ThomCollapse.ParallelPair

/-!
## A compactly supported lift on the intervening region

We use a smoothed fold `(x,y) ↦ (g(x),y)` in the disk of the tubular chart.
-/

namespace OAI.Geometry.Skein.ThomCollapse.ParallelPair

open scoped unitInterval _root_.Manifold _root_.Topology ContDiff Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

abbrev radius : ℝ := 1/8
private def innerScale (x : Euclidean 2) := max 1 ((radius/2) / (radius - ‖x‖))

def collapse (x : Euclidean 2) : ThomSphere :=
  if ‖x‖ < radius then ((innerScale x • x : Euclidean 2) : ThomSphere) else infinity
@[simp] lemma collapse_zero (x : Euclidean 2) : collapse x = origin ↔ x = 0 := by
  unfold collapse
  split <;> rename_i hx
  · rw [origin,OnePoint.coe_eq_coe,smul_eq_zero]
    have h : 0 < innerScale x := lt_max_of_lt_left (by norm_num)
    simp [ne_of_gt h]
  refine iff_of_false (OnePoint.infty_ne_coe _) ?_
  intro h; exact hx (by rw [h,norm_zero]; norm_num)
lemma collapse_tip (x : Euclidean 2) : collapse x = infinity ↔ radius ≤ ‖x‖ := by
  unfold collapse; split <;> rename_i h
  · exact iff_of_false (OnePoint.coe_ne_infty _) (not_le.mpr h)
  exact iff_of_true rfl (le_of_not_gt h)
lemma collapse_germ : ∀ᶠ x in 𝓝 (0 : Euclidean 2), collapse x = (x : ThomSphere) := by
  filter_upwards [Metric.ball_mem_nhds (0 : Euclidean 2) (show 0 < radius/2 by norm_num)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have he : innerScale x = 1 := by
    apply max_eq_left
    exact (div_le_one (sub_pos.mpr (hx.trans (by norm_num)))).mpr (by linarith)
  rw [collapse,ite_eq_left (hx.trans (by norm_num)),he,one_smul]

theorem collapse_cont : Continuous collapse := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge ‖x‖ radius with h|h
  · have hh : ContinuousAt innerScale x := by
      have hs : radius - ‖x‖ ≠ 0 := ne_of_gt (sub_pos.mpr h)
      unfold innerScale; fun_prop
    have hu : ∀ᶠ y in 𝓝 x, collapse y = ↑(innerScale y • y) :=
      (continuous_norm.continuousAt (x := x) |>.eventually (gt_mem_nhds h)).mono fun y hy => ite_eq_left hy
    exact ((OnePoint.continuous_coe.continuousAt).comp (hh.smul continuousAt_id)).congr (Filter.EventuallyEq.symm (show collapse =ᶠ[𝓝 x] (fun y => ↑(innerScale y • y)) from hu))
  change Tendsto _ _ _
  rw [(collapse_tip x).mpr h]
  apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
  rintro U ⟨_,hu⟩
  obtain ⟨r,hr,he⟩ := hu.isBounded.subset_ball_lt 0 0
  have ht : (fun z : Euclidean 2 => r * (radius - ‖z‖) - (radius/2) * ‖z‖) x < 0 :=
    sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr h))
      (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) h)))
  filter_upwards [(show Continuous (fun z : Euclidean 2 => r * (radius - ‖z‖) - (radius/2) * ‖z‖) by fun_prop).continuousAt.eventually
    (gt_mem_nhds ht)] with z hz
  by_cases hg : ‖z‖ < radius
  · left; refine ⟨innerScale z • z, fun hs => ?_,(ite_eq_left hg).symm⟩
    have hn := Metric.mem_ball.mp (he hs); rw [dist_zero_right] at hn
    apply not_le.mpr hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < innerScale z from lt_max_of_lt_left (by norm_num))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg z))
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hg)]
    exact (sub_neg.mp hz).le
  exact Or.inr ((collapse_tip z).2 (le_of_not_gt hg))

def center (u : unitInterval) := -radius + u.val * (1/2+radius)
private lemma center_le (u : unitInterval) : center u ≤ 1/2 := by
  unfold center radius; linarith [u.prop.2]
private lemma center_zero : center 0 = -radius := by simp [center]
private lemma center_one : center 1 = 1/2 := by simp [center]

private def cutoff : ContDiffBump (0:ℝ) := ⟨1/8,1/4, by norm_num,by norm_num⟩
/-- Equal to absolute value away from the origin, smoothly zero near it. -/
def smoothAbs (x : ℝ) : ℝ := |x| * (1 - cutoff x)
lemma smoothAbs_nonneg (x : ℝ) : 0 ≤ smoothAbs x := mul_nonneg (abs_nonneg x) (sub_nonneg.mpr cutoff.le_one)
lemma smoothAbs_le (x : ℝ) : smoothAbs x ≤ |x| := mul_le_of_le_one_right (abs_nonneg x) (sub_le_self _ cutoff.nonneg)
lemma smoothAbs_eq {x : ℝ} (h : 1/4 ≤ |x|) : smoothAbs x = |x| := by
  have he : cutoff x = 0 := cutoff.zero_of_le_dist (by
    change 1/4 ≤ dist x 0; simpa using h)
  simp [smoothAbs,he]
lemma smoothAbs_upper {x r : ℝ} (h : 1/4 ≤ r) : smoothAbs x ≤ r ↔ |x| ≤ r := by
  by_cases he : 1/4 ≤ |x|
  · rw [smoothAbs_eq he]
  exact ⟨fun _ => (le_of_not_ge he).trans h, fun hh => le_trans (smoothAbs_le x) hh⟩

lemma smoothAbs_flat : smoothAbs =ᶠ[𝓝 (0:ℝ)] 0 := by
  filter_upwards [cutoff.eventuallyEq_one] with y hy; simp [smoothAbs,hy]

lemma smoothAbs_smooth : ContDiff ℝ ∞ smoothAbs := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x=0
  · subst x; exact (contDiffAt_const (c:=0)).congr_of_eventuallyEq smoothAbs_flat
  rcases lt_or_gt_of_ne h with ht|ht
  · apply (((contDiffAt_id (x := x)).neg).mul (contDiffAt_const.sub cutoff.contDiffAt)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with y hy
    change |y| *(1-_) = -y*(1-_)
    rw [abs_of_neg hy]
  apply (contDiffAt_id.mul (contDiffAt_const.sub (cutoff.contDiffAt (x := x)))).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with y hy
  change |y| *(1-_) = y*(1-_)
  rw [abs_of_pos hy]

def fold (s : unitInterval) (v : Euclidean 2) := Manifold.SupportedIsotopy.axes.symm (smoothAbs (v 0)-center s,v 1)

lemma collapse_start (v : Euclidean 2) : collapse (fold 0 v) = infinity := by
  rw [collapse_tip]
  have h : |fold 0 v 0| ≤ ‖fold 0 v‖ := PiLp.norm_apply_le (fold 0 v) 0
  simp only [fold,Manifold.SupportedIsotopy.axes_symm_zero,center_zero,sub_neg_eq_add] at h ⊢
  refine le_trans ?_ h
  apply le_trans _ (le_abs_self _)
  linarith [smoothAbs_nonneg (v 0)]

lemma norm_le_of_ne_infinity (v : Euclidean 2) (s : unitInterval) (h : collapse (fold s v) ≠ infinity) :
    ‖v‖ ≤ 3/4 := by
  have hf : ‖fold s v‖ < radius := lt_of_not_ge (fun he => h ((collapse_tip _).2 he))
  have hx : |v 0| ≤ radius+1/2 := by
    have hl : |fold s v 0| < radius := lt_of_le_of_lt (PiLp.norm_apply_le (fold s v) 0) hf
    rw [fold,Manifold.SupportedIsotopy.axes_symm_zero] at hl
    have hv : smoothAbs (v 0) < radius + center s := sub_lt_iff_lt_add.mp (abs_lt.mp hl).2
    exact (smoothAbs_upper (by norm_num)).1 (le_trans hv.le (add_le_add_right (center_le s) _))
  have hy : |v 1| < radius := by
    have hu : |fold s v 1| < radius := lt_of_le_of_lt (PiLp.norm_apply_le (fold s v) 1) hf
    rwa [fold,Manifold.SupportedIsotopy.axes_symm_one] at hu
  calc
    ‖v‖ ≤ ‖EuclideanSpace.single (0 : Fin 2) (v 0)‖ + ‖EuclideanSpace.single (1 : Fin 2) (v 1)‖ := by
      have he : v = EuclideanSpace.single 0 (v 0) + EuclideanSpace.single 1 (v 1) := by
        ext i; fin_cases i <;> simp
      nth_rw 1 [he]; exact norm_add_le _ _
    _ = |v 0| + |v 1| := by simp
    _ ≤ _ := by unfold radius at *; linarith

-- Uniform track on the sourced tube, before any particular ambient embedding.
def tubeHomotopy : CompactHomotopy TorusTube infinity := by
  refine ⟨⟨fun p => collapse (fold p.1 p.2.2),?_⟩, fun x => collapse_start x.2, ?_⟩
  · apply collapse_cont.comp
    apply Manifold.SupportedIsotopy.axes.symm.continuous.comp
    apply Continuous.prodMk
    · apply Continuous.sub
      · apply Continuous.comp smoothAbs_smooth.continuous
        exact (EuclideanSpace.proj 0).continuous.comp (continuous_snd.comp continuous_snd)
      unfold center; fun_prop
    exact (EuclideanSpace.proj 1).continuous.comp (continuous_snd.comp continuous_snd)
  let U : Set TorusTube := univ ×ˢ Metric.closedBall (0:Euclidean 2) (3/4)
  have hc : IsCompact U := isCompact_univ.prod (isCompact_closedBall ..)
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
  rintro ⟨x,z⟩ ⟨s,h⟩
  exact ⟨by trivial, mem_closedBall_zero_iff.mpr (norm_le_of_ne_infinity _ _ h)⟩
lemma tubeHomotopy_support : tubeHomotopy.support ⊆ univ ×ˢ disk 2 := by
  refine (closure_minimal (t := univ ×ˢ Metric.closedBall (0:Euclidean 2) (3/4))
    ?_ (isClosed_univ.prod Metric.isClosed_closedBall)).trans ?_
  · rintro ⟨x,z⟩ ⟨s,h⟩; exact ⟨by trivial, mem_closedBall_zero_iff.mpr (norm_le_of_ne_infinity _ _ h)⟩
  exact fun p hp => ⟨hp.1,Metric.closedBall_subset_ball (by norm_num) hp.2⟩

def reflectFirst : FrameEquiv := Manifold.SupportedIsotopy.axes.trans (((ContinuousLinearEquiv.neg ℝ).prodCongr
  (ContinuousLinearEquiv.refl ℝ ℝ)).trans Manifold.SupportedIsotopy.axes.symm)
def normalSign : Bool → FrameEquiv
  | false => reflectFirst
  | true => ContinuousLinearEquiv.refl ℝ _

lemma read_fold_plus {v : Euclidean 2} (h : 1/4 ≤ v 0) :
    fold 1 v = normalSign true (v-normalOffset true) := by
  ext i; fin_cases i
  · change Manifold.SupportedIsotopy.axes.symm _ 0 = (v-normalOffset true) 0
    have hl := abs_of_nonneg (show 0 ≤ v 0 by linarith)
    rw [offset_eq]; simp [center_one,smoothAbs_eq (x:=v 0) (by rwa [hl]),hl,axis_val]
  change Manifold.SupportedIsotopy.axes.symm _ 1 = (v-normalOffset true) 1; rw [offset_eq]; simp

lemma reflectFirst_fst (v : Euclidean 2) : reflectFirst v 0 = - v 0 := rfl
lemma reflectFirst_snd (v : Euclidean 2) : reflectFirst v 1 = v 1 := rfl

lemma read_fold_minus {v : Euclidean 2} (h : v 0 ≤ -1/4) :
    fold 1 v = normalSign false (v-normalOffset false) := by
  ext i; fin_cases i
  · change Manifold.SupportedIsotopy.axes.symm _ 0 = reflectFirst (v-normalOffset false) 0
    have hl := abs_of_nonpos (show v 0 ≤ 0 by linarith)
    rw [reflectFirst_fst,offset_eq]; simp [center_one,smoothAbs_eq (x:=v 0) (by rw [hl]; linarith), hl,axis_val]; ring
  change Manifold.SupportedIsotopy.axes.symm _ 1 = reflectFirst (v-normalOffset false) 1; rw [reflectFirst_snd,offset_eq]; simp

lemma det_normalSign_frame_pos (s : Bool) :
    0 < (((normalSign s).symm.trans (frames s)).toContinuousLinearMap).det := by
  cases s
  · have h : reflectFirst.toContinuousLinearMap.det = -1 := by
      let f : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
      change (Manifold.SupportedIsotopy.axes.symm.toContinuousLinearMap.comp (f.toContinuousLinearMap.comp
        Manifold.SupportedIsotopy.axes.toContinuousLinearMap)).det = _
      refine (Manifold.SupportedIsotopy.det_conj Manifold.SupportedIsotopy.axes.symm f.toContinuousLinearMap).trans ?_
      change (((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toContinuousLinearMap).prodMap
        (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap).det = _
      rw [Manifold.SupportedIsotopy.det_prod (ContinuousLinearEquiv.neg ℝ).toContinuousLinearMap
        (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap]
      change LinearMap.det (_ : ℝ →ₗ[ℝ] ℝ) * LinearMap.det (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = _
      rw [LinearMap.det_ring,LinearMap.det_id,mul_one]; rfl
    have hh : ((ofLinearEquiv reflectFirst).symm.tangent (ofLinearEquiv reflectFirst 0)).det < 0 := by
      rw [Manifold.tangent_det_symm _ (by simp),tangent_ofLinearEquiv,h]; norm_num
    change ((ofLinearEquiv reflectFirst.symm).tangent _).det < 0 at hh
    rw [tangent_ofLinearEquiv] at hh
    change 0 < LinearMap.det (reflection.toContinuousLinearMap.toLinearMap.comp
      reflectFirst.symm.toContinuousLinearMap.toLinearMap)
    rw [LinearMap.det_comp]; exact mul_pos_of_neg_of_neg det_reflection_neg hh
  change 0 < LinearMap.det (LinearMap.id : Euclidean 2 →ₗ[ℝ] Euclidean 2)
  simp

lemma fiber_eq_offsets {v : Euclidean 2} : collapse (fold 1 v) = origin ↔ ∃ s, v = normalOffset s := by
  constructor
  · rw [collapse_zero]; intro h;
    have he : smoothAbs (v 0) = 1/2 := sub_eq_zero.mp (show _-_=0 by
      have H := congrArg (fun x : Euclidean 2 => x 0) h
      simpa [fold,center_one] using H)
    have hh : 1/4 ≤ |v 0| := by linarith [smoothAbs_le (v 0)]
    rcases le_abs.mp hh with hx|hx
    · rw [read_fold_plus hx] at h
      exact ⟨_, sub_eq_zero.mp ((map_eq_zero_iff _ (normalSign true).injective).1 h)⟩
    rw [read_fold_minus (by linarith)] at h
    exact ⟨_, sub_eq_zero.mp ((map_eq_zero_iff _ (normalSign false).injective).1 h)⟩
  rintro ⟨s,rfl⟩; cases s
  · rw [collapse_zero, read_fold_minus (by rw [offset_eq]; norm_num [axis_val])]; simp
  rw [collapse_zero,read_fold_plus (by rw [offset_eq]; norm_num [axis_val])]; simp

lemma eventually_eq_linear (s : Bool) :
    ∀ᶠ v in 𝓝 (normalOffset s), collapse (fold 1 v) = ↑(normalSign s (v-normalOffset s)) := by
  have he : ∀ᶠ v in 𝓝 (normalOffset s), fold 1 v = normalSign s (v-normalOffset s) := by
    cases s
    · have hn : normalOffset false 0 < -1/4 := by rw [offset_eq]; norm_num [axis_val]
      filter_upwards [((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.continuousAt (x := normalOffset false)).eventually (gt_mem_nhds hn)] with v hv
      exact read_fold_minus hv.le
    have hn : 1/4 < normalOffset true 0 := by rw [offset_eq]; norm_num [axis_val]
    filter_upwards [((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.continuousAt (x := normalOffset true)).eventually (lt_mem_nhds hn)] with v hv
    exact read_fold_plus hv.le
  let g := fun v : Euclidean 2 => normalSign s (v-normalOffset s)
  have ht : g (normalOffset s) = 0 := by simp [g]
  have hu : Tendsto g (𝓝 (normalOffset s)) (𝓝 0) := ht ▸ ((normalSign s).continuous.comp (continuous_id.sub continuous_const)).continuousAt
  filter_upwards [he,hu.eventually collapse_germ] with z hz hu'
  rw [hz]; exact hu'

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace AmbientSpace X] [ChartedSpace AmbientSpace Y] [T2Space X] [T2Space Y]
variable (T : FramedTube X)

def homotopy := tubeHomotopy.pushforward T.chart (tubeHomotopy_support.trans T.source_contains)
lemma homotopy_inside {z : TorusTube} (h : z ∈ T.chart.source) (s : unitInterval) :
    (homotopy T).run (s,T.chart z) = collapse (fold s z.2) := tubeHomotopy.pushforward_at _ _ h s
lemma homotopy_outside {x : X} (h : x ∉ T.chart.target) (s : unitInterval) :
    (homotopy T).run (s,x) = infinity := tubeHomotopy.pushforward_off _ _ h s
lemma homotopy_sub : (homotopy T).support ⊆ T.chart '' (univ ×ˢ disk 2) :=
  (tubeHomotopy.pushforward_support _ _).trans (image_mono tubeHomotopy_support)

lemma representsSurface : RepresentsSurface (pair T).sheet (homotopy T).endpoint := by
  constructor
  · intro x; by_cases he : x ∈ T.chart.target
    · obtain ⟨⟨p,v⟩,hx,rfl⟩ : x ∈ T.chart '' T.chart.source :=
        ⟨_,T.chart.mem_source he,T.chart.apply_symm_apply he⟩
      change (homotopy T).run _ = origin ↔ _ ∈ (pair T).support
      rw [homotopy_inside T hx]
      rw [fiber_eq_offsets,support_pair]
      constructor
      · rintro ⟨s,rfl⟩; cases s
        · exact Or.inr (parameter_mem T false p)
        exact Or.inl (parameter_mem T true p)
      rintro (h|h)
      · exact ⟨_,(mem_torus_iff T true hx).1 h⟩
      exact ⟨_,(mem_torus_iff T false hx).1 h⟩
    change (homotopy T).run _ = _ ↔ _
    rw [homotopy_outside T he]
    apply iff_of_false (OnePoint.infty_ne_coe _)
    intro hn
    obtain ⟨s,z,rfl⟩ := (mem_pair_iff T x).1 hn
    exact he (T.chart.mem_target (T.mem_source (diskOffset s) z))
  intro x hx
  obtain ⟨s,z,rfl⟩ := (mem_pair_iff T x).1 hx
  let a := ofChartAt TorusModel Torus z
  have ha := mem_ofChartAt_source TorusModel Torus z
  have ht := T.mem_source (diskOffset s) z
  let p := adaptedChart T s a (normalSign s)
  refine ⟨p,(normalSign s).symm.trans (frames s),adaptedChart_mem _ _ _ _ ha ht,?_,det_normalSign_frame_pos s,?_⟩
  · rw [T.chart.eventually_iff_comp ht]
    filter_upwards [T.chart.open_source.mem_nhds ht,
      (continuousAt_snd (p := ((z,normalOffset s):TorusTube))).eventually (eventually_eq_linear s)] with ⟨u,v⟩ hw hg
    rw [show p _ = _ from adaptedChart_apply _ _ _ _ hw]
    exact (homotopy_inside T hw 1).trans hg
  ext v : 1
  obtain ⟨w,rfl⟩ := (T.chart.tangentIso ht).surjective v
  rw [tangentIso_apply, pair_frame]
  change _ = frames s ((normalSign s).symm (p.tangent _ (T.chart.tangent _ w)).2)
  rw [adaptedChart_derivative _ _ _ _ ha ht, ContinuousLinearEquiv.symm_apply_apply]

/-- The pair with the chosen lift, in cap or slot coordinates. -/
def nullSurface : NullSurface X := ⟨pair T,homotopy T,representsSurface T⟩

end

end OAI.Geometry.Skein.ThomCollapse.ParallelPair
