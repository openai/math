import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.InverseCharts

/-!
Local stretching and a cutoff correct the frame of a straightened strand with uniform control on the
support.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open scoped ContDiff

def stretchFactor (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / displacementProfile x

lemma stretchFactor_relation (x) : stretchFactor x * displacementProfile x = x := by
  by_cases e : x = 0
  · simp [e, displacementProfile_zero]
  rw [stretchFactor, ite_eq_right e, div_mul_cancel₀ _ (mt displacementProfile_eq_zero.mp e)]

lemma stretchFactor_pos (x : ℝ) : 0 < stretchFactor x := by
  unfold stretchFactor
  split_ifs with e
  · exact one_pos
  rcases lt_or_gt_of_ne e with h|h
  · have b := (displacementProfile_range (neg_pos.mpr h)).1
    rw [displacementProfile_neg] at b
    exact div_pos_of_neg_of_neg h (neg_pos.mp b)
  exact div_pos h (displacementProfile_range h).1

lemma stretchFactor_smooth : ContDiff ℝ ∞ stretchFactor := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases e : x = 0
  · apply (contDiffAt_const (c := 1)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (show |x| < 1/4 by rw [e]; norm_num))] with y m
    unfold stretchFactor
    split_ifs with g
    · rfl
    rw [displacementProfile_id m.le, div_self g]
  apply (contDiffAt_id.div displacementProfile_smooth.contDiffAt
      (mt displacementProfile_eq_zero.mp e)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.eventually_mem e] with y m
  rw [stretchFactor, ite_eq_right (show y ≠ 0 from m)]; rfl

abbrev lateral : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0

def displacement (e x y : ℝ) : Plane :=
  FramedInsertion.pair ((stretchFactor x - 1) * y, e * (1 - Crossing.bump (x/2 - 2 * (stretchFactor x * y))))

def straighten (e x : ℝ) (v : Plane) :=
  v + displacement e x (lateral v)

lemma lateral_displacement (e x y) :
    lateral (displacement e x y) = (stretchFactor x - 1) * y := rfl

lemma displacement_smooth :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => displacement z.1.1 z.1.2 z.2) := by
  have g := stretchFactor_smooth.comp (contDiff_fst (E := ℝ × ℝ) (F := ℝ)).snd
  exact FramedInsertion.pair.contDiff.comp (((g.sub contDiff_const).mul contDiff_snd).prodMk
    (contDiff_fst.fst.mul (contDiff_const.sub (bump_smooth.comp
      ((contDiff_fst.snd.div_const _).sub (contDiff_const.mul (g.mul contDiff_snd)))))))

lemma straighten_smooth :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Plane => straighten z.1.1 z.1.2 z.2) :=
  contDiff_snd.add (displacement_smooth.comp (contDiff_fst.prodMk
        (lateral.contDiff.comp contDiff_snd)))

lemma straighten_injective (e x) : Injective (straighten e x) := by
  intro u v g
  have a := congrArg lateral g
  unfold straighten at a g
  rw [map_add, map_add, lateral_displacement, lateral_displacement] at a
  have c := mul_left_cancel₀ (stretchFactor_pos x).ne'
    (show stretchFactor x * lateral u = stretchFactor x * lateral v by linarith)
  rw [c] at g
  exact add_right_cancel g

lemma straighten_det (e x v) : (fderiv ℝ (straighten e x) v).det = stretchFactor x := by
  have h : ContDiff ℝ ∞ (displacement e x) :=
    displacement_smooth.comp ((contDiff_const (c := (e, x))).prodMk contDiff_id)
  let d := fderiv ℝ (displacement e x) (lateral v)
  have s : HasFDerivAt (displacement e x) d (lateral v) :=
    ((h.differentiable (by simp)) _).hasFDerivAt
  have a := lateral.hasFDerivAt.comp _ s
  have b : HasFDerivAt (lateral ∘ displacement e x)
      ((stretchFactor x - 1) • ContinuousLinearMap.id ℝ ℝ) (lateral v) :=
    (hasFDerivAt_id (𝕜 := ℝ) (lateral v)).const_smul (stretchFactor x - 1)
  have m : lateral (d 1) = stretchFactor x - 1 := by
    simpa using DFunLike.congr_fun (a.unique b) 1
  have c : HasFDerivAt (straighten e x) (unit + d.comp lateral) v :=
    (hasFDerivAt_id _).add (s.comp _ lateral.hasFDerivAt)
  have j : d.comp lateral = lateral.smulRight (d 1) := by
    ext1 w
    exact (congrArg d (mul_one _).symm).trans (map_smul d (lateral w) 1)
  rw [c.fderiv, j, unit, OrientedIso.det_one_rank, m]; ring

def jacobian (i : Bool) (e x : ℝ) : FrameMap :=
  fderiv ℝ (straighten e x) (Crossing.pos e i x)

lemma angle_pos (i e x) : 0 < (jacobian i e x).det := by
  rw [jacobian, straighten_det]; exact stretchFactor_pos x

lemma angle_smooth (i) :
    ContDiff ℝ ∞ (fun y : ℝ × ℝ => jacobian i y.1 y.2) :=
  ContDiff.fderiv (n:=∞) (f := fun y : ℝ × ℝ => straighten y.1 y.2)
    straighten_smooth (pos_smooth i) (by simp)

lemma straighten_path (e x i) :
    (straighten e x (Crossing.pos e i x), x) = linePoint i e x := by
  apply Prod.ext _ (axialProjection_linePoint i e x).symm
  cases i
  · change FramedInsertion.pair (-(displacementProfile x / 4), e*Crossing.bump x) + FramedInsertion.pair
      ((stretchFactor x - 1) * -(displacementProfile x / 4),
        e * (1 - Crossing.bump (x/2 - 2 * (stretchFactor x * -(displacementProfile x / 4))))) =
      x • FramedInsertion.pair (-(1/4), 0) + e • FramedInsertion.pair (0, 1)
    rw [show (x/2 - 2 * (stretchFactor x * -(displacementProfile x / 4))) =
        x by linarith [stretchFactor_relation x]]
    rw [← map_add, ← map_smul, ← map_smul, ← map_add]
    congr 1; apply Prod.ext <;> simp <;> linarith [stretchFactor_relation x]
  · change FramedInsertion.pair (displacementProfile x / 4, 0) + FramedInsertion.pair
      ((stretchFactor x - 1) * (displacementProfile x / 4), e * (1 - Crossing.bump (x/2 - 2 * (stretchFactor x * (displacementProfile x / 4))))) =
      x • FramedInsertion.pair (1/4, 0) + (0 : ℝ) • FramedInsertion.pair (0, 1)
    rw [show (x/2 - 2 * (stretchFactor x * (displacementProfile x / 4))) = 0 by linarith [stretchFactor_relation x],
      bump_one (by norm_num)]
    rw [← map_add, ← map_smul, ← map_smul, ← map_add]
    congr 1; apply Prod.ext <;> simp ; linarith [stretchFactor_relation x]

/-- Bump adjustment at a point. -/
def frameCorrection (z : Plane) (T : FrameMap) (v : Plane) :=
  Crossing.bump (4 * lateral (v - z)) • (T - unit) (v - z)

lemma frameCorrection_smooth :
    ContDiff ℝ ∞ (fun p : (Plane × FrameMap) × Plane => frameCorrection p.1.1 p.1.2 p.2) :=
  (bump_smooth.comp (contDiff_const.mul (lateral.contDiff.comp
    (contDiff_snd.sub contDiff_fst.fst)))).smul
    ((contDiff_fst.snd.sub contDiff_const).clm_apply (contDiff_snd.sub contDiff_fst.fst))

lemma frameCorrection_unit (z v) : frameCorrection z unit v = 0 := by simp [frameCorrection]

lemma frameCorrection_near (z T) :
    ∀ᶠ v in 𝓝 z, frameCorrection z T v = (T - unit) (v - z) := by
  have c : Continuous (fun v => |4 * lateral (v - z)|) := by fun_prop
  filter_upwards [c.continuousAt.eventually
    (gt_mem_nhds (show |4 * lateral (z-z)| < 1/8 from by norm_num))]
    with v e
  rw [frameCorrection, bump_one e.le, one_smul]

lemma frameCorrection_far {y z : Plane} (h : (1:ℝ)/4 < |4 * lateral (y - z)|)
    (T) : ∀ᶠ v in 𝓝 y, frameCorrection z T v = 0 := by
  have c : Continuous (fun v => |4 * lateral (v - z)|) := by fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with v e
  rw [frameCorrection, bump_zero e.le, zero_smul]

abbrev FramePair := FrameMap × FrameMap

def component (T : FramePair) (i : Bool) := cond i T.2 T.1

abbrev identityPair : FramePair := (unit, unit)

def adjust (T : FramePair) (p : ℝ × ℝ) (v : Plane) :=
  v + frameCorrection (Crossing.pos p.1 false p.2) T.1 v + frameCorrection
    (Crossing.pos p.1 true p.2) T.2 v

lemma frameCorrection_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E → Plane} {k : E → FrameMap} {v : E → Plane}
    (h : ContDiff ℝ ∞ z) (j : ContDiff ℝ ∞ k) (l : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => frameCorrection (z x) (k x) (v x)) := by
  have g := frameCorrection_smooth.comp ((h.prodMk j).prodMk l)
  exact g

lemma adjust_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → FramePair} {p : E → ℝ × ℝ} {v : E → Plane}
    (h : ContDiff ℝ ∞ T) (j : ContDiff ℝ ∞ p) (l : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => adjust (T x) (p x) (v x)) := by
  have a := frameCorrection_apply ((pos_smooth false).comp j) h.fst l
  have b := frameCorrection_apply ((pos_smooth true).comp j) h.snd l
  have c := (l.add a).add b
  exact c

lemma adjust_smooth :
    ContDiff ℝ ∞ (fun y : FramePair × (ℝ × ℝ) × Plane => adjust y.1 y.2.1 y.2.2) :=
  adjust_apply contDiff_fst contDiff_snd.fst contDiff_snd.snd

lemma adjust_none (p) : adjust identityPair p = id := by
  funext; simp [adjust, frameCorrection_unit]

lemma lateral_gap (e x : ℝ) (h : 3/4 < |x|) (i) :
    (1:ℝ)/4 < |4 * lateral (Crossing.pos e i x - Crossing.pos e (!i) x)| := by
  have s (t) : (1:ℝ)/4 < |4 * lateral (footprint t i - footprint t (!i))| := by
    rw [map_sub]
    unfold footprint
    have u (z) : lateral (FramedInsertion.pair z) = z.1 := rfl
    cases t <;> cases i <;> norm_num [u]
  obtain ⟨t, m⟩ : ∃ t, Crossing.far (3/4) t x := by
    rcases lt_or_ge 0 x with p|p
    · rw [abs_of_pos p] at h
      exact ⟨true, h⟩
    · rw [abs_of_nonpos p] at h
      exact ⟨false, show x < -(3/4) by linarith⟩
  rw [pos_far _ _ _ _ m, pos_far _ _ _ _ m]
  exact s t

lemma adjust_tip {e x : ℝ} {T : FramePair} (ok : |x| ≤ 3/4 → T = identityPair) (i) :
    adjust T (e, x) (Crossing.pos e i x) = Crossing.pos e i x ∧
    HasFDerivAt (adjust T (e, x)) (component T i) (Crossing.pos e i x) := by
  rcases le_or_gt |x| (3/4) with h|h
  · rw [ok h, adjust_none]
    cases i <;> exact ⟨rfl, hasFDerivAt_id _⟩
  let z := Crossing.pos e i x
  have g : adjust T (e, x) =ᶠ[𝓝 z] fun v => z + component T i (v-z) := by
    filter_upwards [frameCorrection_near z (component T i),
      frameCorrection_far (lateral_gap e x h i) (component T (!i))]
      with v a b
    cases i <;>
      simp only [adjust, component, z, Bool.not_false, Bool.not_true, Bool.cond_false,
          Bool.cond_true] at a b ⊢
    all_goals rw [a, b]; simp; try abel
  refine ⟨g.self_of_nhds.trans (by simp [z]), HasFDerivAt.congr_of_eventuallyEq ?_ g⟩
  simp only [map_sub]
  exact ((component T i).hasFDerivAt.sub_const _).const_add _

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Small transverse corrections. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open scoped ContDiff

lemma jac_cont :
    Continuous (fun y : FramePair × (ℝ × ℝ) × Plane =>
      fderiv ℝ (adjust y.1 y.2.1) y.2.2) :=
  (ContDiff.fderiv (m:=∞) (n:=∞)
    (f := fun y : FramePair × (ℝ × ℝ) × Plane => adjust y.1 y.2.1)
    (adjust_apply contDiff_fst.fst contDiff_fst.snd.fst contDiff_snd)
    contDiff_snd.snd (by simp)).continuous

def limits : Set (ℝ × ℝ) := Set.Icc (-(1/4)) (1/4) ×ˢ Set.Icc (-2) 2

def disc : Set Plane := Metric.closedBall 0 2

lemma limits_cp : IsCompact limits := isCompact_Icc.prod isCompact_Icc

def Permissible (T : FramePair) :=
  ∀ p ∈ limits, ∀ v ∈ disc,
    ‖adjust T p v‖ < 3 ∧
    0 < (fderiv ℝ (adjust T p) v).det ∧
    ‖fderiv ℝ (adjust T p) v - unit‖ < 1/2

lemma permissible : ∀ᶠ T in 𝓝 identityPair, Permissible T := by
  suffices s : ∀ᶠ T in 𝓝 identityPair, ∀ y ∈ limits ×ˢ disc,
      ‖adjust T y.1 y.2‖ < 3 ∧
      0 < (fderiv ℝ (adjust T y.1) y.2).det ∧
      ‖fderiv ℝ (adjust T y.1) y.2 - unit‖ < 1/2 from
    s.mono fun _ h p m v n => h (p, v) ⟨m, n⟩
  apply (limits_cp.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
  rintro y ⟨_, m⟩
  have b : ‖adjust identityPair y.1 y.2‖ < 3 := by
    rw [adjust_none]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using m : ‖y.2‖ ≤ 2) (by norm_num)
  have j : fderiv ℝ (adjust identityPair y.1) y.2 = unit := by
    rw [adjust_none, fderiv_id]
  have d : 0 < (fderiv ℝ (adjust identityPair y.1) y.2).det := by
    rw [j]
    simp [unit, ContinuousLinearMap.det]
  have e : ‖fderiv ℝ (adjust identityPair y.1) y.2 - unit‖ < 1/2 := by
    rw [j]; norm_num
  exact ((adjust_smooth.continuous.norm.continuousAt (x := (identityPair, y))).eventually
    (gt_mem_nhds b)).and (((jac_cont.continuousAt (x := (identityPair, y))).eventually (det_near d)).and
      (((jac_cont.sub (continuous_const (y := unit))).norm.continuousAt
        (x := (identityPair, y))).eventually (gt_mem_nhds e)))

lemma Permissible.inj {T} (h : Permissible T) {p} (m : p ∈ limits) :
    InjOn (adjust T p) disc := by
  intro u i v j e
  have a : ContDiff ℝ ∞ (adjust T p) :=
    adjust_apply contDiff_const contDiff_const contDiff_id
  have b := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun w => adjust T p w - w) (f' := fun w => fderiv ℝ (adjust T p) w - unit)
    (fun w _ => (((a.differentiable (by simp) w).hasFDerivAt).sub
      (hasFDerivAt_id w)).hasFDerivWithinAt)
    (fun w n => (h p m w n).2.2.le) (convex_closedBall ..) i j
  rw [e, sub_sub_sub_cancel_left, norm_sub_rev] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))) |>.symm

def ratio (i : Bool) (e x y : ℝ) (B : FrameMap) :=
  (jacobian i e x).inverse.comp (B.comp (jacobian i e y))

lemma ratio_same (i e x) : ratio i e x x unit = unit := by
  rw [ratio, unit, ContinuousLinearMap.id_comp,
    (invert (angle_pos ..)).inverse_comp_self]

lemma ratio_cont {A : Type} [TopologicalSpace A]
    {e x y : A → ℝ} {B : A → FrameMap}
    (i) (u : Continuous e) (v : Continuous x)
    (w : Continuous y) (s : Continuous B) :
    Continuous (fun z => ratio i (e z) (x z) (y z) (B z)) := by
  have p := (angle_smooth i).continuous.comp (u.prodMk v)
  have q := (angle_smooth i).continuous.comp (u.prodMk w)
  apply continuous_iff_continuousAt.mpr
  intro a
  have j : ContinuousAt ContinuousLinearMap.inverse (jacobian i (e a) (x a)) :=
    (inv_smoothGerm (angle_pos ..)).continuous
  have b := j.tendsto.comp (p.continuousAt (x := a))
  exact (show ContinuousAt (fun z => (jacobian i (e z) (x z)).inverse) a from b).clm_comp
    ((s.clm_comp q).continuousAt)

lemma criterion : ∃ S ∈ 𝓝 unit, ∃ ε : ℝ, 0 < ε ∧
    ∀ e x y, (e,x) ∈ limits → |y - x| ≤ ε → ∀ T,
    (∀ i, ∃ B ∈ S, component T i = ratio i e x y B) →
    Permissible T := by
  obtain ⟨U, m, V, n, d⟩ := mem_nhds_prod_iff.mp permissible
  have q : ∀ᶠ z : FrameMap × ℝ in 𝓝 (unit, 0),
      ∀ p ∈ limits, ∀ i, ratio i p.1 p.2 (p.2 + z.2) z.1 ∈ U ∩ V := by
    apply limits_cp.eventually_forall_of_forall_eventually
    intro p _
    apply eventually_all.mpr
    intro i
    have c : Continuous (fun z : (FrameMap × ℝ) × (ℝ × ℝ) =>
        ratio i z.2.1 z.2.2 (z.2.2 + z.1.2) z.1.1) :=
      ratio_cont i continuous_snd.fst continuous_snd.snd
        (continuous_snd.snd.add continuous_fst.snd) continuous_fst.fst
    exact (c.continuousAt (x := ((unit, 0), p))).eventually (by simp only [add_zero, ratio_same]; exact inter_mem m n)
  obtain ⟨S, g, J, j, b⟩ := mem_nhds_prod_iff.mp q
  obtain ⟨ε, a, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp j
  refine ⟨S, g, ε, a, fun e x y h f T l => ?_⟩
  have t (i) : component T i ∈ U ∩ V := by
    obtain ⟨B, m, k⟩ := l i
    have g := b (show (B, y-x) ∈ S ×ˢ J from
      ⟨m,s (by simpa [Metric.mem_closedBall] using f)⟩) (e,x) h i
    rw [k]
    simpa using! g
  exact d (show T ∈ U ×ˢ V from ⟨(t false).1, (t true).2⟩)

lemma straighten_cpBound : ∃ K : ℝ, 0 < K ∧
    ∀ e x, (e, x) ∈ limits → ∀ v, ‖v‖ ≤ 3 → ‖(straighten e x v, x)‖ < K := by
  obtain ⟨b, h⟩ := ((limits_cp.prod (isCompact_closedBall (0 : Plane) 3)).image
    ((straighten_smooth.continuous.prodMk continuous_fst.snd).norm)).bddAbove
  refine ⟨max (b+1) 1, lt_of_lt_of_le one_pos (le_max_right ..),
    fun e x m v n => lt_of_lt_of_le
      (lt_of_le_of_lt (h ?_) (lt_add_one b)) (le_max_left ..)⟩
  exact ⟨((e, x), v), ⟨m, by simpa [Metric.mem_closedBall]⟩, rfl⟩

structure CutoffData extends ChartBounds where
  clip : ℝ → ℝ
  smooth : ContDiff ℝ ∞ clip
  depth : ℝ
  valid : InteriorRadius depth
  stop : ConstantNearEnds clip depth
  same {x : ℝ} : |x| ≤ 3/4 → clip x = x
  limit (x) : |clip x| ≤ 1
  edge : ℝ
  short : 1 < edge
  long : edge ≤ 2
  bound {e x} : (e, x) ∈ limits → ∀ v, ‖v‖ ≤ 3 → ‖(straighten e x v, x)‖ < radiusFactor
  validAdjust {e x} : (e,x) ∈ limits → |x| < edge → ∀ T,
    (∀ i, ∃ B ∈ admissible, component T i = ratio i e x (clip x) B) → Permissible T

lemma cutoffData_exists : Nonempty CutoffData := by
  obtain ⟨S, m, ε, h, t⟩ := criterion
  obtain ⟨K, k, b⟩ := straighten_cpBound
  obtain ⟨δ, d, g⟩ := exists_between (lt_min (show (0 : ℝ) < 1/8 by norm_num)
    (show 0 < ε/2 by linarith))
  obtain ⟨s, y⟩ := lt_min_iff.mp g
  let a x := Real.smoothTransition (2 + (x-1)/δ)
  let c x := x + a x * (1-x) - a (-x)*(1-(-x))
  have smooth : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have flip x : c (-x) = -c x := by unfold c; rw [neg_neg]; ring
  have zero (x) (l : x ≤ 1 - 2*δ) : a x = 0 := by
    have g : (x-1)/δ ≤ -2 := (div_le_iff₀ d).mpr (by linarith)
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have fixed x (l : |x| ≤ 1 - 2*δ) : c x = x := by
    unfold c
    rw [zero x ((le_abs_self x).trans l), zero (-x) ((neg_le_abs x).trans l)]
    ring
  have far x (l : 1-δ < x) : c x = 1 := by
    have g : -1 ≤ (x-1)/δ := (le_div_iff₀ d).mpr (by linarith)
    have u : a x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    unfold c; rw [u, zero (-x) (by linarith)]; ring
  have bound (x) (j : 0 ≤ x) :
      |c x| ≤ 1 ∧ (x < 1+δ → |c x - x| ≤ ε) := by
    rcases lt_or_ge (1-δ) x with p|p
    · rw [far x p]
      exact ⟨by norm_num, fun _ => abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rcases le_or_gt x (1-2*δ) with n|n
    · rw [fixed x (by rwa [abs_of_nonneg j]), abs_of_nonneg j, sub_self, abs_zero]
      exact ⟨by linarith, fun _ => h.le⟩
    have lo : 0 ≤ a x := Real.smoothTransition.nonneg _
    have hi : a x ≤ 1 := Real.smoothTransition.le_one _
    unfold c
    rw [zero (-x) (by linarith), zero_mul, sub_zero]
    simp only [abs_le]
    have i := mul_nonneg lo (show 0 ≤ 1-x by linarith)
    have f := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1-x by linarith)
    exact ⟨⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩
  have both x : |c x| ≤ 1 ∧ (|x| < 1+δ → |c x - x| ≤ ε) := by
    rcases le_total 0 x with j|j
    · rw [abs_of_nonneg j]; exact bound x j
    have r := bound (-x) (neg_nonneg.mpr j)
    rw [flip, abs_neg, show -c x - -x = -(c x - x) by ring, abs_neg] at r
    rw [abs_of_nonpos j]
    exact r
  refine ⟨⟨⟨K,k,S,m⟩,c, by unfold c; fun_prop,1-δ,⟨by linarith,by linarith⟩,
    ?_, fun u => fixed _ (by linarith), fun x => (both x).1,1+δ,by linarith,by linarith,
    fun l => b _ _ l, fun l j => t _ _ _ l ((both _).2 j)⟩⟩
  rintro (_|_) x p
  · change x < -(1-δ) at p
    rw [← neg_neg x, flip, far (-x) (by linarith)]
    change -1 = c (-1)
    rw [flip, far _ (by linarith)]
  · change c x = c 1
    rw [far _ p, far _ (by linarith)]

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
