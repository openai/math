module

public import OAI.DifferentialTopology.Handles.WhitneyDisk.TiltChart

/-! Controlling the framing along the lower arc of the bigon. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.WhitneyDisk

def lowerPole : unitCircle := ⟨-Complex.I, by simp⟩
def straightenedBoundary (r : ℝ) (x : unitCircle) : complexTwoSpace :=
    straightenParabola (scaledDiskChart r (circleInPlane x))
def axialCoordinate (r : ℝ) (x : unitCircle) : ℝ := (straightenedBoundary r x).1.re
def lowerArc (r δ : ℝ) : Set unitCircle := (straightenedBoundary r) ⁻¹' ball 0 δ

@[fun_prop] lemma smoothAt_straightenedBoundary (r x) : SmoothAt (straightenedBoundary r) x := by
 have h z := (diffeoOn_planeToBigon univ).prodMap (DiffeoOn.id (univ : Set ℂ)) |>.smoothAt z ⟨trivial, trivial⟩
 exact ((smoothAt_circleInPlane _).thenComp (SmoothAt.lin (radialScaling r) _) |>.thenComp (h _)).thenComp (smoothAt_straightenParabola _)
lemma continuous_straightenedBoundary (r) : Continuous (straightenedBoundary r) :=
    continuous_iff_continuousAt.mpr fun _ => (smoothAt_straightenedBoundary r _).continuousAt
lemma straightenedBoundary_fst (r x) : (straightenedBoundary r x).1 =
    (signedSigmoid (r*x.val.re) : ℝ) := by
 change toComplex (signedSigmoid (r • (circleInPlane x).1).re) (0 : ℂ).im = _
 simp [circleInPlane]
lemma straightenedBoundary_snd (r x) : (straightenedBoundary r x).2 =
    ((1-signedSigmoid (r*x.val.re)^2)*sigmoid (r*x.val.im) : ℝ) := by
 change toComplex ((planeToBigon (r • x.val)).im-(planeToBigon (r • x.val)).re^2) (0 : ℂ).re = _
 simp [planeToBigon]

lemma axialCoordinate_eq (r x) : axialCoordinate r x = signedSigmoid
    (r*x.val.re) := by simp [axialCoordinate, straightenedBoundary_fst]
@[simp] lemma axialCoordinate_0 (r) : axialCoordinate r lowerPole = 0 := by simp [axialCoordinate_eq, lowerPole]
@[fun_prop] lemma smoothAt_axialCoordinate (r x) : SmoothAt (axialCoordinate r) x := by
 exact (smoothAt_straightenedBoundary r x).thenComp (g := fun z => z.1.re) (by fun_prop)
variable {r δ : ℝ}
lemma lowerPole_in (v:0<δ):∀ᶠr in atTop,lowerPole∈lowerArc r δ:=by
 have a : Tendsto (fun r => Real.exp (-r)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
 have j : Tendsto (fun r => sigmoid (-r)) atTop (𝓝 0) := by
   simpa [sigmoid] using! a.div ((tendsto_const_nhds (x := (1 : ℝ))).add a) (by simp)
 filter_upwards [j.eventually (gt_mem_nhds v)] with r hr
 show straightenedBoundary r lowerPole ∈ ball 0 δ
 rw[mem_ball_zero_iff, Prod.norm_def, straightenedBoundary_fst, straightenedBoundary_snd]
 simpa [lowerPole, v, abs_of_pos (sigmoid_mem_unitInterval _).1] using! (show max 0 (sigmoid (-r))<δ from max_lt v hr)

variable {x : unitCircle}

lemma realPart_eq_of_axialCoordinate_eq (p : 0<r) {y : unitCircle}
    (h : axialCoordinate r x = axialCoordinate r y) : x.val.re = y.val.re := by
 exact mul_left_cancel₀ p.ne' (by
    rw [axialCoordinate_eq, axialCoordinate_eq] at h; simpa using congr_arg inverseSignedSigmoid h)
lemma im_neg_on_lowerArc (p : 0<r) (s : δ<1/4) (v : x ∈ lowerArc r δ) :
    x.val.im<0 := by
 have w := mem_ball_zero_iff.mp v
 rw [Prod.norm_def, straightenedBoundary_fst, straightenedBoundary_snd] at w
 simp only [Complex.norm_real, Real.norm_eq_abs, max_lt_iff, abs_lt] at w
 obtain ⟨⟨l, h⟩,-, u⟩ := w
 have q : signedSigmoid (r*x.val.re)^2<1/4 := by nlinarith
 by_contra! t
 have i : sigmoid (r*x.val.im) ≥ 1/2 := by
   unfold sigmoid
   rw [ge_iff_le, le_div_iff₀ (by positivity)]
   linarith [Real.one_le_exp_iff.mpr (mul_nonneg p.le t)]
 nlinarith

lemma re_sq_add_im_sq (x : unitCircle) : x.val.re^2+x.val.im^2 = 1 := by
 rw [pow_two, pow_two,←Complex.normSq_apply,←Complex.sq_norm, unitSphere.unit]; norm_num

lemma axialCoordinate_injectiveOn_lowerArc {y : unitCircle} (a : x.val.im<0) (b : y.val.im<0)
    (p : 0<r)
   (h : axialCoordinate r x = axialCoordinate r y) : x = y := by
 have := realPart_eq_of_axialCoordinate_eq p h
 have s := re_sq_add_im_sq x
 rw [this] at s
 refine Subtype.ext (Complex.ext this ?_)
 nlinarith [re_sq_add_im_sq y]

def lowerSemicircle (u : ℝ) := radialDirection (toComplex u (-Real.sqrt (1-u^2)))
@[fun_prop] lemma smoothAt_lowerSemicircle {u : ℝ} (h : u^2<1) : SmoothAt lowerSemicircle u := by
 have : 0<Real.sqrt (1-u^2) := Real.sqrt_pos.mpr <|sub_pos.mpr h
 have n : toComplex u (-Real.sqrt (1-u^2)) ≠ 0 := fun w =>
   this.ne (neg_eq_zero.mp (congr_arg Complex.im w)).symm
 have t := sub_pos.mpr h
 unfold lowerSemicircle
 fun_prop (disch := first|assumption|positivity)

lemma lowerSemicircle_at (w : x.val.im<0) : lowerSemicircle x.val.re = x := by
 unfold lowerSemicircle
 rw[show 1-x.val.re^2 = x.val.im^2 from by linarith [re_sq_add_im_sq x], Real.sqrt_sq_eq_abs,
    abs_of_neg w, neg_neg, toComplex_pair, radialDirection_at]

lemma axialCoordinate_lowerSemicircle (p : 0<r) (w : x.val.im<0) : LocalDiffeoAt
    (axialCoordinate r) x := by
 let g : ℝ → unitCircle := fun t => lowerSemicircle (inverseSignedSigmoid t/r)
 have h (x) : inverseSignedSigmoid (axialCoordinate r x)/r = x.val.re := by simp[axialCoordinate_eq, p.ne']
 refine LeftInverseGerm.immersionAt (g := g) (f := axialCoordinate r) (x := x) ⟨smoothAt_axialCoordinate ..,?_,?_⟩
    |>.localDiffeoAt_of_dim_eq (by simp [size_unitCircle, localDim_eq_finrank])
 · have v := smoothAt_inverseSignedSigmoid (t := axialCoordinate r x) (axialCoordinate_eq .. ▸ signedSigmoid_sq_lt_one _)
   exact (show SmoothAt (fun t => inverseSignedSigmoid t/r) (axialCoordinate r x) by fun_prop (disch := simp[p.ne'])).thenComp
    (smoothAt_lowerSemicircle (u := inverseSignedSigmoid (axialCoordinate r x)/r) ((h x).symm ▸ show x.val.re^2<1 from by
      nlinarith [re_sq_add_im_sq x]))
 filter_upwards [show ∀ᶠy:unitCircle in 𝓝 x,y.val.im<0 from
    (Complex.continuous_im.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds w)]
      with y t
 show lowerSemicircle _ = y
 rw[h, lowerSemicircle_at t]

lemma lowerArc_diffeoOn (p : 0<r) (s : δ<1/4) :
    DiffeoOn (axialCoordinate r) (lowerArc r δ) :=
 ⟨fun _ v => axialCoordinate_lowerSemicircle p (im_neg_on_lowerArc p s v),
   fun _ v _ w => axialCoordinate_injectiveOn_lowerArc (im_neg_on_lowerArc p s v) (im_neg_on_lowerArc p s w) p⟩

lemma extend_rotation_from_lowerArc (p : 0<r) (d : 0<δ) (s : δ<1/4) (h : lowerPole ∈ lowerArc r δ) :
    ∃ V : Set unitCircle, IsOpen V ∧ V.Nonempty ∧
    ∀ F : unitCircle → unitCircle, (∀ x, SmoothAt F x) → EqOn F 1 Vᶜ →
     ∃ f : ℝ → unitCircle, SupportedRotation δ f ∧
        (∀ x ∈ lowerArc r δ, f (axialCoordinate r x) = F x) ∧
        (∀ x ∉ lowerArc r δ, F x = 1) := by

 classical
 have o : IsOpen (lowerArc r δ) := isOpen_ball.preimage (continuous_straightenedBoundary r)
 have z := lowerArc_diffeoOn p s
 obtain ⟨e, x, y⟩ := z.exists_partialHomeomorph o
 have l : lowerPole ∈ e.source := x.symm ▸ h
 have g : e lowerPole = 0 := (congr_fun y _).trans (axialCoordinate_0 _)
 obtain ⟨K, ⟨k, j⟩, L⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem (e.open_source.mem_nhds l)
    ((e.continuousAt l).tendsto.abs.eventually (eventually_lt_nhds
       (show |e lowerPole|<δ/2 from by rw[g, abs_zero]; positivity))))
 refine ⟨interior K, isOpen_interior, ⟨_, mem_interior_iff_mem_nhds.mpr k⟩,?_⟩

 intro F b u
 let f (t : ℝ) := if t ∈ e.target then F (e.symm t) else (1 : unitCircle)
 have i (a : unitCircle) (w : a ∈ e.source) : f (e a) = F a := by
   simp [f, e.map_source w, e.left_inv w]

 have off (t) (w : t ∉ e '' K) : f t = 1 := by
   by_cases a : t ∈ e.target
   · rw[←e.right_inv a, i _ (e.map_target a)]
     exact u <|fun c => w ⟨_, interior_subset c, e.right_inv a⟩
   simp[f, a]
 refine ⟨f, ⟨?_, fun t a => off _ ?_⟩, fun a w => ?_, fun a w =>
     u (fun c => w (x ▸ (L (interior_subset c)).1))⟩
 · intro t
   by_cases a : t ∈ e.target
   · have r : DiffeoOn e e.source := by rwa [x, y]
     refine (((r.symm.localDiffeoAt _ a).smoothAt).thenComp (b _)).congrOfEqOnNhd ?_
     exact (e.open_target.eventually_mem a).mono fun _ m => ite_eq_left m
   have r : IsClosed (e '' K) := (j.image_of_continuousOn
      (e.continuousOn.mono (L.trans inter_subset_left))).isClosed
   refine (show SmoothAt (fun _ => 1 : ℝ → unitCircle) t from by fun_prop).congrOfEqOnNhd ?_
   exact (r.isOpen_compl.eventually_mem (x := t) (fun ⟨_, w, v⟩ => a (v ▸ e.map_source (L w).1))).mono off
 · rintro ⟨h, d, rfl⟩
   exact (L d).2.not_ge a.le
 rw [←y]
 exact i _ (x.symm ▸ w)

end DifferentialTopology.Handles.WhitneyDisk

end

end

end OAI
