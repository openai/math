module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Z.SoftKernelBoundAndFeedback


open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Function Filter Metric

namespace PressureFeedback.ChamberPackets.Z

open FieldOps
open scoped FastNormed FastVector FastPacket ContDiff Topology

variable {p : CostBounds} [p.Ready] {c : Camera p}
variable {k : ℕ} {s : Stage c k} {a b : Slot} {A B d : ℝ} {X Y η z : Film R3}

/-!
## Variation of Biot–Savart in physical coordinates
-/

section Stroke

variable {w r : R3 → R3}

def arm (i : Fin 3) : R3 →L[ℝ] R3 := (crossCLM ℝ).flip (unitVec i)

theorem norm_arm (i) : ‖arm i‖ ≤ 1 := by
  refine (arm i).opNorm_le_bound zero_le_one fun x => ?_
  simpa [arm] using norm_cross_le x (unitVec i)

theorem Test.armed (hw : Test w) (i) : Test (arm i ∘ w) :=
  ⟨(arm i).contDiff.comp hw.smooth, hw.compact.comp_left (map_zero _)⟩

theorem Test.rot (hw : Test w) : Test (curl w) :=
  ⟨contDiff_curl hw.smooth (by simp), hasCompactSupport_diffOp (hf := hw.compact) curl_op⟩

theorem Test.crossed (hr : Test r) (hw : ContDiff ℝ ∞ w) :
    Test (fun x => cross (r x) (w x)) :=
  ⟨contDiff_cross hr.smooth hw, hr.compact.mono fun _ hx he => hx (by simp [he])⟩

theorem Test.dotted (hr : Test r) (hw : ContDiff ℝ ∞ w) :
    Test (fun x => dot (w x) (r x)) :=
  ⟨contDiff_dot hw hr.smooth, hr.compact.mono fun _ hx he => hx (by simp [he])⟩

variable [KernelTheory]

theorem W_arm (hw : Test w) (i) (x) : W (arm i ∘ w) x = biotSavart 0 w x i := by
  let d : R3 →L[ℝ] ℝ := dotCLM ℝ (unitVec i)
  symm
  rw [← dot_unitVec_left, biotSavart_eq_conv]
  change d (∫ y, bsKernel 0 (x - y) (w y)) = ∫ y, newtonDivKernel 0 (x - y) (arm i (w y))
  rw [← d.integral_comp_comm (bsKernel_bound.conv_int one_pos hw.cts (.inr hw.compact) x)]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => dot_cross (unitVec i)
    (ofRealVec ℝ (grad (newtonKernel 0) (x - y))) (w y))

/-- Source in the velocity variation. The two matrices acting here are
the linearizations of the cofactor correction and tilt. -/
def stroke (i : Fin 3) (m : M3) (w g : R3) :=
  linAdj m (arm i w) - arm i (linAdj m w) + (linAdj m - transp m) g

private theorem stroke_eq (hw : Test w) (hd : coordDivergence w = 0) (hr : Test r) (i) (x) :
    let a := arm i ∘ w
    let g := H a
    let b := P a
    stroke i (fderiv ℝ r x) (w x) (g x) =
      arm i (curl (fun y => cross (r y) (w y)) x) -
        (curl (fun y => cross (r y) (b y)) x +
        grad (fun y => dot (g y) (r y)) x) := by
  intro a g b
  have ha : Test a := hw.armed i
  have dg : DifferentiableAt ℝ g x := (acts_H.smooth ha).differentiable (by simp) _
  have sym : transp (jacobian g x) = jacobian g x :=
    jacobian_grad_symm ((acts_W.smooth ha).contDiffAt.of_le (by norm_cast))
  have db : DifferentiableAt ℝ b x := (ha.diff x).add dg
  have bd : coordDivergence b = 0 := divg_P ha
  have div : mtrace (fderiv ℝ r x) =
    coordDivergence r x := by rw [← jacobian_eq_fderiv, mtrace_jacobian]
  have bb : b x = arm i (w x) + g x := rfl
  have db_eq : fderiv ℝ b x = (arm i).comp (fderiv ℝ w x) + fderiv ℝ g x :=
    (((arm i).hasFDerivAt.comp x (hw.diff x).hasFDerivAt).add dg.hasFDerivAt).fderiv
  rw [curl_cross (hr.diff x) (hw.diff x), curl_cross (hr.diff x) db,
    grad_dot dg (hr.diff x), sym, hd, bd, stroke, linAdj_eq, div]
  simp only [jacobian_eq_fderiv, advect_eq_fderiv, db_eq,
    bb, map_add, Pi.zero_apply, zero_smul, add_zero,
    map_sub, map_smul, smul_add, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, one_apply_eq_self]
  abel

theorem W_stroke (hw : Test w) (hd : coordDivergence w = 0) (hr : Test r) (i) (x) :
    W (fun y => stroke i (fderiv ℝ r y) (w y) (H (arm i ∘ w) y)) x =
      dot (H (arm i ∘ w) x) (r x) + P (fun y => cross (r y) (w y)) x i := by
  let a := arm i ∘ w
  let u y := cross (r y) (w y)
  let v y := cross (r y) (P a y)
  let e y := dot (H a y) (r y)
  have hu : Test u := hr.crossed hw.smooth
  have hv : Test v := hr.crossed (acts_P.smooth (hw.armed i))
  have he : Test e := hr.dotted (acts_H.smooth (hw.armed i))
  have eq : (fun y => stroke i (fderiv ℝ r y) (w y) (H (arm i ∘ w) y)) =
      (arm i ∘ curl u) - (curl v + grad e) :=
    funext fun y => stroke_eq hw hd hr i y
  have dv : coordDivergence (curl v) = 0 := funext fun _ => coordDivergence_curl hv.two.contDiffAt
  rw [eq, W_perturb (hu.rot.armed i) hv.rot dv he, Pi.add_apply, W_arm hu.rot, ← P_eq hu, add_comm]

end Stroke

/-!
## Variation in wall labels
-/

section Onset

variable (i : Fin 3)

/-- Vorticity sampled through the configuration. -/
def load (X η : Film R3) := applyTo (quad (ij X)) η

def armField (f : Film R3) : Film R3 := fun t x => arm i (f t x)

/-- Source for coordinate i of velocity as W-potential. -/
def velSrc (X η : Film R3) := armField i (load X η)

/-- Physical gradient of coordinate i of velocity, sampled and lensed. -/
def velGrad (c : Camera p) (X η : Film R3) := hear c H X (velSrc i X η)

def armComm (i : Fin 3) (m : Film M3) (w : Film R3) :=
  applyTo m (armField i w) - armField i (applyTo m w)

/-- Commutator and feedback contributions to velocity source, as
bilinear map between matrix pairs and vector pairs. -/
def mix (i) (m n : Film M3) (w g : Film R3) :=
  armComm i m w + applyTo n g

/-- Variation source: pay as a mix; identify using stroke. -/
def varSrc (c : Camera p) (X η : Film R3) (m : Film M3) :=
  mix i (lin m) (lin m - tp m) (load X η) (velGrad i c X η)

def speed (c : Camera p) (X η : Film R3) := c.wall.lens • fun t => vortex (X t) (η t)
def variation (c : Camera p) (X η z : Film R3) :=
  c.wall.lens • fun t => vortexVariation (X t) (η t) (z t)
def coord (f : Film R3) : Film ℝ := fun t x => f t x i

omit [p.Ready] in
theorem Parcel.arm_map {u} (h : Parcel s a u A) : Parcel s a (armField i u) A :=
  ⟨h.ok, h.ball.map_one _ (norm_arm i), h.here.clm (fun _ _ => arm i)⟩

namespace Pose

variable (hx : Pose s a X) (hp : Parcel s a η A)

include hx hp

theorem load_price : Parcel s a (load X η) (p.a 881.3 * A) := by
  refine ((hp.actOn (hx.inv.adjug s.ok hx.ok s.lo)).weaken (by spend [hp.nonneg])).congr ?_
  intro t x
  simp only [load, quad, applyTo, cap, Pi.smul_apply']
  rcases le_or_gt ‖x‖ (1.75 * c.wall.D) with h | h
  · rw [Wall.shade_one s.ok.wall_pos t h, one_smul]
  · simp [(hp.here.weaken s.ok.wall_pos (by norm_num)) t x h]

theorem velSrc_price : Parcel s a (velSrc i X η) (p.a 881.3 * A) :=
  (hx.load_price hp).arm_map i

section

omit hp

theorem carry_load (t x) : carry (X t) (η t) (X t x) = load X η t x := by
  rw [carry, pullTwo, jacobian_eq_fderiv, ofRealMat_real,
    hx.moves.fderiv_inv_apply, hx.moves.inv_apply]
  rfl

theorem carry_push (t) : carry (X t) (η t) = load X η t ∘ invFun (X t) := by
  funext y; rw [comp_apply, ← hx.carry_load, hx.moves.apply_inv]

theorem velSrc_push (t) :
    velSrc i X η t ∘ invFun (X t) = arm i ∘ carry (X t) (η t) := by
  rw [hx.carry_push]; rfl

end

theorem carried (t) : Test (carry (X t) (η t)) := by
  rw [hx.carry_push]
  exact ((hx.load_price hp).test t).push hx.moves t

omit hp in
theorem varSrc_value {m : Film M3} (hm : c.wall.Here m) (t x) :
    varSrc i c X η m t x =
      stroke i (m t x) (carry (X t) (η t) (X t x))
        (H (arm i ∘ carry (X t) (η t)) (X t x)) := by
  simp only [varSrc, mix, armComm, stroke, armField, applyTo, lin, tp, velGrad, hear_apply, seen,
    hx.velSrc_push, comp_apply, hx.carry_load, Pi.add_apply, Pi.sub_apply]
  rcases le_or_gt ‖x‖ (1.73 * c.wall.D) with h | h
  · rw [Wall.lens_one s.ok.wall_pos t h, one_smul]
  · simp [(hm.weaken s.ok.wall_pos (by norm_num)) t x h, transp_zero]

variable [KernelTheory]

theorem speed_coord : coord i (speed c X η) = hear c W X (velSrc i X η) := by
  funext t x
  rw [hear_apply, seen, hx.velSrc_push, comp_apply, W_arm (hx.carried hp t)]
  rfl

theorem shift_coord (t x v) :
    (fderiv ℝ (vortex (X t) (η t)) x) (ij X t x v) i =
      dot (H (arm i ∘ carry (X t) (η t)) (X t x)) v := by
  let w := carry (X t) (η t)
  have hw : Test w := hx.carried hp t
  have ds : ContDiff ℝ ∞ (biotSavart 0 w) := by
    rw [biotSavart_eq_conv]
    exact bsKernel_bound.contDiff_conv one_pos hw.smooth (.inr hw.compact)
  let j : R3 →L[ℝ] ℝ := dotCLM ℝ (unitVec i)
  have ji y : j y = y i := dot_unitVec_left ..
  have e : W (arm i ∘ w) = j ∘ biotSavart 0 w :=
    funext fun y => (W_arm hw i y).trans (ji _).symm
  have b : fderiv ℝ (X t) x (ij X t x v) = v := by
    change (dx X * ij X) t x v = _
    rw [mul_ij hx.moves]; rfl
  change _ = dot (grad (W (arm i ∘ w)) (X t x)) v
  have d := ds.differentiable (by simp) (X t x)
  rw [vortex, fderiv_comp x d (hx.good.diff t x), ContinuousLinearMap.comp_apply, b,
    dot_grad_real, e, (j.hasFDerivAt.comp _ d.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ji]

/-- Identify the variation source after applying W. This uses
solenoidality of the vorticity. -/
theorem variation_coord (hd : ∀ t, coordDivergence (η t) = 0) (hz : Parcel s a z B)
    {m : Film M3} (hm : c.wall.Here m) (he : m = dx z * ij X) :
    coord i (variation c X η z) = hear c W X (varSrc i c X η m) := by
  funext t x
  let w := carry (X t) (η t)
  have hw : Test w := hx.carried hp t
  have dw : coordDivergence w = 0 := funext fun y => by
    unfold w
    rw [carry, coordDivergence_pullTwo ((hx.moves.good_inv.smooth t).of_le (by norm_cast)).contDiffAt
      (hp.good.diff t _), hd, Pi.zero_apply, mul_zero]
    rfl
  let r := z t ∘ invFun (X t)
  have hr : Test r := (hz.test t).push hx.moves t
  have dm y : fderiv ℝ r y = m t (invFun (X t) y) := by
    rw [he, fderiv_comp y (hz.good.diff t _) (hx.moves.good_inv.diff t _), hx.moves.fderiv_inv]
    rfl
  let g := H (arm i ∘ w)
  have oe : varSrc i c X η m t ∘ invFun (X t) =
      fun y => stroke i (fderiv ℝ r y) (w y) (g y) := by
    funext y
    rw [comp_apply, hx.varSrc_value i hm, hx.moves.apply_inv, dm]
  let n y := cross (z t y) (w (X t y))
  have hn : Test n := (hz.test t).crossed (hw.smooth.comp (hx.good.smooth t))
  have ne : n ∘ invFun (X t) = fun y => cross (r y) (w y) := funext fun y => by
    simp [n, r, hx.moves.apply_inv]
  have re : r (X t x) = z t x := by simp [r, hx.moves.inv_apply]
  rw [hear_apply, seen, oe]
  change c.wall.lens t x •
      ((fderiv ℝ (vortex (X t) (η t)) x) (ij X t x (z t x)) i + project (X t) n x i) =
    c.wall.lens t x • W (fun y => stroke i (fderiv ℝ r y) (w y)
      (H (arm i ∘ w) y)) (X t x)
  rw [W_stroke hw dw hr, re, hx.shift_coord i hp, project_seen hn hx.moves, seen, ne]
  rfl

end Pose

end Onset

/-!
## Velocity and Lipschitz response
-/

section Velocity

theorem Parcel.armComm_price {m w} (h : Parcel s a m A) (g : Ball c k a w B) (i) :
    Parcel s a (armComm i m w) (p.a 880.2 * A * B) :=
  ((h.act (g.map_one _ (norm_arm i))).sub ((h.act g).arm_map i)).weaken
    (by spend [h.nonneg, g.nonneg])

namespace Duo

variable (h : Duo s a X Y d)

include h

theorem load_eq (η : Film R3) :
    load Y η = load X η + applyTo (corr (changeOf X Y)) (load X η) := by
  have e : ij Y = ij X * (1 + changeOf X Y) := by
    rw [changeOf_eq h.right.moves, ← mul_assoc, ij_mul h.left.moves, one_mul]
  funext t x
  rw [load, e]
  simp only [load, applyTo, quad, corr_cofac, cofac, sub_apply, one_apply_eq_self,
    Pi.add_apply, Pi.mul_apply, Pi.one_apply, adjug_mul]
  rw [add_sub_cancel]
  rfl

theorem brace_velSrc (η i) :
    brace X Y (velSrc i X η) (velSrc i Y η) = armComm i (corr (changeOf X Y)) (load X η) := by
  unfold brace velSrc armComm
  rw [h.load_eq]
  funext t x
  simp [armField]

variable (hp : Parcel s a η A)

include hp

theorem load_lip : Ball c k a (load X η - load Y η) (p.a 881.4 * A * d) := by
  rw [h.load_eq, sub_add_cancel_left]
  exact ((h.change.correction h.crude).act (h.left.load_price hp).ball).ball.neg.weaken
    (by spend [h.nonneg, hp.nonneg])

theorem velSrc_lip [KernelTheory] [RatesCZ p] (gap : Gap p a b 3) (i) :
    PlusBall c k b (coord i (speed c X η - speed c Y η)) (p.a 881.8 * A * d) ∧
    Ball c k b (velGrad i c X η - velGrad i c Y η) (p.a 881.8 * A * d) := by
  have hc := (h.change.correction h.crude).armComm_price (h.left.load_price hp).ball i
  obtain ⟨hw, hh⟩ := h.lip gap (h.left.velSrc_price i hp) (h.right.velSrc_price i hp).test
    (by rw [h.brace_velSrc]; exact hc.weaken (by spend [h.nonneg, hp.nonneg]))
  rw [← h.left.speed_coord i hp, ← h.right.speed_coord i hp] at hw
  exact ⟨hw.weaken (by spend [h.nonneg, hp.nonneg]),
    hh.weaken (by spend [h.nonneg, hp.nonneg])⟩

end Duo

omit [p.Ready] in
theorem plus_coord {u : Film R3} (hc : c.Ok) (hu : ∀ i, PlusBall c k a (coord i u) A) :
    PlusBall c k a u (3 * A) := by
  have hn i : ‖(gradCoeff i : ℝ →L[ℝ] R3)‖ ≤ 1 := grad_op.le i
  simpa [coord, sum_unitVec] using PlusBall.sum_apply (I := Finset.univ) hc
    fun i _ => (hu i).map_one _ (hn i) hc

variable [KernelTheory] [RatesCZ p]

theorem Pose.velGrad_price (hx : Pose s a X) (hp : Parcel s a η A) (gap : Gap p a b 1) (i) :
    Ball c k b (velGrad i c X η) (p.a 881.6 * A) :=
  (hx.solve gap (hx.velSrc_price i hp)).weaken (by spend [hp.nonneg])

theorem Pose.velocity (hx : Pose s a X) (hp : Parcel s a η A) (gap : Gap p a b 2) :
    PlusBall c k b (speed c X η) (p.a 885 * A) := by
  have h i := hx.gain gap (hx.velSrc_price i hp)
  simp_rw [← hx.speed_coord _ hp] at h
  exact (plus_coord s.ok h).weaken
    (by spend [hp.nonneg])

theorem Duo.velocity (h : Duo s a X Y d) (hp : Parcel s a η A) (gap : Gap p a b 3) :
    PlusBall c k b (speed c X η - speed c Y η) (p.a 885 * A * d) :=
  (plus_coord s.ok (fun i => (h.velSrc_lip hp gap i).1)).weaken
    (by spend [hp.nonneg, h.nonneg])

end Velocity

/-!
## Quadratic remainder at the source
-/

section Expansion

theorem mix_mat (i m n m' n' w g) :
    mix i m n w g - mix i m' n' w g = mix i (m - m') (n - n') w g := by
  funext t x
  simp [mix, armComm, armField, applyTo]
  abel

theorem mix_vec (i m n w g w' g') :
    mix i m n w g - mix i m n w' g' = mix i m n (w - w') (g - g') := by
  funext t x
  simp [mix, armComm, armField, applyTo]
  abel

/-- A convenient decomposition of the difference of the two mixed terms
in the feedback formula, minus its differential. -/
theorem mix_remainder (i m n w g w' g' w₀ g₀) :
    let u := lin (m - n)
    let v := u - tp (m - n)
    let q := quad m - quad n
    mix i (corr m) (tilt m) w g - mix i (corr n) (tilt n) w' g' - mix i u v w₀ g₀ =
      mix i (corr m) (tilt m) (w - w') (g - g') +
      mix i q q w' g' +
      mix i u v (w' - w₀) (g' - g₀) := by
  intro u v q
  have ul : u = lin m - lin n := by funext t x; exact map_sub linAdj ..
  have tl : tp (m - n) = tp m - tp n := by funext t x; exact map_sub (transpCLM ℝ) ..
  have e₁ : corr m - corr n - u = q := by rw [ul]; unfold corr q; abel
  have e₂ : tilt m - tilt n - v = q := by
    unfold tilt v
    rw [tl, ← e₁]
    abel
  have h : mix i q q w' g' =
      mix i (corr m) (tilt m) w' g' - mix i (corr n) (tilt n) w' g' -
      mix i u v w' g' := by rw [mix_mat, mix_mat, e₁, e₂]
  rw [h, ← mix_vec _ _ _ w g, ← mix_vec _ u v]
  abel

theorem Duo.hat_mix (h : Duo s a X Y d) (i η) :
    hatField c X Y (velSrc i X η) = velSrc i Y η +
      mix i (corr (changeOf X Y)) (tilt (changeOf X Y)) (load X η) (velGrad i c X η) := by
  rw [← sub_eq_iff_eq_add', brace_eq, h.brace_velSrc]
  rfl

theorem Parcel.quad_sub {m n}
    (h : Parcel s a (m - n) A) (hm : Parcel s a m B) (hn : Parcel s a n B) :
    Parcel s a (quad m - quad n) (p.a 880.2 * A * B) := by
  refine (((h.product hm).add (hn.product h)).weaken (by spend [h.nonneg, hm.nonneg])).congr ?_
  intro t x
  simp [quad, polar]

theorem Parcel.mix_price {m n w g} {B A' B' : ℝ}
    (hm : Parcel s a m A) (hn : Parcel s a n A') (hw : Ball c k a w B) (hg : Ball c k a g B') (i) :
    Parcel s a (mix i m n w g) (p.a 880.2 * A * B + p.a 880.15 * (A' * B')) :=
  (hm.armComm_price hw i).add (hn.act hg)

theorem Duo.hat_test [KernelTheory] [RatesCZ p] (h : Duo s a X Y d) (hp : Parcel s a η A)
    (gap : Gap p a b 3) (i t) :
    Test (hatField c X Y (velSrc i X η) t) := by
  have hh := h.slot gap.dst gap.le
  have ph := hp.slot gap.dst gap.le
  rw [h.hat_mix]
  exact ((hh.right.velSrc_price i ph).add ((hh.change.correction hh.crude).mix_price
    (hh.change.tilted hh.crude) (hh.left.load_price ph).ball
    (h.left.velGrad_price hp (gap.shorter (by decide)) i) i)).test t

variable {Z : Film R3} {e : ℝ}

namespace Duo

theorem delta_eq (h : Duo s a X Y e) (Z) :
    changeOf X Z - changeOf Y Z = dx (X - Y) * ij Z := by
  rw [changeOf, changeOf, ← sub_mul, sub_sub_sub_cancel_right, h.der_diff]

theorem delta_price (h : Duo s a X Y e) (hz : Pose s a Z) :
    Parcel s a (changeOf X Z - changeOf Y Z) (p.a 881.21 * e) := by
  rw [h.delta_eq, h.der_diff]
  exact (h.derivative_mul hz.inv).weaken (by spend [h.nonneg])

variable [KernelTheory] [RatesCZ p]

theorem remainder (h : Duo s a X Y e) (hx : Duo s a X Z d) (hy : Duo s a Y Z d)
    (hp : Parcel s a η A) (gap : Gap p a b 3) (i) :
    Parcel s b (hatField c X Z (velSrc i X η) - hatField c Y Z (velSrc i Y η) -
      varSrc i c Z η (changeOf X Z - changeOf Y Z)) (p.a 882 * A * d * e) := by
  have xb := hx.slot gap.dst gap.le
  have yb := hy.slot gap.dst gap.le
  have db := (h.delta_price hx.right).slot gap.dst gap.le
  have q := db.quad_sub xb.change yb.change
  have p₁ := (xb.change.correction xb.crude).mix_price (xb.change.tilted xb.crude)
    ((h.load_lip hp).slot s.ok gap.le) (h.velSrc_lip hp gap i).2 i
  have p₂ := q.mix_price q ((hy.left.load_price hp).ball.slot s.ok gap.le)
    (hy.left.velGrad_price hp (gap.shorter (by decide)) i) i
  have p₃ := db.linear.mix_price (db.linear.sub db.transp)
    ((hy.load_lip hp).slot s.ok gap.le) (hy.velSrc_lip hp gap i).2 i
  rw [hx.hat_mix, hy.hat_mix, varSrc, add_sub_add_left_eq_sub, mix_remainder]
  exact ((p₁.add p₂).add p₃).weaken (by spend [h.nonneg, hx.nonneg, hp.nonneg])

theorem expansion (h : Duo s a X Y e) (hx : Duo s a X Z d) (hy : Duo s a Y Z d)
    (hp : Parcel s a η A) (hd : ∀ t, coordDivergence (η t) = 0) (gap : Gap p a b 5) :
    PlusBall c k b (speed c X η - speed c Y η - variation c Z η (X - Y)) (p.a 885 * A * d * e) := by
  obtain ⟨u, l, r⟩ := gap.cut 3 2
  have hz := hx.right
  refine (plus_coord (A := p.a 881.5 * (p.a 882 * A * d * e)) s.ok (fun i => ?_)).weaken
    (by spend [h.nonneg, hx.nonneg, hp.nonneg])
  have m := h.remainder hx hy hp l i
  have tx := hx.hat_test hp l i
  have ty := hy.hat_test hp l i
  have dt t : Test ((hatField c X Z (velSrc i X η) - hatField c Y Z (velSrc i Y η)) t) :=
    (tx t).sub (ty t)
  have ot t : Test (varSrc i c Z η (changeOf X Z - changeOf Y Z) t) := by
    simpa using (dt t).sub (m.test t)
  change PlusBall c k b (coord i (speed c X η) - coord i (speed c Y η) -
    coord i (variation c Z η (X - Y))) _
  rw [hz.variation_coord i hp hd ⟨h.ok, h.pay.ball, h.here⟩
      (h.delta_price hz).here (h.delta_eq Z),
    h.left.speed_coord i hp, h.right.speed_coord i hp,
    (hx.transfer (h.left.velSrc_price i hp).test).1, (hy.transfer (h.right.velSrc_price i hp).test).1,
    ← acts_W.hear_sub hz.moves tx ty, ← acts_W.hear_sub hz.moves dt ot]
  exact (hz.slot l.dst l.le).gain r m

end Duo

end Expansion

end PressureFeedback.ChamberPackets.Z

end

end OAI.MathematicalPhysics.NavierStokes
