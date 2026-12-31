module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Flat
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Matching the Cartesian and chamber geometry
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
  Stabilization.Branching.Rig.Probe.Gaussian.BJ
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced
open SmoothBranching.Cyl SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Returning from Cartesian coordinates

Analytic change of coordinates on the beam tube, and pulling back
the phase and its differential equations.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open _root_.Matrix

lemma ofF_det (x) : (jacmat ofF x).det ≠ 0 := jac_place_det .f x
lemma frameF_det (x) : (frameF x).det ≠ 0 := frame_det .f x
lemma radF_pos (x) : 0 < rad (ofF x) := rad_pos_iff.mpr (ofF_ne x)

lemma frame_eq (x) : frameF x = Real.exp (-x 0) • jacmat ofF x := by
  rw [frameF, Cyl.frame, place_f, scaleLog, Ch.sgn, one_mul]

lemma cd_frameF (x) : ContDiffAt ℝ ∞ frameF x := by
  rw [funext frame_eq]
  exact (contDiff_apply ℝ ℝ (0 : Ix)).contDiffAt.neg.exp.smul
    (contDiff_ofF.contDiffAt.jacmat (r := ∞) (by decide))

lemma cd_toF {y} (hy : y ∈ domD) : ContDiffAt ℝ ∞ toF y :=
  contDiffAt_coords (c := .f) hy

lemma shift_toF {y} (hy : y ∈ domD) (a : ℝ) :
    toF (Real.exp a • y) = toF y + tx a 0 := by
  nth_rw 1 [← ofF_toF hy]
  rw [← ofF_shift, toF_ofF]

def top (x : V 4) : V 4 := tx (x 0) 0

lemma ofF_top (x) : ofF x = Real.exp (x 0) • ofF (x - top x) := by
  rw [← ofF_shift, ← top, sub_add_cancel]

lemma rad_top (x) :
    rad (ofF x) = Real.exp (x 0) * rad (ofF (x - top x)) := by
  rw [ofF_top, rad_smul, abs_of_pos (Real.exp_pos _)]

section
variable [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Base

variable (h : Base b l) {x : Hy (V 4)} (hx : Ev (x ∈ l.tube r))
include h hx

lemma seat : Kept (x - top x) (fun _ => True) := by
  have e : Ev (x - top x = tx 0 (sp x)) := .of_forall (by
    intro
    unfold top
    nth_rw 1 [← tx_sp x]
    rw [← tx_sub, sub_self, sub_zero])
  refine (Kept.of_bound ?_).congr e
  simp only [norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
  ugrow [h.space_mac hx]

lemma slide {f : V 4 → E} (hf : ∀ x, ContDiffAt ℝ ∞ f x) :
    AllJetAt subp 1 (fun y => f (y - top x)) x := by
  have j : AllJetAt subp 1 (fun y => y - top x) x := by
    apply AllJetAt.sub (.id (h.tube_bound hx))
    apply AllJetAt.const
    simp only [top, norm_tx, norm_zero, max_eq_left (norm_nonneg _)]
    tempoR [h.time_bound (hx.mono And.left)]
  exact j.comp_left (((h.seat hx).jet fun x _ => hf x).mono_budget mac_subp)

lemma frame_comp {F : Mat 4 4 → E} (hc : ∀ z : Mat 4 4, z.det ≠ 0 → ContDiffAt ℝ ∞ F z) :
    AllJetAt subp 1 (fun y => F (frameF y)) x := by
  refine (h.slide hx (f := F ∘ frameF)
    (fun z => (hc _ (frameF_det z)).comp _ (cd_frameF z))).congr ?_
  refine .of_forall (.of_forall fun y => congrArg _ ?_)
  calc
    _ = frameF (y - top x + top x) := by rw [sub_add_cancel]
    _ = _ := frame_shift .f _ _

lemma radius : rad (ofF x) ≐[subp] Real.exp (x 0) := by
  have g := kept_lower (f := rad ∘ ofF) (h.seat hx)
    (fun y _ => continuous_rad.continuousAt.comp contDiff_ofF.continuous.continuousAt)
    (fun y _ => (radF_pos _).ne')
  dsimp only [Function.comp_apply] at g
  tempoR [g, show Ev (rad (ofF x) = _) from .of_forall (rad_top _)]

variable {a : Hy ℝ} {f : Hy (V 4 → E)}

lemma pull_jet (hf : Grade 1 a f (ofF x)) : AllJetAt subp a (f ∘ ofF) x := by
  have jf : AllJetAt subp (rad (ofF x)) ofF x := by
    have g := (h.slide hx (fun _ => contDiff_ofF.contDiffAt)).const_smul (h.radius hx).2
    refine (g.mono (by ugrow [])).congr ?_
    exact .of_forall (.of_forall fun y => by dsimp; rw [← ofF_shift, ← top, sub_add_cancel])
  let w : Hy (V 4 → V 4) := fun y => (rad (ofF x))⁻¹ • (ofF y - ofF x)
  have g : AllJetAt subp a (fun y => f (ofF x + rad (ofF x) • y)) (w x) := by
    simp only [w, sub_self, smul_zero]
    simpa only [Grade, one_mul] using hf
  have jw : AllJetAt subp 1 w x := by
    unfold w
    bjet [jf, jf.val, show Ev (0 < rad (ofF x)) from .of_forall (radF_pos x)]
  refine (jw.comp_left g).congr ?_
  exact .of_forall (.of_forall fun y => by simp [w, smul_inv_smul₀ (radF_pos x).ne'])

lemma push_grade : Grade 1 1 toF (ofF x) := by
  let q : Hy (V 4) := ofF (x - top x)
  let w : Hy (V 4 → V 4) := fun y => q + rad q • y
  have k : Kept q (· ∈ domD) :=
    (h.seat hx).map (f := ofF) (fun _ _ => contDiff_ofF.continuous.continuousAt)
      (fun _ _ => ofF_mem _)
  have je : AllJetAt subp 1 (toF ∘ w) 0 := by
    have jw : AllJetAt subp 1 w 0 := by
      unfold w
      have rq : rad q ≲[mac] 1 := k.cost fun _ _ => continuous_rad.continuousAt
      bjet [k.norm, rq, mac_subp]
    apply jw.comp_left
    simp only [w, smul_zero, add_zero]
    exact (k.jet fun _ => cd_toF).mono_budget mac_subp
  have jt : AllJetAt subp 1 (fun _ : V 4 => top x) 0 := by
    apply AllJetAt.const
    simp only [top, norm_tx, norm_zero, max_eq_left (norm_nonneg _)]
    tempoR [h.time_bound (hx.mono And.left)]
  refine (je.add jt).congr ?_
  filter_upwards [k.mem] with _ k
  have hw : ContinuousAt w 0 :=
    continuousAt_const.add (continuousAt_id.const_smul (rad q))
  have wm : w 0 ∈ domD := by simpa [w]
  filter_upwards [hw.eventually ((dom_open .f).eventually_mem wm)] with y hy
  rw [one_mul, Function.comp_apply, top, ← shift_toF hy]
  rw [rad_top]
  nth_rw 1 [ofF_top]
  rw [mul_smul, ← smul_add]

lemma push_jet (hf : AllJetAt subp a f x) : Grade 1 a (f ∘ toF) (ofF x) := by
  unfold Grade
  apply (h.push_grade hx).comp_left
  simpa using hf

end Base
end

open Wave (grad)

lemma chain {f : V 4 → ℂ} {x} (hf : DifferentiableAt ℝ f (ofF x)) :
    Wave.grad (f ∘ ofF) x = cx (jacmat ofF x)ᵀ *ᵥ Wave.grad f (ofF x) := by
  funext i
  change pd i _ _ = _
  rw [pd_comp hf (contDiff_ofF.differentiable (by decide) _), fderiv_apply_eq_sum_pd]
  unfold mulVec dotProduct
  exact Finset.sum_congr rfl fun _ _ => (Complex.real_smul ..)

lemma scale_decode (u) (s) :
    mat (phys s u) = Real.exp s • decode u := by
  simp only [decode, phys, theta, map_smul, Real.exp_add, smul_smul]

lemma metric_eq {b : BackgroundE} {x} {g} (hm : decode (b.u x) = geP g x) :
    b.metric x = Coord.pullback ofF (met g) x := by
  rw [BackgroundE.metric, scale_decode, hm]
  have e : 2 * scaleLog .f x = scaleE x := by simp [scaleLog, scaleE, Ch.sgn]
  rw [← e]
  exact exp_back .f g x

lemma christ_congr {g h : V 4 → Mat 4 4} {x} (e : g =ᶠ[𝓝 x] h) :
    Coord.christApply g x = Coord.christApply h x := by
  unfold Coord.christApply
  simp only [Coord.christ, e.eq_of_nhds, e.pd_eq]

lemma pull_hess [CurvatureAPI] {g k : V 4 → Mat 4 4} {x ζ : V 4}
    (hk : k =ᶠ[𝓝 x] Coord.pullback ofF g)
    (hg : Coord.IsMetricAt 1 g (ofF x))
    {f : V 4 → ℂ} (hf : ContDiffAt ℝ 2 f (ofF x))
    (hz : ∀ i, pd i f (ofF x) = ζ i)
    (he : ∀ v w, (fderiv ℝ (fderiv ℝ f) (ofF x) v w).re =
      ζ ⬝ᵥ Coord.christApply g (ofF x) v w) (v w) :
    (fderiv ℝ (fderiv ℝ (f ∘ ofF)) x v w).re =
      (jacmat ofF x)ᵀ *ᵥ ζ ⬝ᵥ Coord.christApply k x v w := by
  have H (v) : (fderiv ℝ f (ofF x) v).re = ζ ⬝ᵥ v := by
    rw [fderiv_apply_eq_sum_pd, dotProduct_comm]; simp [dotProduct, hz]
  have h : ContDiffAt ℝ 2 ofF x := contDiff_ofF.contDiffAt.of_le (by decide)
  rw [fderiv_fderiv_comp hf h, Complex.add_re, H, he, mv_dot, transpose_transpose,
    christ_congr hk, hg.christApply_pullback h (ofF_det x),
    jacmat_mulVec, jacmat_mulVec, dotProduct_add, fderiv_jacmat_mulVec, add_comm]

namespace BackgroundE

variable (b : BackgroundE) {x : V 4} {g : Fabric}

def scalarP (x) := (den (b.u x))⁻¹ * Real.exp (theta (scaleE x) (b.u x))

def ratio (x) := b.scalarP x / rad (ofF x) ^ 2

lemma principal (hm : decode (b.u x) = geP g x) :
    jacmat ofF x * b.a x * (jacmat ofF x)ᵀ =
      b.scalarP x • (met g (ofF x))⁻¹ := by
  have ht : (jacmat ofF x)ᵀ.det ≠ 0 := by rw [det_transpose]; exact ofF_det _
  rw [a, psym, invG_phys (scaleE x), ← metric, metric_eq hm, Coord.pullback, pull,
    smul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    ← Matrix.mul_assoc, mul_inv_mat (ofF_det x), Matrix.one_mul, Matrix.mul_assoc,
    inv_mul_mat ht, Matrix.mul_one]
  rfl

open Stabilization.Branching.Rig.Probe.Gaussian.Carrier

lemma zeta_eq (w) : zeta w (ofF x) = (rad (ofF x) : ℂ) • Wave.grad w (ofF x) := by
  rw [Complex.coe_smul]; rfl

lemma pull_dot (hm : decode (b.u x) = geP g x)
    {f w : V 4 → ℂ} (hf : DifferentiableAt ℝ f (ofF x))
    (hw : DifferentiableAt ℝ w (ofF x)) :
    Wave.grad (w ∘ ofF) x ⬝ᵥ cx (b.a x) *ᵥ Wave.grad (f ∘ ofF) x =
      b.ratio x *
        (zeta w (ofF x) ⬝ᵥ cx (met g (ofF x))⁻¹ *ᵥ zeta f (ofF x)) := by
  rw [chain hf, chain hw, mv_dot, ← cx_transpose, transpose_transpose, mulVec_mulVec,
    mulVec_mulVec, ← cx_mul, ← cx_mul, b.principal hm, cx_smul,
    smul_mulVec, dotProduct_smul, zeta_eq, zeta_eq, mulVec_smul,
    smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, ratio, Complex.ofReal_div, Complex.ofReal_pow]
  have hz : (rad (ofF x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radF_pos x).ne'
  field_simp

lemma pull_eik (hm : decode (b.u x) = geP g x)
    {f : V 4 → ℂ} (hf : DifferentiableAt ℝ f (ofF x)) :
    Wave.eik (b.a x) (f ∘ ofF) x = b.ratio x * eik g f (ofF x) :=
  b.pull_dot hm hf hf

end BackgroundE

def shrink (x : V 4) := Real.exp (x 0) / rad (ofF x)

lemma shrink_slide (x : V 4) (a : ℝ) : shrink (x + tx a 0) = shrink x := by
  simp only [shrink, ofF_shift, rad_smul, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  change Real.exp (x 0 + a) / _ = _
  rw [add_comm, Real.exp_add, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

variable [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}

lemma Base.shrink_jet (h : Base b l) : OnTube l 1 shrink := by
  intro x hx
  have cd (x) : ContDiffAt ℝ ∞ shrink x :=
    ((contDiff_apply ℝ ℝ _).contDiffAt.exp).div
      ((contDiffAt_rad (ofF_ne x)).comp x contDiff_ofF.contDiffAt) (radF_pos x).ne'
  refine (h.slide hx cd).congr ?_
  exact .of_forall (.of_forall fun y => by
    simpa only [top, sub_add_cancel] using shrink_slide (y - top x) (x 0))

lemma Base.ratio (h : Base b l) : OnTube l 1 b.ratio := by
  intro x hx
  let F : Ten ℝ → ℝ := fun u => (den u)⁻¹ * Real.exp (theta 0 u)
  have c (u) (hg : Reduced.Good u) : ContDiffAt ℝ ∞ F u :=
    ((den_cd contDiffAt_id hg).inv hg.den_pos.ne').mul
      (theta_cd contDiffAt_const contDiffAt_id).exp
  have j : AllJetAt subp 1 (fun y => F (b.u y) * shrink y ^ 2) x := by
    bjet [h.state c hx, h.shrink_jet hx]
  refine j.congr (.of_forall (.of_forall fun y => ?_))
  simp only [BackgroundE.ratio, BackgroundE.scalarP, scaleE, theta, F, zero_add,
    shrink, div_pow, Real.exp_add]
  rw [show 2 * y 0 = y 0 + y 0 by ring, Real.exp_add]
  ring

variable {d : Hy BeamPath} {ψ : Hy (V 4 → ℂ)} {x : Hy (V 4)}

omit [Zoom] [Depth] [Zoom.Early] [Zoom.Slow] in
lemma imgX : Ev (ofF x ∈ X) := .of_forall (ofF_ne _)

omit [Depth] [Zoom.Slow] in
lemma metric_bg {g : Hy Fabric} {y : Hy (V 4)} (hg : Background g)
    (hy : Ev (y ∈ X)) (n : ℕ) : Ev (Coord.IsMetricAt n (met g) y) := by
  have sc := Scale.one hy
  filter_upwards [(hg.grade sc).cd sc n, (hg.kept hy).mem] with _ cd hs
  exact ⟨mat.contDiff.contDiffAt.comp _ cd, .of_forall (fun _ => isSymm_mat _), hs.det_ne⟩

namespace Chart

variable (c : Chart b l d) (h : Base b l) (p : PhaseSpec d ψ)
include c

omit [Zoom.Early] [Zoom.Slow] in
lemma maps (hx : Ev (x ∈ l.tube r)) : Ev (ofF x ∈ d.tube (width r)) := by
  filter_upwards [c.mapsTo, hx] with _ m s using m s

include p

omit [Zoom.Early] [Zoom.Slow] in
lemma cd (n : ℕ) : Ev (∀ x ∈ l.tube r, ContDiffAt ℝ n ψ (ofF x)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => (p.slow (c.maps hx)).cd (.one imgX) n

include h

omit [Zoom.Slow] in
lemma cart_ray :
    Ev (∀ t ∈ l.interval, ψ (ofF (l.z t)) = 0 ∧
      ∀ i, pd i ψ (ofF (l.z t)) = d.covector (ofF (l.z t) 0) i) := by
  filter_upwards [c.mapsTo, c.center, h.center, p.ray] with _ m cen s ray t ht
  have u := ray _ (m (s t ht)).1
  rwa [cen t ht] at u

lemma phase [CurvatureAPI] (hg : Background d.g) : Phase b l (ψ ∘ ofF) where
  slow _ hx := h.pull_jet hx (p.slow (c.maps hx))
  pos := by
    filter_upwards [p.pos, c.mapsTo] with _ pos m _ hx using pos _ (m hx)
  lower hx := by
    dsimp only [Function.comp_apply]
    tempoR [p.lower (c.maps hx), c.lower hx]
  ray := by
    filter_upwards [c.cart_ray h p, c.cd p 1, c.covector, h.center] with _ ray cd cov s t ht
    have e : Wave.grad (ψ ∘ ofF) (l.z t) = cv (l.ξ t) := by
      rw [chain ((cd _ (s t ht)).differentiableAt (by decide)), ← cov t ht, cv_mulVec,
        show Wave.grad ψ _ = cv _ from funext (ray t ht).2]
    exact ⟨(ray t ht).1, congrFun e⟩

  real := by
    filter_upwards [c.cart_ray h p, c.cd p 2, c.covector, c.event, h.event_mem, h.center,
      c.metric, h.isOpen, p.hess, metric_bg hg (imgX (x := l.z l.event)) 1]
      with _ ray cd cov event ht s metric op hess g v w
    norm_cast at cd g
    rw [← cov _ ht]
    refine pull_hess ?_ g (cd _ (s _ ht)) (ray _ ht).2 ?_ _ _
    · exact (op.eventually_mem (s _ ht)).mono fun _ hy => metric_eq (metric _ hy)
    · rw [event]; exact hess

lemma eikonal (hx : Ev (x ∈ l.tube r))
    (he : TinyJet (eik d.g ψ) (ofF x)) :
    NullJet (fun y => Wave.eik (b.a y) (ψ ∘ ofF) y) x := by
  intro n
  have j : AllJetAt subp (r ^ n) (fun y => (b.ratio y : ℂ) * (eik d.g ψ ∘ ofF) y) x := by
    bjet [h.ratio hx, h.pull_jet hx (he n)]
  refine j.congr ?_
  filter_upwards [c.metric, c.cd p 1, hx, h.isOpen] with _ metric cd hx op
  exact (op.eventually_mem hx).mono fun _ hy =>
    b.pull_eik (metric _ hy) ((cd _ hy).differentiableAt (by decide))

end Chart

end

/-!
## Labels from the physical Jacobi construction

Composition with the spacetime chart gives moving labels in the chamber.
There is a change in spatial differentiation because even the time
function changes. For nondegeneracy, factor the old transverse derivative
matrix through the new one.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open _root_.Matrix
open Stabilization.Branching.Rig.Probe.Gaussian.Carrier (zeta)

def labels (w : Axis) : Labels := fun i => w i ∘ ofF

lemma BackgroundE.pull_adv {d : BeamPath} {x} (b : BackgroundE)
    (hm : decode (b.u x) = geP d.g x)
    {f w : V 4 → ℂ} (hf : DifferentiableAt ℝ f (ofF x))
    (hw : DifferentiableAt ℝ w (ofF x)) :
    advected b (f ∘ ofF) (w ∘ ofF) x =
      ((b.ratio x : ℂ) / 2) * adv (wind d f) w (ofF x) := by
  change (cx (b.a x) *ᵥ Wave.grad (f ∘ ofF) x) ⬝ᵥ Wave.grad (w ∘ ofF) x =
    _ * (Carrier.vel (d.g _) (zeta f _) ⬝ᵥ zeta w _)
  rw [dotProduct_comm, b.pull_dot hm hf hw, Carrier.vel, smul_dotProduct, dotProduct_comm]
  rw [smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
  rfl

local notation "Square" => Matrix (Fin 3) (Fin 3) ℂ

def cross (v : V 4) (y : V 4) : Square :=
  of fun i j =>
    let a := Gaussian.D j.succ toF y
    (a i.succ : ℂ) - v i.succ * a 0

def native (w : Axis) (y : V 4) : Square := of fun i j => Gaussian.D j.succ (w i) y

lemma native_eq {w : Axis} {x v : V 4} (hv : v 0 = 1)
    (hd : ∀ i, DifferentiableAt ℝ (labels w i) x)
    (hz : ∀ i, fderiv ℝ (labels w i) x v = 0) :
    native w (ofF x) = spatial (labels w) x * cross v (ofF x) := by
  apply Matrix.ext
  intro i j
  have hy := ofF_mem x
  have e : w i =ᶠ[𝓝 (ofF x)] labels w i ∘ toF :=
    ((dom_open .f).eventually_mem hy).mono fun _ hy =>
      congrArg _ (ofF_toF hy).symm
  let a := Gaussian.D j.succ toF (ofF x)
  have dt : DifferentiableAt ℝ (labels w i) (toF (ofF x)) := by rw [toF_ofF]; exact hd _
  change rad (ofF x) • pd j.succ (w i) (ofF x) = _
  rw [e.pd_eq, pd_comp dt ((cd_toF hy).differentiableAt (by decide)), toF_ofF, ← map_smul]
  have hi : fderiv ℝ (labels w i) x a = fderiv ℝ (labels w i) x (a - a 0 • v) := by
    rw [map_sub, map_smul, hz, smul_zero, sub_zero]
  refine hi.trans ?_
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, Matrix.mul_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, hv, smul_eq_mul, mul_one, sub_self, zero_smul, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul, mul_comm, Complex.ofReal_sub, Complex.ofReal_mul,
    mul_comm ((a 0 : ℝ) : ℂ)]
  rfl

def fence (B : BasisField) (y : V 4) : Square := of fun i j => B i j y

lemma native_left {d : BeamPath} {w : Axis} {B : BasisField} {y : V 4}
    (hne : y ≠ 0)
    (hw : ∀ i, w i y = 0)
    (hc : DifferentiableAt ℝ d.center (y 0))
    (hd : ∀ i, DifferentiableAt ℝ (w i) y)
    (hb : ∀ i j, DifferentiableAt ℝ (B i j) y)
    (he : ∀ i, (fun z => ∑ j, w j z * B i j z) =ᶠ[𝓝 y]
      fun z => ((offset d i z / rad z : ℝ) : ℂ)) :
    fence B y * native w y = 1 := by
  apply Matrix.ext
  intro i j
  have d₁ := diff_offset hc i
  have d₂ := (contDiffAt_rad (k := ∞) hne).differentiableAt (by decide)
  have ne := (rad_pos_iff.mpr hne).ne'
  let p (k) := w k * B i k
  let q := fun z : V 4 => (rad z : ℂ)
  have eq : q * (∑ k, p k) =ᶠ[𝓝 y] fun z => Complex.ofRealCLM (offset d i z) := by
    filter_upwards [he i, d₂.continuousAt.eventually_ne ne] with z he nz
    simp only [q, p, Pi.mul_apply, Finset.sum_apply]
    rw [he, ← Complex.ofReal_mul, mul_div_cancel₀ _ nz]
    rfl
  have dp (k) : DifferentiableAt ℝ (p k) y := (hd k).mul (hb i k)
  have dq : DifferentiableAt ℝ q y := Complex.ofRealCLM.differentiableAt.comp y d₂
  have z : (∑ k, p k) y = 0 := by simp [Finset.sum_apply, p, hw]
  have hs := eq.pd_eq (i := j.succ)
  rw [pd_clm_comp _ d₁, pd_offset hc, pd_mul dq (.sum fun k _ => dp k),
    z, mul_zero, zero_add, pd_sum (fun k _ => dp k), Finset.mul_sum] at hs
  rw [Matrix.one_apply, ← show Complex.ofRealCLM (if i = j then 1 else 0) =
    (if i = j then 1 else 0 : ℂ) from by split <;> simp, ← hs, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [p]
  rw [pd_mul (hd k) (hb i k), hw, zero_mul, add_zero, ← mul_assoc, mul_comm _ (B i k y)]
  simp [q, native, fence, Gaussian.D, Complex.real_smul]

namespace Chart

variable [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}
  {d : Hy BeamPath} {ψ : Hy PhaseField} {w : Hy Axis} {B : Hy BasisField} {s : Hy (ℝ → ℝ)}
  (c : Chart b l d) (h : Base b l) (f : Lens d ψ w B s) {x : Hy (V 4)} {t : Hy ℝ}
include c f

omit [Zoom.Early] [Zoom.Slow] in
lemma tube (hx : Ev (x ∈ l.tube r)) : Gaussian.OnTube d (ofF x) :=
  ⟨f.path.toInput, c.maps hx⟩

include h

lemma slow (i) : OnTube l 1 (labels w i) :=
  fun _ hx => h.pull_jet hx ((f.compass.coord i).mild _ (c.tube f hx))

omit [Zoom.Slow] in
lemma zero : Ev (∀ i t, t ∈ l.interval → labels w i (l.z t) = 0) := by
  refine eventually_all.mpr fun i => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have y := c.tube f (h.mem ht)
  filter_upwards [ht, c.center, (f.compass.coord i).center y.time] with _ ht cen e
  rwa [cen _ ht] at e

lemma invertible (ht : Ev (t ∈ l.interval)) :
    Ev (fence B (ofF (l.z t)) * native w (ofF (l.z t)) = 1) := by
  let y : Hy (V 4) := ofF (l.z t)
  have hy := c.tube f (h.mem ht)
  have span : Ev (∀ i, (fun z => ∑ j, w j z * B i j z) =ᶠ[𝓝 y]
      fun z => ((offset d i z / rad z : ℝ) : ℂ)) :=
    eventually_all.mpr fun i => f.path.germ hy fun _ hv => f.compass.span i hv
  have hd : Ev (∀ i, DifferentiableAt ℝ (w i) y) :=
    eventually_all.mpr fun i => (f.compass.coord i).mild.diff hy
  have hb : Ev (∀ i j, DifferentiableAt ℝ (B i j) y) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (f.compass.basis i j).diff hy
  filter_upwards [ht, span, hd, hb, f.path.path_diff, hy.time, c.zero h f]
    with _ ht e hd hb p hy z
  exact native_left (ofF_ne _) (fun i => z i _ ht) (p _ hy) hd hb e

lemma factor (ht : Ev (t ∈ l.interval)) :
    Ev (native w (ofF (l.z t)) =
      spatial (labels w) (l.z t) * cross (deriv l.z t) (ofF (l.z t))) := by
  have hd : Ev (∀ i, DifferentiableAt ℝ (labels w i) (l.z t)) :=
    eventually_all.mpr fun i =>
      (c.slow h f i (h.mem ht) 1).cd.mono fun a => a.differentiableAt (by decide)
  filter_upwards [ht, h.ray, hd, c.zero h f] with _ ht ray hd z
  have d := (ray t ht).pos.differentiableAt.hasDerivAt
  have hv : deriv l.z t 0 = 1 :=
    (hasDerivAt_pi.mp d 0).unique ((hasDerivAt_id' t).congr_of_eventuallyEq
      ((l.isOpen.eventually_mem ht).mono fun _ hs => (ray _ hs).time))
  exact native_eq hv hd fun i =>
    ((hd i).hasFDerivAt.comp_hasDerivAt t d).unique
      ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq
        ((l.isOpen.eventually_mem ht).mono fun s => z i s))

lemma regular : Regular l (labels w) where
  slow := c.slow h f
  center := c.zero h f
  det {t} ht := by
    have hx := h.mem ht
    have hy := c.tube f hx
    let U : Hy Square := spatial (labels w) (l.z t)
    let S : Hy Square := fence B (ofF (l.z t))
    let T : Hy Square := cross (deriv l.z t) (ofF (l.z t))
    have eq : Ev (‖S.det‖ * (‖U.det‖ * ‖T.det‖) = 1) := by
      filter_upwards [c.factor h f ht, c.invertible h f ht] with _ e m
      rw [e] at m
      rw [← norm_mul, ← norm_mul]
      dsimp only [S,U,T]
      rw [← det_mul, ← det_mul, m, det_one, norm_one]
    have v : ‖deriv l.z t‖ ≲[subp] 1 := by
      unfold deriv
      vgrow [(h.z ht).fderiv.val]
    have aux (m : Hy Square) (hm : ∀ i j, ‖m i j‖ ≲[subp] 1) : ‖m.det‖ ≲[subp] 1 :=
      have jm : AllJetAt subp 1 (fun _ : ℝ => m) 0 := jet_mat fun i j => .const (hm i j)
      (jet_det jm).val
    have sb := aux S fun i j => ((f.compass.basis i j) _ hy).val
    have tb : ‖T.det‖ ≲[subp] 1 := by
      refine aux T fun i j => ?_
      dsimp only [T, cross, of_apply]
      vgrow [v, ((h.push_grade hx).D hy.one j.succ).val]
    have ub := aux U fun i j => ((c.slow h f i hx).pd j.succ).val
    change ‖U.det‖ ≐[subp] 1
    ugrow [eq, sb, tb, ub]

lemma moving (j) : Along l (advected b (ψ ∘ ofF) (labels w j)) := by
  let G₀ : Hy PhaseField := adv (wind d ψ) (w j)
  let m : Hy PhaseField := fun x => (b.ratio x : ℂ) / 2
  have flat : Flat d 2 G₀ := f.moving j
  have eq : Ev (∀ x ∈ l.tube r, advected b (ψ ∘ ofF) (labels w j) x =
      m x * G₀ (ofF x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [hx, c.metric, c.cd f.phase 1, (f.compass.coord j).mild.diff (c.tube f hx)]
      with _ hx met cd dw using
      b.pull_adv (met _ hx) ((cd _ hx).differentiableAt (by decide)) dw
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  have hx := h.mem ht
  have hy := c.tube f hx
  have hz : Ev (G₀ (ofF (l.z t)) = 0 ∧ Wave.grad G₀ (ofF (l.z t)) = 0) := by
    have dg : Ev (∀ i, Van 1 (pd i G₀) (d.center (ofF (l.z t) 0))) :=
      eventually_all.mpr fun i => flat.van_pd hy.time i
    filter_upwards [flat.center hy.time, dg, c.center, ht] with _ h dg cen ht
    rw [cen _ ht] at h dg
    exact ⟨h, funext fun i => (dg i).1⟩
  filter_upwards [hx, hz, eq, h.isOpen, (h.ratio hx 1).cd, flat.mild.diff hy]
    with _ hx z eq op dr dg
  have e : advected b (ψ ∘ ofF) (labels w j) =ᶠ[𝓝 (l.z t)] m * (G₀ ∘ ofF) :=
    (op.eventually_mem hx).mono eq
  have dm : DifferentiableAt ℝ m (l.z t) :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ dr).div_const 2).differentiableAt (by decide)
  constructor
  · rw [eq _ hx, z.1, mul_zero]
  intro i
  have pz : Wave.grad (G₀ ∘ ofF) (l.z t) = 0 := by rw [chain dg, z.2, mulVec_zero]
  rw [e.pd_eq, pd_mul dm (dg.comp _ (contDiff_ofF.differentiable (by decide) _)),
    Function.comp_apply, z.1, show pd i.succ (G₀ ∘ ofF) (l.z t) = 0 from congrFun pz i.succ,
    mul_zero, mul_zero, add_zero]

lemma labeled [CurvatureAPI] {H : Hy CField} (hb : BeamSpec d ψ H) :
    Labeled b l (ψ ∘ ofF) (labels w) where
  toPhase := c.phase h f.phase f.path.bg
  eik hx := c.eikonal h f.phase hx (hb.eikonal (c.maps hx))
  labels := c.regular h f
  moving := c.moving h f

end Chart

end

/-!
## Polarizing the physical beam

Match the desired chamber polarization class at the event by choosing
a transverse axial gauge in Cartesian coordinates and projecting into it.

Includes the change of frame for amplitudes.
-/

section

open scoped SmoothBranching.FastInstances.Normed

open _root_.Matrix
local notation "N" => Mat 10 10

namespace BackgroundE

variable (b : BackgroundE)

def tensor (x : V 4) : Ten ℝ := phys (scaleE x) (b.u x)

def height (x : V 4) := Real.exp (theta (scaleE x) (b.u x))

def encodeP (x : V 4) : N :=
  (b.height x)⁻¹ • ((lift (b.u x))⁻¹ * pullMat (jacmat ofF x))

def decodeP (x : V 4) : N :=
  b.height x • (pullMat (jacmat ofF x)⁻¹ * lift (b.u x))

lemma pull_smul (r : ℝ) (S : Mat 4 4) : pullMat (r • S) = r • r • pullMat S := by
  apply ext_mulVec
  intro v
  rw [smul_mulVec, smul_mulVec, pullMat_mulVec, pullMat_mulVec, transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, map_smul, map_smul]

lemma jac (x) : jacmat ofF x = Real.exp (x 0) • frameF x := by
  rw [frame_eq, Real.exp_neg, smul_inv_smul₀ (Real.exp_ne_zero _)]

lemma height_ne (x) : b.height x ≠ 0 := Real.exp_ne_zero _

def vare (u : Ten ℝ) := Real.exp (theta 0 u) • lift u

lemma normalized (x) :
    b.encodeP x = (vare (b.u x))⁻¹ * pullMat (frameF x) ∧
    b.decodeP x = pullMat (frameF x)⁻¹ * vare (b.u x) := by
  rw [encodeP, decodeP, jac]
  simp only [vare, mat_inv_real_smul, pull_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  constructor <;> congr 1 <;>
    simp only [height, scaleE, theta, zero_add, two_mul, Real.exp_add] <;>
    field_simp

lemma here_eq (x) (k) : b.here x k = cx (b.decodeP x) *ᵥ k := by
  rw [here, (b.normalized x).2, cx_mul, ← mulVec_mulVec]
  have eq (u : Ten ℝ) : decodeC u k = cx (vare u) *ᵥ k := by
    refine parts_ext ?_ ?_
    · rw [realPart_mulVec, vare, smul_mulVec]; rfl
    · rw [imagPart_mulVec, vare, smul_mulVec]; rfl
  rw [eq]

lemma decode_vary (x) (k) :
    pullMat (jacmat ofF x) *ᵥ b.decodeP x *ᵥ k = vary (scaleE x) (b.u x) k := by
  rw [decodeP, smul_mulVec, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc,
    ← pullMat_mul, inv_mul_mat (ofF_det x), pullMat_one, Matrix.one_mul]
  rfl

variable {x : V 4}

lemma decode_inv (h : Good (b.u x)) : b.decodeP x * b.encodeP x = 1 := by
  rw [encodeP, decodeP, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ (b.height_ne _),
    Matrix.mul_assoc, ← Matrix.mul_assoc (lift _), mul_inv_mat (lift_det h),
    Matrix.one_mul, ← pullMat_mul, mul_inv_mat (ofF_det _), pullMat_one]

lemma there_here (h : Good (b.u x)) (k) : cx (b.encodeP x) *ᵥ b.here x k = k := by
  rw [here_eq, mulVec_mulVec, ← cx_mul, mul_eq_one_comm.mp (b.decode_inv h),
    cx_one, one_mulVec]

lemma here_there (h : Good (b.u x)) (k) : b.here x (cx (b.encodeP x) *ᵥ k) = k := by
  rw [here_eq, mulVec_mulVec, ← cx_mul, b.decode_inv h, cx_one, one_mulVec]

lemma tensor_eq {g : Fabric} (hm : decode (b.u x) = geP g x) :
    b.tensor x = pullMat (jacmat ofF x) *ᵥ g (ofF x) := by
  apply mat_injective
  rw [mat_pullMat]
  exact metric_eq hm

local notation "S" => jacmat ofF x

lemma lorenz_decode {g : Fabric} (hm : decode (b.u x) = geP g x) (ζ) :
    lorenz (g (ofF x)) ζ * b.decodeP x =
      Sᵀ⁻¹ * sC (b.u x) (Sᵀ *ᵥ ζ) := by
  have ht : Sᵀ.det ≠ 0 := by rw [det_transpose]; exact ofF_det _
  apply ext_mulVec
  intro k
  apply mv_inj ht
  rw [← mulVec_mulVec, ← lorenz_pullCov (ofF_det x), b.decode_vary,
    ← b.tensor_eq hm, tensor, phys, lorenz_smul_left (Real.exp_ne_zero _),
    smul_mulVec, vary, mulVec_smul, inv_smul_smul₀ (Real.exp_ne_zero _),
    ← mulVec_mulVec, mv_inv ht, sC, mulVec_mulVec]

def encodeG (x : V 4) : Mat 4 4 :=
  (b.height x)⁻¹ • ((mat (body (b.u x)))⁻¹ * (jacmat ofF x)ᵀ)

lemma gauge_encode (h : Good (b.u x)) (ζ) :
    b.encodeP x * symGauge ζ = sJ (b.u x) (Sᵀ *ᵥ ζ) * b.encodeG x := by
  rw [encodeP, sJ, encodeG, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  apply ext_mulVec
  intro k
  simp only [← mulVec_mulVec]
  rw [mv_inv h.det_ne, symGauge_pullCov]

open Stabilization.Branching.Rig.Probe.Gaussian.Carrier

def polar (x : V 4) (ζ a : V 4) (k : Ten ℂ) :=
  project a (cv ζ) *ᵥ b.here x k

variable {ζ a : V 4} {k : Ten ℂ}

lemma polar_eq :
    ∃ v, b.polar x ζ a k = b.here x k + cx (symGauge ζ) *ᵥ v := by
  rw [polar, project, sub_mulVec, one_mulVec, sub_eq_add_neg, repair, gauge_cv,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_neg]
  exact ⟨_, rfl⟩

lemma polar_aim (h : Good (b.u x)) :
    ∃ v, cx (b.encodeP x) *ᵥ b.polar x ζ a k =
      k + cx (sJ (b.u x) (Sᵀ *ᵥ ζ)) *ᵥ v := by
  obtain ⟨v, e⟩ := b.polar_eq (x := x) (ζ := ζ) (a := a) (k := k)
  rw [e, mulVec_add, b.there_here h, mulVec_mulVec, ← cx_mul,
    b.gauge_encode h, cx_mul, ← mulVec_mulVec]
  exact ⟨_, rfl⟩

lemma polar_good {g : Fabric} (hm : decode (b.u x) = geP g x)
    (hd : (mat (g (ofF x))).det ≠ 0) (hz : quadChar (g (ofF x)) ζ = 0)
    (hk : cx (sC (b.u x) (Sᵀ *ᵥ ζ)) *ᵥ k = 0) (ht : ζ ⬝ᵥ a ≠ 0) :
    cx (einSymbol (g (ofF x)) ζ) *ᵥ b.polar x ζ a k = 0 ∧
    cx (axial a) *ᵥ b.polar x ζ a k = 0 := by
  have lc : cx (lorenz (g (ofF x)) ζ) *ᵥ b.polar x ζ a k = 0 := by
    obtain ⟨v,e⟩ := b.polar_eq (x := x) (ζ := ζ) (a := a) (k := k)
    rw [e, mulVec_add, b.here_eq]
    simp only [mulVec_mulVec, ← cx_mul, b.lorenz_decode hm, lorenz_symGauge hd, hz]
    rw [zero_smul, cx_zero, zero_mulVec, add_zero, cx_mul, ← mulVec_mulVec, hk, mulVec_zero]
  constructor
  · rw [einSymbol, hz, zero_smul, cx_sub, cx_zero, sub_mulVec, zero_mulVec, cx_mul,
      ← mulVec_mulVec, lc, mulVec_zero, sub_self]
  · have ne : pairing a (cv ζ) ≠ 0 := by rw [pairing_cv]; exact Complex.ofReal_ne_zero.mpr ht
    rw [polar, mulVec_mulVec, axial_project ne, zero_mulVec]

lemma vare_det {u : Ten ℝ} (h : Reduced.Good u) : (vare u).det ≠ 0 := by
  rw [vare, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) (lift_det h)

lemma vare_cd (u : Ten ℝ) : ContDiffAt ℝ ∞ vare u :=
  (theta_cd contDiffAt_const contDiffAt_id).exp.smul (lift_cd contDiffAt_id)

end BackgroundE

section
variable [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}
open BackgroundE

lemma Base.encode (h : Base b l) : OnTube l 1 b.encodeP := by
  intro x hx
  simp only [fun b : BackgroundE => funext (fun x => (b.normalized x).1)]
  bjet [h.state (f := fun u => (vare u)⁻¹)
      (fun u g => (vare_cd u).matrix_inv (vare_det g)) hx,
    h.frame_comp hx (F := pullMat) (fun _ _ => pullMat_cd contDiffAt_id)]

lemma Base.decode (h : Base b l) : OnTube l 1 b.decodeP := by
  intro x hx
  simp only [fun b : BackgroundE => funext (fun x => (b.normalized x).2)]
  bjet [h.state (f := vare) (fun u _ => vare_cd u) hx,
    h.frame_comp hx (F := fun s => pullMat s⁻¹)
      (fun _ g => pullMat_cd (contDiffAt_id.matrix_inv g))]

end

def normal (u : Ten ℝ) : V 4 := (mat u)⁻¹ 0

def axis (d : BeamPath) (y) := normal (d.g y)

lemma normal_cd (u : Ten ℝ) (hs : Sliced (mat u)) : ContDiffAt ℝ ∞ normal u := by
  have g := mat.contDiff.contDiffAt.matrix_inv (k := ∞) hs.det_ne
  exact contDiffAt_pi.mp g 0

open SmoothBranching.Bichar

lemma wav_null (u : Ten ℝ) (hs : Sliced (mat u)) (p) :
    quadChar u (wav (mat u) p) = 0 := by
  by_cases h : p = 0
  · rw [h, wav_zero]; simp [quadChar]
  exact (wav_spec hs h).null

lemma covector_null (d : BeamPath) (q) (hs : Sliced (mat (d.g (d.center q)))) :
    quadChar (d.g (d.center q)) (d.covector q) = 0 := by
  rw [BeamPath.covector, quadChar_smul]
  exact mul_eq_zero_of_right _ (wav_null _ hs _)

namespace Physical

variable [Zoom] {d : Hy BeamPath} (p : Physical d) {q : Hy ℝ}
include p

lemma center_mem (hq : Ev (q ∈ d.interval)) : Ev (d.center q ∈ X) :=
  (p.through.and hq).mono fun e => (e.1 _ e.2).mem _ right_mem_uIcc

variable [Early]

lemma trans (hq : Ev (q ∈ d.interval)) :
    (d.covector q ⬝ᵥ axis d (d.center q)) * rad (d.center q) ≐[subp] 1 := by
  let ξ : Hy (V 4) := d.covector q
  have speed : ‖ξ‖ * rad (d.center q) ≐[subp] 1 := p.speed hq
  have ne : Ev (ξ ≠ 0) := (show Ev (0 < ‖ξ‖) by ugrow [speed]).mono norm_pos_iff.mp
  have k := p.bg.kept (p.center_mem hq)
  have van : Ev (quadChar (d.g (d.center q)) (unit ξ) = 0) := by
    filter_upwards [k.mem] with _ s
    rw [unit, quadChar_smul, show ξ = d.covector q from rfl, covector_null _ _ s, mul_zero]
  have joint := kept_zero (f := fun z : Ten ℝ × V 4 => quadChar z.1 z.2)
    (k.prodMk (unit_kept ne))
    (fun _ hz => (quadChar_cd (n := 0) contDiffAt_fst contDiffAt_snd hz.1.det_ne).continuousAt) van
  have g := kept_lower (f := fun z : Ten ℝ × V 4 => z.2 ⬝ᵥ normal z.1) joint
    (fun z h => continuousAt_snd.dotProduct
      ((normal_cd z.1 h.1.1).continuousAt.comp continuousAt_fst))
    (fun _ h => by rw [dotProduct_comm]; exact rayVec_ne h.1.1 h.1.2 h.2)
  simp only [unit, smul_dotProduct, smul_eq_mul] at g
  change (ξ ⬝ᵥ normal (d.g (d.center q))) * _ ≐[subp] 1
  ugrow [speed, g, mac_subp]

lemma axis_grade {y : Hy (V 4)} (hy : Ev (y ∈ X)) : Grade 1 1 (axis d) y :=
  (p.bg.grade (.one hy)).post_kept (p.bg.kept hy) normal_cd

variable [Depth] [Slow]

lemma tubeX {y : Hy (V 4)} (hy : Ev (y ∈ d.tube (width r))) : Ev (y ∈ X) := by
  have z := p.center_mem (hy.mono And.left)
  refine (rad_cmp (x := d.center (y 0)) ?_).1
  ugrow [hy.mono And.right, z.mono rad_pos_iff.mpr, width_pitch,
    show Ev (0 ≤ dist y (d.center (y 0))) from .of_forall dist_nonneg]

end Physical

def shot (b : BackgroundE) (l : Lane) (k : Ten ℂ) (d : BeamPath) : BeamPath :=
  { d with
    L := axis d
    H := b.polar (l.z l.event) (d.covector (d.x 0)) (axis d d.x) k }

open Stabilization.Branching.Rig.Probe.Gaussian.Carrier

variable [Zoom] [Depth] [Early] [Slow] {b : Hy BackgroundE} {l : Hy Lane}
  {d : Hy BeamPath} {k : Hy (Ten ℂ)}

/-- A physical beam path prepped for matching an encoded polarization. -/
structure Prepared (b : Hy BackgroundE) (l : Hy Lane) (k : Hy (Ten ℂ)) (d : Hy BeamPath) :
    Prop extends Input d where
  aimed : Ev (∃ v, cx (b.encodeP (l.z l.event)) *ᵥ d.H =
    k + cx (sJ (b.u (l.z l.event)) (l.ξ l.event)) *ᵥ v)

theorem Chart.prepared (c : Chart b l d) (h : Base b l) (p : Physical d)
    (hk : Target b l k) : Prepared b l k (shot b l k d) := by
  let x : Hy (V 4) := l.z l.event
  let ζ : Hy (V 4) := d.covector (d.x 0)
  let a : Hy (V 4) := axis d d.x
  have cen : Ev (d.center (d.x 0) = d.x) := by
    filter_upwards [c.center, c.event, h.event_mem] with _ center e t
    rw [← e, center _ t]
  have cov : Ev ((jacmat ofF x)ᵀ *ᵥ ζ = l.ξ l.event) := by
    filter_upwards [c.covector, c.event, h.event_mem] with _ cov e t
    simpa only [e] using cov _ t
  have rc : rad (d.center (d.x 0)) ≐[subp] 1 := by
    tempoR [p.size, cen.mono (congrArg rad)]
  have speed : ‖ζ‖ ≐[subp] 1 := by
    unfold ζ
    tempoR [p.speed (p.event.mono And.right), rc]
  have tr : ζ ⬝ᵥ a ≐[subp] 1 := by
    have eq := cen.mono (congrArg (fun y => d.covector (d.x 0) ⬝ᵥ axis d y))
    unfold ζ a
    tempoR [p.trans (p.event.mono And.right), eq, rc]
  have mem : Ev (x ∈ l.tube r) := h.mem h.event_mem
  refine
    { bg := p.bg, event := p.event, left := p.left, right_log := p.right_log
      freq := p.freq, through := p.through
      radius := fun s => p.radius s
      size := p.size
      speed := fun s => p.speed s
      flow := fun s => p.flow s
      axis := fun s => p.axis_grade (p.tubeX s)
      trans := fun s => p.trans s
      pol := ?_
      pol_size := ?_
      aimed := ?_ }
  · have ne : Ev (ζ ⬝ᵥ a ≠ 0) := by ugrow [tr]
    filter_upwards [c.metric, c.event, cen, cov, hk.lorenz, mem,
      (p.bg.kept (p.event.mono And.left)).mem, ne] with _ m e y z k₀ hx hs ht
    have hz := covector_null d (d.x 0) (by rwa [y])
    rw [y] at hz
    have g := b.polar_good (k := k) (m x hx) (by rw [show ofF x = _ from e]; exact hs.det_ne)
      (by rw [show ofF x = _ from e]; exact hz) (by rw [z]; exact k₀) ht
    rw [show ofF x = _ from e] at g
    exact g
  · change ‖b.polar x ζ a k‖ ≲[subp] 1
    have ja : AllJetAt subp 1 (fun _ : V 4 => a) x :=
      .const (p.axis_grade (p.event.mono And.left)).val
    have jz : AllJetAt subp 1 (fun _ : V 4 => cv ζ) x :=
      AllJetAt.map cvL (.const speed.1)
    have jp := jet_project ja jz (by simp only [pairing_cv, Complex.norm_real]; ugrow [tr])
    apply AllJetAt.val (f := fun y => b.polar y ζ a k) (x := x)
    simp only [BackgroundE.polar, BackgroundE.here_eq]
    bjet [jp, h.decode mem, hk.size]
  · filter_upwards [h.point, mem, cov] with _ pt m cov
    rw [← cov]
    exact b.polar_aim (a := a) (pt x m).good

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam
