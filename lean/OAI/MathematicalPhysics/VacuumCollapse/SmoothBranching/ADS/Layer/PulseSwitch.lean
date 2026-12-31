module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pulse

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Second amplification (ADi1)

Provider for `FluxAPI`. Along an axial segment with estimates,
`Law.transport_signal` recovers the incident curvature signal down to
the layer. We then switch frames. Only the marked slots of the incident
divided Weyl survive at leading order; keeping the difference against
the background we therefore get the wave profile from that signal.

* Metric: `Pair.metric` (in `Pulse.Amp`). The rank-one high
  magnification on inverse metric differences is in the defining
  differential slot. To compensate we use the exact norm identity
  from conformal Einstein: `Boost.norm_depth`, with
  `MetricJump.scaleAt` on its regular term.
* Divided Weyl: rank-one part disappears on repetition because
  alternating in each argument pair. `lower` writes the remaining
  pullback via the exterior-square-level contraction `pullW`.
  So we get `expansion` and `Pair.curvature`.
* `Pulse.weave`: transport and combine estimates, reducing the
  near-sill profile to its incident wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix SmoothAt Ultra.Auction Ultra.JPrice
open Set Filter Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix Coord

public lemma eventually_of_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {t : Hy (V 4)} {t₀ : V 4} {f : Hy (V 4 → E)} {f₀ : V 4 → E} {Q : E → Prop}
    (h : NearJet k f f₀ t t₀) (hq : ∀ᶠ z in 𝓝 (f₀ t₀), Q z) :
    Ev (∀ᶠ y in 𝓝 t, Q (f y)) := by
  filter_upwards [h.cd, h.near.ev hq.eventually_nhds] with _ hc hq using hc.continuousAt.eventually hq

public lemma eventually_timelike : ∀ᶠ g : Mat 4 4 in 𝓝 (eta 4), g 0 0 ≠ 0 := by
  have c : Continuous (fun g : Mat 4 4 => g 0 0) := by fun_prop
  exact c.continuousAt.eventually_ne (by simp [eta_zero])

/-! ## Norm of the defining differential -/

@[expose] public section

namespace Boost

/-- Regular substitute for the singular-looking scale slot. -/
def scaleAt (b : Boost) (G : Rep) (t : V 4) : ℝ :=
  (-(∑ i, christ G (b.cast t) i 0 0 * b.rig.dD (angle t) i) +
   depth t * schouten G (b.cast t) 0 0) / G (b.cast t) 0 0

variable {b : Boost} {G : Rep} {t : V 4}

lemma Site.pd_omega (h : b.Site t) (i : Fin 4) :
    pd i b.Ω (b.cast t) = b.rig.dD (angle t) i := by
  rw [pd, Ω, cast, Rig.fderiv_D _ h.source.target.pos, h.source.angle_cast, dotProduct_single, mul_one]

lemma norm_depth [CurvatureAPI] (h : b.Site t) (hg : b.Exact 3 G t)
    (hx : 0 < depth t) (hn : G (b.cast t) 0 0 ≠ 0) :
    bil (G (b.cast t))⁻¹ (b.rig.dD (angle t)) (b.rig.dD (angle t)) =
      b.κ + 2 * depth t * b.scaleAt G t := by
  have he : pd 0 b.Ω =ᶠ[𝓝 (b.cast t)] fun _ => b.rig.t - b.rig.C⁻¹ :=
    h.cast_iff.mpr (h.eventually.mono (fun _ hj => hj.pd_omega 0))
  have hz : pd 0 (pd 0 b.Ω) (b.cast t) = 0 := by
    rw [pd, he.fderiv_eq, fderiv_const_apply]; rfl
  have hp : 0 < b.Ω (b.cast t) := h.omega.symm ▸ hx
  have slot : b.scaleAt G t = scaleSlot G b.Ω (-3 * b.κ) (b.cast t) := by
    have hd := (Sound.einsteinScale hg h.cd_omega hp).eq.eq_of_nhds
    have hf := congrArg (fun A : Mat 4 4 => A 0 0) hd
    simp only [hessian, of_apply, hz, h.pd_omega, zero_sub, h.omega, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hf
    rwa [scaleAt, div_eq_iff hn, ← eq_sub_iff_add_eq]
  rw [slot, ← h.omega, scaleSlot_eq G hp.ne']
  simp only [gradUp, h.pd_omega]
  rw [← add_assoc, show b.κ + -3 * b.κ / 3 = 0 by ring, zero_add]
  rfl

end Boost

variable [Request] [Design]

lemma MetricJump.scaleAt [Scene] [Sparse] {L : Plan} {fast : Bool} {k j : ℕ}
    {G B : Hy Rep} {t : Hy (V 4)} {t₀ : V 4}
    (h : MetricJump L fast k G B t t₀) (ht : Home L t t₀) (hj : j+2 ≤ k) :
    Jump fast j (L.inc.scaleAt G) (L.inc.scaleAt B) (fun _ => 0) t t₀ := by
  have hd := Jump.std (fast := fast)
    ((cd_depth ht.radius_pos).prodMk
      ((L.first.cd_dD (k := j)).comp_contDiffAt _ (cd_angle ht.radius_pos))) ht.near
  have hh := hd.prodMk ((h.of_le (by omega : j ≤ k)).prodMk
    ((h.christ ht (by omega : j+1 ≤ k)).prodMk (h.curvature ht hj).1))
  refine (hh.post (q := fun z =>
    (-(∑ i, z.2.2.1 i 0 0 * z.1.2 i) + z.1.1 * z.2.2.2 0 0) / z.2.1 0 0) ?_).remodel ?_
  · smooth_at
    simp [eta_zero]
  · exact Eventually.of_forall (fun _ => by simp)

end

namespace Pulse.Amp

variable [Request] [Design]

section
variable [Moment]

def jac (L : Plan) (t : V 4) := jacmat L.switch (L.ref.cast t)

def J (L : Plan) (t : V 4) := (√zeta)⁻¹ • jac L t

def ell (L : Plan) (t : V 4) := L.first.dD (angle t)

def high (L : Plan) (v t : V 4) :=
  (√zeta)⁻¹ * (v ⬝ᵥ L.last.vD (angle t))

def body (L : Plan) (v t : V 4) :=
  (√zeta * (v ⬝ᵥ L.last.vU (angle t))) • L.first.dU (angle t) +
    (L.ratio t)⁻¹ • tx 0 (screen (angle t) v)

variable {L : Plan} {t : V 4}

lemma Jdual (h : L.Switch t) (hr : L.ratio t ≠ 0) (v : V 4) :
    (J L t)ᵀ *ᵥ (high L v t • ell L t + body L v t) = v := by
  refine dual_of fun w => ?_
  have ha := rad_angle h.small.pos
  rw [J, jac, smul_mulVec, dotProduct_smul, add_dotProduct, smul_dotProduct, body,
    add_dotProduct, smul_dotProduct, smul_dotProduct, ell, high, h.jac_dD, h.jac_dU,
    dot_screen (screen_perp ha v), h.jac_proj, dotProduct_smul]
  conv_rhs =>
    rw [← Rig.split (show L.last.C ≠ 0 from h.small.C) (angle t) w,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_comm v (tx _ _), dot_screen (screen_perp ha w),
      dotProduct_comm (screen (angle t) w)]
  simp only [smul_eq_mul]
  have hz := zeta_pos
  field_simp
  rw [Real.sq_sqrt hz.le]
  ring

def diffInv (L : Plan) (G B : Rep) (t : V 4) :=
  (L.inc.atTag G (zoom t))⁻¹ - (L.inc.atTag B (zoom t))⁻¹

lemma inverse (h : L.Switch t) (hr : L.ratio t ≠ 0) (G B : Rep) (v w : V 4) :
    bil ((L.ref.atTag (L.amplify G) t)⁻¹ - (L.ref.atTag (L.amplify B) t)⁻¹) v w =
      bil (diffInv L G B t) (high L v t • ell L t + body L v t)
        (high L w t • ell L t + body L w t) := by
  have e (G : Rep) : L.ref.atTag (L.amplify G) t =
      pull (L.inc.atTag G (zoom t)) (J L t) := by
    rw [Boost.atTag, h.amplify_eq, J, pull_smul, inv_pow, Real.sq_sqrt zeta_pos.le]; rfl
  have d : (J L t).det ≠ 0 := by
    rw [J, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos_of_pos zeta_pos).ne')) h.arrow.det
  rw [e, e, diffInv, sub_bil, sub_bil, inverse_pull_bil d (Jdual h hr v) (Jdual h hr w),
    inverse_pull_bil d (Jdual h hr v) (Jdual h hr w)]

end

variable [Scene] [Sparse]
attribute [local price_def] zeta eps r0

lemma mixed_cost : eps ≲[P] √zeta * r0 := by price []

/-- Local estimates in incident coordinates at a zooming positive depth. -/
structure Pair (L : Plan) (k : ℕ) (G B : Hy Rep) (t : Hy (V 4)) (t₀ : V 4) : Prop where
  tag : ExteriorTag t t₀
  switches : Ev (L.Switch t)
  home : Home L (zoom t) (rescale 0 t₀)
  depth_pos : Ev (0 < depth (zoom t))
  sound : Ev (L.inc.Exact 3 G (zoom t))
  base : Ev (L.inc.Exact 3 B (zoom t))
  jump : MetricJump L true (k+2) G B (zoom t) (rescale 0 t₀)

namespace Pair

variable {L : Plan} {k : ℕ} {G B : Hy Rep} {t : Hy (V 4)} {t₀ : V 4}
variable (h : Pair L k G B t t₀)
include h

lemma zoomJet : JetAt P k 1 zoom t := jet_of_near h.tag.jet_zoom

omit [Sparse] in
lemma ellJet : JetAt P k 1 (ell L) t :=
  jet_of_near (h.tag.jet_angle.post L.first.cd_dD.contDiffAt)

omit [Sparse] in
lemma highJet (v : V 4) : JetAt P k (√zeta)⁻¹ (high L v) t := by
  have hd : JetAt P k 1 (fun y => L.last.vD (angle y)) t :=
    jet_of_near (h.tag.jet_angle.post L.last.cd_vD.contDiffAt)
  unfold high
  ajprice [hd]

lemma diffJet : JetAt P k eps (diffInv L G B) t :=
  h.zoomJet.comp_left ((h.jump.of_le (Nat.le_add_right ..)).inv_eta.diff) (.const _)

lemma mixed_aux : JetAt P k (√zeta * r0) (diffInv L G B) t :=
  h.diffJet.mono mixed_cost

lemma bodyJet (v : V 4) : JetAt P k 1 (body L v) t := by
  have hr : JetAt P k 1 (fun y => (L.ratio y)⁻¹) t :=
    jet_of_near ((h.tag.jet_ratio L).inv one_ne_zero)
  have ha : JetAt P k 1 angle t := jet_of_near h.tag.jet_angle
  have hu : JetAt P k 1 (fun y => L.last.vU (angle y)) t :=
    jet_of_near (h.tag.jet_angle.post L.last.cd_vU.contDiffAt)
  have hd : JetAt P k 1 (fun y => L.first.dU (angle y)) t :=
    jet_of_near (h.tag.jet_angle.post L.first.cd_dU.contDiffAt)
  have hz : √zeta ≲[P] 1 := by price []
  unfold body screen
  ajprice [hr, ha, hu, hd, hz]

lemma mixed (v : V 4) :
    JetAt P k (√zeta * r0) (fun y => bil (diffInv L G B y) (body L v y) (ell L y)) t := by
  ajprice [h.mixed_aux, h.bodyJet v, h.ellJet]

lemma setup :
    Ev (∀ᶠ y in 𝓝 t, L.Switch y ∧ 0 < depth (zoom y) ∧
      L.inc.Exact 3 G (zoom y) ∧ L.inc.Exact 3 B (zoom y)) := by
  filter_upwards [h.switches, h.home.site, h.depth_pos, h.sound, h.base, h.zoomJet.cd]
    with _ hs he hd hg hb hz
  have hp := (cd_depth (k := 0) he.source.pos).continuousAt.eventually (lt_mem_nhds hd)
  filter_upwards [hs.eventually, hz.continuousAt.eventually (hp.and
    (he.continuous.eventually ((Sound.eventually hg).and (Sound.eventually hb))))] with y hs hy
  exact ⟨hs, hy⟩

lemma symm : Ev (∀ᶠ y in 𝓝 t, (diffInv L G B y).IsSymm) := by
  filter_upwards [h.setup] with _ hh
  filter_upwards [hh] with y hy
  exact (Sound.metric hy.2.2.1).isSymm.inv.sub (Sound.metric hy.2.2.2).isSymm.inv

variable [CurvatureAPI]

lemma double :
    JetAt P k ((√zeta)^2 * r0) (fun y => bil (diffInv L G B y) (ell L y) (ell L y)) t := by
  have hs : JetAt P k r0 (fun y =>
      L.inc.scaleAt G (zoom y) - L.inc.scaleAt B (zoom y)) t :=
    h.zoomJet.comp_left ((h.jump.scaleAt h.home le_rfl).diff.mono eps_le) (.const _)
  have hd : JetAt P k 1 depth t := jet_of_near h.tag.jet_depth
  have j : JetAt P k ((√zeta)^2 * r0) (fun y =>
      2 * (zeta * depth y) * (L.inc.scaleAt G (zoom y) - L.inc.scaleAt B (zoom y))) t := by
    ajprice [hs, hd, Ev.of_forall zeta_pos]
  refine j.congr ?_
  filter_upwards [h.setup,
    eventually_of_jet (h.tag.jet_zoom.andThen h.jump.left) eventually_timelike,
    eventually_of_jet (h.tag.jet_zoom.andThen h.jump.right) eventually_timelike]
    with _ hh hg hb
  filter_upwards [hh, hg, hb] with y hy hg hb
  obtain ⟨sw, hd, eg, eb⟩ := hy
  have he : L.inc.Site (zoom y) := sw.large
  change bil ((G _)⁻¹ - (B _)⁻¹) (L.inc.rig.dD (angle y)) (L.inc.rig.dD (angle y)) = _
  rw [sub_bil, ← sw.focus.angle_zoom, Boost.norm_depth he eg hd hg, Boost.norm_depth he eb hd hb,
    add_sub_add_left_eq_sub, ← mul_sub, sw.focus.depth_zoom]

lemma metric (base :
    NearJet k (L.ref.atTag (L.amplify B)) (fun _ => eta 4) t t₀) :
    NearJet k (L.ref.atTag (L.amplify G)) (fun _ => eta 4) t t₀ := by
  have d : JetAt P k r0 (fun y =>
      (L.ref.atTag (L.amplify G) y)⁻¹ - (L.ref.atTag (L.amplify B) y)⁻¹) t := by
    refine jet_of_bil (fun v w => ?_)
    have a := rank_one h.symm (h.diffJet.mono eps_le) (h.highJet v) (h.highJet w)
      (h.bodyJet v) (h.bodyJet w) h.double (h.mixed v) (h.mixed w)
    refine a.congr ?_
    filter_upwards [h.switches, eventually_of_jet (h.tag.jet_ratio (k := 0) L)
      (continuousAt_id.eventually_ne one_ne_zero)] with _ hs hr
    filter_upwards [hs.eventually, hr] with y hs hr using inverse hs hr G B v w
  have m := near_of_diff (near_inverse base) d tiny_r0
  exact (near_inverse m).congr (double_inv m) .rfl

end Pair

end Pulse.Amp

/-! ## Rank-one amplification for curvature -/

namespace Pulse.Amp
open SmoothBranching.Extensions
open scoped TensorLinear

structure Alt (D : T4 4) : Prop where
  first (i j k l) : D i j k l = -D j i k l
  last (i j k l) : D i j k l = -D i j l k

lemma Alt.smul {D : T4 4} (h : Alt D) (a : ℝ) : Alt (a • D) := by
  constructor <;> tensor_linear [h.first, h.last]

lemma Alt.sub {D E : T4 4} (h : Alt D) (g : Alt E) : Alt (D - E) := by
  constructor <;> tensor_linear [h.first, h.last, g.first, g.last]

lemma alt [CurvatureAPI] {G : Rep} {q : V 4} (hg : IsMetricAt 2 G q) (b : Boost) :
    Alt (b.divided G q) :=
  Alt.smul ⟨hg.weyl_skew_left, hg.weyl_skew_right⟩ _

def pullW (D A B : T4 4) : T4 4 :=
  fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, A a b i j * B c d k l * D a b c d

def lead (u s : V 4) (M : Mat 4 4) : T4 4 :=
  fun a b i j => u a * (s i * M b j - s j * M b i)

def pairM (M : Mat 4 4) : T4 4 :=
  fun a b i j => M a i * M b j

lemma lower (u s : V 4) (M : Mat 4 4) (α : ℝ) (D : T4 4) (h : Alt D) :
    let A := lead u s M + α • pairM M
    pull4 D (vecMulVec u s + α • M) = α^2 • pullW D A A := by
  dsimp only
  tensor_linear unfolding [pull4, eval4, pullW, lead, pairM] [h.first, h.last]

def screenMat (θ : V 3) := scr θ * jacmat sp 0

def headW (L : Plan) (θ : V 3) :=
  lead (L.first.vU θ) (L.last.dU θ) (screenMat θ)

lemma leading (L : Plan) (θ : V 3) (D : T4 4) :
    pullW D (headW L θ) (headW L θ) = plane (tx 1 (-θ)) (L.mark θ D) := by
  rw [← L.dU_last, Plan.mark_apply]
  tensor_linear unfolding [pullW, headW, lead, screenMat, plane, kulkarni, transverse, pull,
    Plan.marked, eval4]

lemma separate (D A B : T4 4) (r α : ℝ) :
    pullW D (r • A + α • B) (r • A + α • B) =
      r^2 • pullW D A A + α •
        (r • (pullW D A B + pullW D B A) + α • pullW D B B) := by
  tensor_linear unfolding [pullW]

lemma screenMat_mulVec (θ : V 3) (v : V 4) :
    screenMat θ *ᵥ v = tx 0 (screen θ v) := by
  rw [screenMat, ← mulVec_mulVec, jacmat_sp_eq_sliceIncl, sliceIncl_transpose_mulVec, scr_sp]

variable [Request] [Design]

section
variable [Moment]

def endMat (L : Plan) (t : V 4) :=
  vecMulVec (L.first.vD (angle t)) (L.last.dD (angle t))

def layerMat (L : Plan) (t : V 4) :=
  L.ratio t • screenMat (angle t) + √zeta • endMat L t

def tailW (L : Plan) (t : V 4) :=
  lead (L.first.vU (angle t)) (L.last.dU (angle t)) (endMat L t) + pairM (layerMat L t)

def rest (L : Plan) (t : V 4) (D : T4 4) :=
  L.ratio t •
    (pullW D (headW L (angle t)) (tailW L t) + pullW D (tailW L t) (headW L (angle t))) +
      √zeta • pullW D (tailW L t) (tailW L t)

lemma jac_form {L : Plan} {t : V 4} (h : L.Switch t) :
    jac L t = vecMulVec (L.first.vU (angle t)) (L.last.dU (angle t)) +
      √zeta • layerMat L t := by
  refine ext_of_mulVec_single fun i => ?_
  rw [jac, h.jac, add_mulVec, outer_mulVec, smul_mulVec, layerMat, add_mulVec, smul_mulVec,
    screenMat_mulVec, smul_mulVec, endMat, outer_mulVec, smul_add, smul_smul, smul_smul,
    ← sq, Real.sq_sqrt zeta_pos.le, smul_smul, add_assoc]
  exact congrArg _ (add_comm ..)

lemma lower_jac {L : Plan} {t : V 4} (h : L.Switch t) (D : T4 4) (hd : Alt D) :
    pull4 D (jac L t) = zeta •
      ((L.ratio t)^2 • plane (tx 1 (-angle t)) (L.mark (angle t) D) + √zeta • rest L t D) := by
  have e : lead (L.first.vU (angle t)) (L.last.dU (angle t)) (layerMat L t)
      + √zeta • pairM (layerMat L t) =
      L.ratio t • headW L (angle t) + √zeta • tailW L t := by
    tensor_linear unfolding [lead, headW, tailW, layerMat]
  rw [jac_form h, lower _ _ _ _ _ hd, e, Real.sq_sqrt zeta_pos.le, separate, leading]
  rfl

def input (L : Plan) (G : Rep) (t : V 4) := L.inc.atTag (L.inc.divided G) t

def diff (L : Plan) (G B : Rep) (t : V 4) :=
  eps⁻¹ • (input L G (zoom t) - input L B (zoom t))

def sig (L : Plan) (G B : Rep) (t : V 4) := L.mark (angle t) (diff L G B t)

/-- Scaled output curvature. -/
def output (L : Plan) (G : Rep) (t : V 4) :=
  (m ^ 2)⁻¹ • L.ref.atTag (L.ref.divided (L.amplify G)) t

omit [Request] [Design] [Moment] in
lemma sub_pull4 (D E : T4 4) (J : Mat 4 4) :
    pull4 (D - E) J = pull4 D J - pull4 E J := by
  tensor_linear unfolding [pull4, eval4]

lemma expansion [CurvatureAPI] {L : Plan} {G B : Rep} {t : V 4}
    (h : L.Switch t) (g : L.inc.Exact 3 G (zoom t)) (b : L.inc.Exact 3 B (zoom t)) :
    output L G t - output L B t =
      (L.ratio t)^2 • plane (tx 1 (-angle t)) (sig L G B t)
      + √zeta • rest L t (diff L G B t) := by
  have hg := (Sound.metric g).of_le (show 2 ≤ (3 : ℕ∞ω) by decide)
  have hb := (Sound.metric b).of_le (show 2 ≤ (3 : ℕ∞ω) by decide)
  have a := lower_jac h (diff L G B t) (((alt hg _).sub (alt hb _)).smul _)
  apply smul_right_injective _ zeta_pos.ne'
  dsimp only
  rw [sig, ← a, output, output, ← smul_sub, Boost.atTag, Boost.atTag, h.divided hg,
    h.divided hb, smul_smul, ← eps_zeta, _root_.mul_inv_rev, mul_inv_cancel_left₀ zeta_pos.ne',
    diff, smul_pull4, sub_pull4]
  rfl

end

variable [Scene] [Sparse]
attribute [local price_def] zeta eps r0

omit [Request] [Design] [Scene] [Sparse] in
lemma pairJet {k : ℕ} {t : Hy (V 4)} {A : Hy (V 4 → Mat 4 4)}
    {b : Budget}
    (ha : JetAt b k 1 A t) :
    JetAt b k 1 (fun y => pairM (A y)) t := by
  unfold pairM
  refine .pi fun _ => .pi fun _ => .pi fun _ => .pi fun _ => ?_
  ajprice [ha]

omit [Request] [Design] [Scene] [Sparse] in
lemma leadJet {b : Budget} {k : ℕ} {t : Hy (V 4)}
    {u s : Hy (V 4 → V 4)} {A : Hy (V 4 → Mat 4 4)}
    (hu : JetAt b k 1 u t) (hs : JetAt b k 1 s t) (ha : JetAt b k 1 A t) :
    JetAt b k 1 (fun y => lead (u y) (s y) (A y)) t := by
  unfold lead
  refine .pi fun _ => .pi fun _ => .pi fun _ => .pi fun _ => ?_
  ajprice [hu, hs, ha]

omit [Request] [Design] [Scene] [Sparse] in
lemma pullJet {b : Budget} {k : ℕ} {t : Hy (V 4)}
    {D A B : Hy (V 4 → T4 4)}
    (hd : JetAt b k 1 D t) (ha : JetAt b k 1 A t) (hb : JetAt b k 1 B t) :
    JetAt b k 1 (fun y => pullW (D y) (A y) (B y)) t := by
  unfold pullW
  refine .pi fun _ => .pi fun _ => .pi fun _ => .pi fun _ => ?_
  iterate 4 refine .sum fun _ _ => ?_
  ajprice [hd, ha, hb]

lemma restJet {k : ℕ} {t : Hy (V 4)} {t₀ : V 4}
    (L : Plan) (ht : ExteriorTag t t₀) {D : Hy (V 4 → T4 4)}
    (hd : JetAt P k 1 D t) :
    JetAt P k 1 (fun y => rest L y (D y)) t := by
  have ha := ht.jet_angle (k := k)
  have hr : JetAt P k 1 L.ratio t := jet_of_near (ht.jet_ratio L)
  have hu : JetAt P k 1 (fun y => L.first.vU (angle y)) t :=
    jet_of_near (ha.post L.first.cd_vU.contDiffAt)
  have hs : JetAt P k 1 (fun y => L.last.dU (angle y)) t :=
    jet_of_near (ha.post L.last.cd_dU.contDiffAt)
  have hz : √zeta ≲[P] 1 := by price []
  have he : JetAt P k 1 (endMat L) t := by
    apply jet_of_near (ha.post (g := fun θ =>
      vecMulVec (L.first.vD θ) (L.last.dD θ)) _)
    have hd := L.first.cd_vD (k := k)
    have hd' := L.last.cd_dD (k := k)
    unfold vecMulVec
    smooth_at
  have hm : JetAt P k 1 (fun y => screenMat (angle y)) t := by
    apply jet_of_near (ha.post (g := screenMat) _)
    unfold screenMat
    smooth_at
    exact cd_scr contDiffAt_id
  have hl : JetAt P k 1 (layerMat L) t := by
    unfold layerMat
    ajprice [he, hm, hr, hz]
  have hh := leadJet hu hs hm
  have he' : JetAt P k 1 (tailW L) t := (leadJet hu hs he).add (pairJet hl)
  unfold rest headW
  ajprice [pullJet hd hh he', pullJet hd he' hh, pullJet hd he' he', hr, hz]

omit [Request] [Design] [Scene] [Sparse] in
lemma rescale_angle {t : V 4} (ht : 0 < radius t) :
    angle (rescale 0 t) = angle t :=
  angle_label (by simp) (rad_angle ht)

variable {L : Plan} {k : ℕ} {G B : Hy Rep} {t : Hy (V 4)} {t₀ : V 4}

lemma read_sig (h : ExteriorTag t t₀)
    (hs : Law.Signal L k B G (zoom t) (rescale 0 t₀)) :
    NearJet k (sig L G B) (Law.target L) t t₀ := by
  refine (h.jet_zoom.andThen hs).congr ?_ ?_
  · filter_upwards [h.focus] with i hf
    filter_upwards [hf.eventually] with y hy
    simp only [Law.MarkD, sig, diff, input, hy.angle_zoom, map_smul, map_sub]
  · filter_upwards [near_radius h.pos₀] with y hy
    simp only [Law.target, rescale_angle hy]
    rfl

lemma Pair.curvature [CurvatureAPI]
    (h : Pair L k G B t t₀)
    (hd : JetAt P k eps (fun y => input L G y - input L B y) (zoom t))
    (hb : NearJet k (output L B) (fun _ => 0) t t₀)
    (hs : Law.Signal L k B G (zoom t) (rescale 0 t₀)) :
    NearJet k (output L G) (fun y => plane (tx 1 (-angle y)) (Law.target L y)) t t₀ := by
  have d : JetAt P k 1 (diff L G B) t := by
    unfold diff
    ajprice [h.zoomJet.comp_left hd (.const _)]
  have r : NearJet k (fun y => √zeta • rest L y (diff L G B y)) (fun _ => 0) t t₀ := by
    apply near_of_jet _ tiny_r0 h.tag.near
    have hz : √zeta ≲[P] r0 := by price []
    ajprice [restJet L h.tag d, hz]
  have hr := h.tag.jet_ratio (k := k) L
  have hp := (h.tag.jet_angle.prodMk (read_sig h.tag hs)).post (cd_plane
    ((contDiffAt_const (c := 1)).tx contDiffAt_fst.neg) contDiffAt_snd)
  refine ((((hr.mul hr).smul hp).add r).add hb).congr ?_
    (Eventually.of_forall fun _ => by simp)
  filter_upwards [h.setup] with _ hh
  filter_upwards [hh] with y hy
  rw [← sq, ← expansion hy.1 hy.2.2.1 hy.2.2.2, sub_add_cancel]

end Pulse.Amp

/-! ## Weaving the estimates -/

namespace Pulse
open Ultra.Extensions

variable [Request] [Design] [Scene] {L : Plan} {s : Bool} {k j : ℕ} {n : Hy Nav}
variable {B g G : Hy Rep} {t : Hy (V 4)} {t₀ : V 4} {z : Hy ℝ}

lemma shift {y : Hy (V 4)} (h : L.Tracks s k B G t) (e : Ev (t = y)) :
    L.Tracks s k B G y where
  sound := by filter_upwards [h.sound, e] with _ h e; rwa [← e]
  metric := h.metric.congr_point e
  curvature hp := (h.curvature ((hp.and e).mono fun h => h.2.symm ▸ h.1)).congr_point e

variable [Sparse]

lemma via_background (ho : L.Ok j) (hn : Surveyed L n B)
    (ht : ExteriorTag t t₀)
    (he : Ev (G =ᶠ[𝓝 (L.inc.cast (zoom t))] L.inc.boost n B)) :
    L.Shows k (L.amplify G) t t₀ (fun _ => 0) := by
  have e : Ev (L.amplify G =ᶠ[𝓝 (L.ref.cast t)] L.ref.boost n B) := by
    filter_upwards [he, ht.switch ho, ht.zoom_tag.bridge_inc ho hn.tame] with _ hg hs hb
    exact (hs.amplify_congr hg).trans (hs.near_amplify_boost hb B)
  have site : Ev (L.ref.Site t) := ht.source_ref L
  have s := hn.ref.shows _ _ ht k
  refine ⟨s.metric.congr ?_ .rfl, fun hp => (s.curvature hp).congr ?_ .rfl⟩
  · filter_upwards [e, site] with _ he hs using he.symm.comp_tendsto hs.continuous
  · filter_upwards [e, site] with _ he hs
    filter_upwards [Law.div_congr hs he.symm] with y hy using congrArg ((m^2)⁻¹ • ·) hy

omit [Sparse] [Request] [Design] [Scene] in
lemma limiting (ho : L.Ok j) (hj : j ≠ 0)
    (ht : ExteriorTag t t₀) (hp : Ev (L.lateTime t ≤ 1)) :
    (fun y => plane (tx 1 (-angle y)) (Law.target L y)) =ᶠ[𝓝 t₀] L.w.profile := by
  have h₀ := le_of_tendsto (L.continuous_lateTime.continuousAt.tendsto.comp ht.near) hp
  unfold Plan.lateTime at h₀
  have hh : t₀ 0 - 2 * depth t₀ < L.w.early := by linarith [ht.depth₀, ho.a_early]

  have c : ContinuousAt (fun y : V 4 => y 0 - 2 * depth y) t₀ :=
    (continuous_apply _).continuousAt.sub (continuousAt_const.mul
      ((cd_depth (k := 0) ht.pos₀).continuousAt))
  filter_upwards [near_radius ht.pos₀, c.eventually (gt_mem_nhds hh)] with y hy hh
  exact (ho.window.profile_single hj hy hh).symm

variable [CurvatureAPI] [BianchiAPI] [Canvas.EmptyAPI]

lemma axial_signal (hk : 2 ≤ k) (hj : k+2 ≤ j) (ho : L.Ok j) (hb : Ahead B)
    (hn : Surveyed L n B) (hg : LegEnd s j L.w B g)
    (ht : ExteriorTag t t₀) (hu : Ev (t 0 ≤ L.high 85 (angle t)))
    (h : Axial L s (100*k) n B g G t z) (hd : Ev (0 < depth (zoom t))) :
    Law.Signal L k (L.inc.boost n B) G (zoom t) (rescale 0 t₀) := by
  have hz : Ev (z ∈ Icc (depth (zoom t)) 0.506) := by
    filter_upwards [h.through, ht.focus] with _ hz hf; rwa [hf.depth_zoom]
  have hz' : Ev (z ∈ Icc 0 0.506) := by
    filter_upwards [hz, hd] with _ hz hd using ⟨hd.le.trans hz.1, hz.2⟩
  obtain ⟨z₀, hz₀, hzN⟩ := isCompact_Icc.exists_near hz'
  refine Law.transport_signal (smooth := s) ho hn.inc ht.zoom_tag.toExteriorTag hd hzN hz₀.1 hz
    (by omega : k+3 ≤ 100*k) (fun x hx => shift (h.tracks x ?_) ?_) ?_

  · filter_upwards [hx, ht.focus] with _ hx hf; rwa [← hf.depth_zoom]
  · filter_upwards [ht.focus] with _ hf; rw [hf.angle_zoom]; rfl
  · have hs := h.tracks z (h.through.mono fun hx => right_mem_Icc.mpr hx.1)
    refine NearJet.congr_point
      (origin hk hj ho hb hn hg (Law.incident_label ht hzN hz') ?_ ?_ h.origin).2 ?_ ?_
    · filter_upwards [hu, ht.unit, hz'] with _ hu ha hz
      rw [angle_label (add_pos_of_pos_of_nonneg zero_lt_one hz.1) ha]
      exact hu
    · exact hs.sound.mono fun hx => Sound.of_le hx (grade_mono s (by omega))
    · filter_upwards [ht.focus] with _ hf; rw [hf.angle_zoom]; rfl
    · rw [Amp.rescale_angle ht.pos₀]; rfl

lemma weave (hk : 2 ≤ k) (hj : k+2 ≤ j) (ho : L.Ok j) (hb : Ahead B)
    (hn : Surveyed L n B) (hg : LegEnd s j L.w B g)
    (ht : ExteriorTag t t₀) (hu : Ev (t 0 ≤ L.high 85 (angle t)))
    (hp : Ev (L.lateTime t ≤ 1))
    (h : Axial L s (100*k) n B g G t z) :
    L.Shows k (L.amplify G) t t₀ L.w.profile := by
  by_cases hz : Ev (0 < depth t)
  · have hd : Ev (0 < depth (zoom t)) := by
      filter_upwards [hz, ht.focus] with _ hz hf
      rw [hf.depth_zoom]; exact mul_pos zeta_pos hz
    have hr := ht.zoom_tag
    have tr : L.Tracks s (100*k) (L.inc.boost n B) G (zoom t) :=
      h.tracks _ (h.through.mono fun hx => left_mem_Icc.mpr hx.1)
    have pair : Amp.Pair L k G (L.inc.boost n B) t t₀ :=
      ⟨ht, ht.switch ho, hr.home ho, hd,
        tr.sound.mono (fun hx => Sound.of_le hx (le_grade s (show 3 ≤ 100*k by omega))),
        (hn.inc.sound _ _ hr).mono (fun hx => Sound.of_le hx (by decide)),
        (hn.inc.metric.metricJump hr tr.metric).of_le (by omega)⟩
    have test := via_background (k := k) ho hn ht (.of_forall .rfl)
    refine ⟨pair.metric test.metric, fun _ =>
      (pair.curvature ((tr.curvature hd).of_le (.of_forall (by omega)))
        (test.curvature hz) (axial_signal hk hj ho hb hn hg ht hu h hd)).congr
        (.of_forall .rfl) (limiting ho (by omega) ht hp)⟩

  · refine ⟨(via_background ho hn ht ?_).metric, fun hp => (hz hp).elim⟩
    filter_upwards [h.zero, ht.nonneg, ev_not.mpr hz] with _ hz hn hp using hz ((not_lt.mp hp).antisymm hn)

end Pulse

public theorem provideFlux [Request] [Design] [Scene] [Sparse]
    [CurvatureAPI] [BianchiAPI] [Canvas.EmptyAPI] : FluxAPI where
  init hk hj ho _ _ _ _ hb hn hg _ _ ht hu hG hor :=
    (Pulse.origin (by omega) (by omega) ho hb hn hg ht hu
      (hG.mono fun hx => Sound.of_le hx (grade_mono _ (by omega))) hor).1
  weave hk hj ho _ _ _ _ hb hn hg _ _ ht hu hp _ h :=
    Pulse.weave (by omega) (by omega) ho hb hn hg ht hu hp h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.provideFlux

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
