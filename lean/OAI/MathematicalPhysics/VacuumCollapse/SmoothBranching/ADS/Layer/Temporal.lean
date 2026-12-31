module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Route
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasFree
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv

/-!
# Temporal orientation and barriers

We show that on K the different times s, T, R in the three stages
give one temporal function. This also gives the spacelike exit checks.
Ends with assembly through `Layer.API`.

This corresponds to ADh3, ADh4.2 and the end of ADi2, with temporal
and past-sweep claims consolidated for this single final Piece.

* In the PECs we check spacelikeness of candidate tops and seams by
  the rig limit calculation (`Rig.Steep`): `Rig.pitched`. For the
  tiny guard spacelike margin in the incident region there is a
  separate issue in proving exactness (inside RiseAPI), **not**
  needed here: we use both incident and layer PEC estimates.
* On K this, with compatibility of directions along seams, reduces
  the geometry to a short list of conditions `Helm`. `bearing_time`
  is one of those compatibility checks: the incident PEC axis
  increases s; here we use control of the slope from navigation.
  `Cargo.steer` covers the active ceiling even *during* the s-part.
* `Splice`: the elementary construction to combine two times across
  a level set of the second, used twice on the three temporal phases.
* `Watches`: specifications for our time function. Includes that
  we never lose coorientation with the ceiling.
* `Safe` manages local checks with margin. No need to work with an
  atlas of glued germs for the temporal argument or the rim: just the
  single oriented wall `vessel`.
* `Ready`: also has comparator overlap at the entry (more precisely:
  solution from the leg); we check the bottom port correspondence.
* `arrive`: the resulting Piece. Use clock choice and ReadoutAPI off
  the shelf in `propagate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions Ultra.NearJet.Extensions
open scoped DecArith RealArith
open _root_.Set _root_.Filter
open Ultra
open _root_.Matrix
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Steep PEC functions -/

def grad (f : V 4 → ℝ) (p : V 4) : V 4 := fun i => pd i f p

lemma grad_dot (f : V 4 → ℝ) (p v : V 4) : grad f p ⬝ᵥ v = fderiv ℝ f p v := by
  rw [dotProduct_comm, fderiv_apply_eq_sum_pd]; rfl

lemma grad_continuous {f : V 4 → ℝ} {p : V 4} (h : ContDiffAt ℝ 1 f p) :
    ContinuousAt (grad f) p :=
  continuousAt_pi.mpr fun _ =>
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

lemma dot_ext {v w : V 4} (h : ∀ x, v ⬝ᵥ x = w ⬝ᵥ x) : v = w :=
  funext fun i => by simpa using h (Pi.single i 1)

def Climb (g : Mat 4 4) (v : V 4) := bil g⁻¹ v v < 0
def Climbing (g : Mat 4 4) (f : V 4 → ℝ) (p : V 4) := Climb g (grad f p)

/-- Timelike differential, with positive direction specified. -/
structure Pitch (g : Mat 4 4) (f : V 4 → ℝ) (p d : V 4) : Prop where
  cd : ContDiffAt ℝ 1 f p
  climbing : Climbing g f p
  pos : 0 < grad f p ⬝ᵥ d

lemma Climb.eventually {g : Mat 4 4} {v : V 4} (h : Climb g v) (hg : Lorentz g) :
    ∀ᶠ x in 𝓝 (g, v), Climb x.1 x.2 :=
  ((continuousAt_fst.matrix_inv hg.det_ne).bil continuousAt_snd continuousAt_snd).eventually
    (gt_mem_nhds h)

lemma Rig.pitched {A : Rig} {α : Hy ℝ} {t : Hy (V 4)} {z : V 4}
    {f : Hy (V 4 → ℝ)} {f₀ : V 4 → ℝ}
    (hc : A.C ≠ 0) (ha : Near (𝓝 0) α) (hp : Ev (0 < α)) (hz : 0 < radius z)
    (hf : NearJet 1 f f₀ t z) (hs : A.Steep f₀ z)
    {g : Hy (Mat 4 4)} (hg : Near (𝓝 (eta 4)) g) :
    Ev (Pitch g (f ∘ A.tag α) (A.cast α t) axis) := by
  obtain ⟨u, d, ha₁, ha₂, he⟩ := hs
  let v : V 4 := tx u (d • angle z)
  have hv : Climb (eta 4) v := by
    rw [Climb, inv_eta]
    change bil _ (tx u _) (tx u _) < 0
    rw [bil_eta_tx, smul_dotProduct, dotProduct_smul, rad_eq_one.mp (rad_angle hz)]
    simp only [smul_eq_mul]
    rarith [ha₁ * ha₂]
  have hpos : 0 < v ⬝ᵥ axis := by
    rw [show v = tx _ _ from rfl, tx_dot, axis, tx_zero, sp_tx, dotProduct_zero]
    rarith [ha₁, ha₂]
  have src := source_near hc ha hp hf.point hz
  have cd : Ev (ContDiffAt ℝ 1 f (A.tag α (A.cast α t))) := by
    filter_upwards [hf.cd, src] with i h s
    rw [s.tag_cast]
    exact h
  have hn : Near (𝓝 v) (grad (f ∘ A.tag α) (A.cast α t)) := by
    rw [near_pi]
    intro i
    let e : V 4 := Pi.single i 1
    have hz' : fderiv ℝ f₀ z (A.push 0 z e) = v i := by
      rw [he, ← show v ⬝ᵥ e = v i by simp [e], show v = tx _ _ from rfl, tx_dot,
        smul_dotProduct, smul_eq_mul]
    have hq : Near (𝓝 (A.push 0 z e)) (A.push α t e) :=
      (ha.prodMk hf.point).map (A.cd_push (k := 1) contDiffAt_fst contDiffAt_snd contDiffAt_const
        rfl hz).continuousAt
    rw [← hz']
    refine ((hf.near_fderiv le_rfl).clm_apply hq).congr ?_
    filter_upwards [cd, src, hp] with j h s a
    change _ = fderiv ℝ _ _ e
    rw [fderiv_comp _ (h.differentiableAt one_ne_zero) s.arrow.symm.diff, s.tag_cast,
      ContinuousLinearMap.comp_apply, s.fderiv_tag_cast a.ne']
  have hp' : ∀ᶠ w in 𝓝 v, 0 < w ⬝ᵥ axis :=
    (continuousAt_id.dotProduct continuousAt_const).eventually (lt_mem_nhds hpos)
  filter_upwards [cd, src, (hg.prodMk hn).ev (hv.eventually (lorentz_eta 4)), hn.ev hp']
    with i h s h₁ h₂ using ⟨h.comp _ (s.arrow.symm.cd.of_le (by decide)), h₁, h₂⟩

/-! ## Transport to canvas -/

section
variable [Request] [Design] [Moment]

/-- Direction from PEC, near the excursion/incident zone. -/
def Boost.bearing (b : Boost) (n : Nav) (t : V 4) :=
  jacmat (b.world n) (b.cast t) *ᵥ axis

namespace Boost.Bridge
variable {b : Boost} {n : Nav} {t p : V 4} {g : Rep} (h : b.Bridge n t p)
include h

lemma bearing_timelike (hg : bil (b.boost n g (b.cast t)) axis axis < 0) :
    bil (g p) (b.bearing n t) (b.bearing n t) < 0 := by
  rw [h.boost_eq, smul_bil, bil_pull] at hg
  exact neg_of_mul_neg_right hg (sq_nonneg _)

lemma pitch {f r : V 4 → ℝ}
    (hr : Pitch (b.boost n g (b.cast t)) (r ∘ b.tag) (b.cast t) axis)
    (hf : ContDiffAt ℝ 1 f p) (e : f =ᶠ[𝓝 p] r ∘ b.locate n) :
    Pitch (g p) f p (b.bearing n t) := by
  have he : r ∘ b.tag =ᶠ[𝓝 (b.cast t)] f ∘ b.world n := by
    apply h.near_cast
    filter_upwards [h.arrow.tends.eventually e] with s es c
    rw [Function.comp_apply, c.tag_eq, Function.comp_apply, c.world_eq, es,
      Function.comp_apply, c.locate_eq]
  have hgrad : grad (r ∘ b.tag) (b.cast t) =
      (jacmat (b.world n) (b.cast t))ᵀ *ᵥ grad f p := by
    apply dot_ext
    intro v

    rw [transpose_mulVec_dot, jacmat_mulVec, grad_dot, grad_dot, he.fderiv_eq,
      fderiv_comp _ (by rw [h.world_eq]; exact hf.differentiableAt one_ne_zero) h.atlas.diff,
      ContinuousLinearMap.comp_apply, h.world_eq]
  refine ⟨hf, ?_, ?_⟩
  · have hd := hr.climbing
    rw [Climbing, Climb, hgrad, h.boost_eq, mat_inv_real_smul, smul_bil,
      bil_inv_pull _ h.atlas.det] at hd
    exact neg_of_mul_neg_right hd (inv_nonneg.mpr (sq_nonneg _))
  · have hd := hr.pos
    rw [hgrad, transpose_mulVec_dot] at hd
    exact hd

end Boost.Bridge

lemma Boost.rise_time (b : Boost) (n : Nav) {p : V 4}
    (hd : DifferentiableAt ℝ (b.rig.T ∘ b.locate n) p) :
    grad (b.rig.T ∘ b.locate n) p ⬝ᵥ axis = b.rig.t / m := by
  let f := b.rig.T ∘ b.locate n
  have e (r : ℝ) : f (p + r • axis) = f p + r * (b.rig.t / m) := by
    unfold f
    simp only [Function.comp_apply, Rig.T, Boost.locate, label, tx_zero, Nav.U,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, mul_one,
      depth, radius, sp_tx, sp_add, sp_smul, smul_zero, add_zero]
    ring
  rw [grad_dot]
  have hl : HasDerivAt (fun r : ℝ => p + r • axis) axis 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const axis).const_add p)
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  change HasDerivAt (fun r => f (p + r • axis)) _ _ at hc
  simp only [e] at hc
  exact hc.unique (by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (b.rig.t / m)).const_add
    (f p)))

namespace Plan.Voyage
variable {L : Plan} {n : Nav} {p : V 4} (v : L.Voyage n)
include v

lemma first_t_pos : 0 < L.inc.rig.t := inv_pos.mpr (mul_pos zero_lt_two v.C_pos)

lemma T_axis (hp : sp p ∈ box) : 0 < grad (L.T n) p ⬝ᵥ axis :=
  (L.inc.rise_time n ((v.cd_T hp).differentiableAt (by decide))).symm ▸
    div_pos v.first_t_pos m_pos

lemma R_axis (hp : sp p ∈ box) : 0 < grad (L.R n) p ⬝ᵥ axis := by
  have e : L.R n = L.ref.rig.T ∘ L.ref.locate n :=
    funext fun _ => (L.last_T _).symm
  have hc := (v.cd_R hp).differentiableAt (by decide)
  rw [e] at hc ⊢
  rw [L.ref.rise_time n hc]
  exact div_pos one_pos m_pos

lemma bearing_time {t : V 4} (b : L.inc.Bridge n t p) (hp : sp p ∈ box)
    (hs : ∀ y ∈ box, 0 < (jacmat n.shoot y *ᵥ dir y) 0) :
    0 < L.inc.bearing n t 0 := by
  have hbox : L.inc.ray t ∈ box := by
    rwa [box, mem_ofPred_eq, ← b.pair.rad_eq]
  have hd : L.inc.rig.dD (angle t) ⬝ᵥ axis = -L.inc.rig.t := by
    rw [Rig.dD_dot, axis, tx_zero, sp_tx, dotProduct_zero, sub_zero, mul_one, mul_one]
    change (2 * L.C)⁻¹ - L.C⁻¹ = -(2 * L.C)⁻¹
    rw [mul_inv]
    rarith
  have hu : L.inc.rig.dU (angle t) ⬝ᵥ axis = L.C := by
    rw [Rig.dU_dot, axis, tx_zero, sp_tx, dotProduct_zero, sub_zero, mul_one]; rfl
  have he : screen (angle t) axis = 0 := by simp [screen, axis]
  specialize hs _ hbox
  rw [L.inc.dir_ray b.pos] at hs
  rw [Boost.bearing, b.jac_world, hd, hu, he, smul_zero, add_zero, neg_mul_neg,
    mulVec_smul, Pi.add_apply, tx_zero, Pi.smul_apply, smul_eq_mul]
  exact add_pos (mul_pos (mul_pos (v.reg_inc.speed_pos t) v.first_t_pos) hs)
    (mul_pos m_pos v.C_pos)

end Plan.Voyage

end

namespace Plan
variable [Request] [Design]

section
variable [Moment]

/-- The tilted ceiling, in layer tags. -/
def gable (L : Plan) (t : V 4) :=
  L.tiltTop 8 t - (L.δ * zeta) * depth t

lemma Voyage.gable_eq {L : Plan} {n : Nav} {p : V 4} (v : L.Voyage n) (hp : sp p ∈ box) :
    L.tilted n =ᶠ[𝓝 p] L.gable ∘ L.ref.locate n := by
  filter_upwards [(v.si hp).eventually_back, (v.dr hp).eventually_back] with y i r
  rw [Function.comp_apply, tilted, bar, R, gable]
  rw [cap, upper, ← dock_time, tiltTop, spot, dock,
    ← i.depth_eq, L.depth_zoom, r.depth_eq, ← i.dir_eq, r.dir_eq]
  ring

end

lemma Ok.gable_near [Scene] [Sparse] {L : Plan} {k : ℕ} (h : L.Ok k)
    {t : Hy (V 4)} {z : V 4} (ht : ExteriorTag t z) :
    NearJet 1 L.gable (L.tiltTop 8) t z := by
  simpa only [mul_zero, zero_mul, sub_zero] using!
    (((h.cd_tiltTop (s := 8) ht.pos₀).of_le (by decide)).nearJet (n := 1) ht.near).sub
    ((NearJet.const ((Near.const L.δ).mul near_zeta) ht.near).mul ht.jet_depth)

end Plan

namespace Plan
open Ultra.Extensions
variable [Request] [Design]

section
variable [Moment]

/-- Inputs for temporal assembly. -/
structure Helm (L : Plan) (n : Nav) (F : Rep) : Prop extends L.Voyage n where
  safe : ∀ p ∈ L.K n, Lorentz (F p) ∧ ContinuousAt F p
  slice : ∀ p ∈ L.rear n, Sliced (F p)
  steer : ∀ p ∈ L.left n, L.b₀ ≤ L.spot n p 0 →
    ∃ d, bil (F p) d d < 0 ∧ 0 < d 0 ∧ Pitch (F p) (L.T n) p d ∧ Pitch (F p) (L.bar n) p d
  turn : ∀ p ∈ L.right n, bil (F p) axis axis < 0 ∧
    Pitch (F p) (L.R n) p axis ∧ Pitch (F p) (L.tilted n) p axis

end

variable [Scene] [Sparse] {L : Plan} {j : ℕ} {n : Hy Nav} {p : Hy (V 4)}

lemma Ok.watch_tag (h : L.Ok j) (hn : Tame n) (hp : Ev (p ∈ L.K n))
    (hu : Ev (L.b₀ ≤ L.spot n p 0)) :
    ∃ z, IncidentTag (L.spot n p) z := by
  have he : Ev (L.spot n p ∈ rect L.b₀ (L.a + L.D - 1) 0 0.506) := by
    filter_upwards [h.voyage hn, hp, hu] with i v hp hu using
      ⟨⟨hu, (v.end_bound (kept hp).toRun).le⟩, v.nonneg (kept hp).box, (kept hp).depth_le⟩
  obtain ⟨z, -, ht⟩ := compact_rect.exists_near he
  exact ⟨z, ⟨ht, he.mono fun a => a.2.1⟩, he.mono fun a => a.2.2⟩

end Plan

lemma near_axis_timelike {g : Hy (Mat 4 4)} (hg : Near (𝓝 (eta 4)) g) :
    Ev (bil g axis axis < 0) :=
  hg.ev ((continuousAt_id.bil continuousAt_const continuousAt_const).eventually
    (gt_mem_nhds posture_eta.time))

namespace Cargo
open Plan
variable [Request] [Design] [Scene] [Sparse] {L : Plan} {s : Bool} {k j : ℕ}
  {n : Hy Nav} {g F : Hy Rep}
  (c : Cargo L s k n g F) (h : L.Ok j) (hn : Tame n)
include c h hn

lemma steer :
    Ev (∀ p ∈ L.left n, L.b₀ ≤ L.spot n p 0 →
      ∃ d, bil (F p) d d < 0 ∧ 0 < d 0 ∧ Pitch (F p) (L.T n) p d ∧ Pitch (F p) (L.bar n) p d) := by
  rw [ev_forall]; intro p; rw [ev_imp]; intro hp; rw [ev_imp]; intro hu
  obtain ⟨z, ht⟩ := h.watch_tag hn (hp.mono fun hp => hp.1) hu
  have hb : Ev (L.inc.Bridge n (L.spot n p) p) := by
    filter_upwards [hp, h.voyage hn, ht.source_inc h] with i hp v hs using
      ⟨v.si (kept hp.1).box, hs⟩
  have hx : Ev (L.inc.point n (L.spot n p) ∈ L.left n) := by
    filter_upwards [hp, hb] with i hp b; rwa [b.point_eq]
  have hg := (c.incident _ _ ht (hx.mono fun hx => hx.1) (hx.mono fun hx => hx.2)).near
  have hc : L.first.C ≠ 0 := h.C_pos.ne'
  have ha : Ev (0 < √eps) := .of_forall h.reg_inc.ang
  have h₁ := Rig.pitched hc near_sq_eps ha ht.pos₀
    ((L.first.cd_T ht.pos₀).nearJet ht.near) (L.first.steep_T hc ht.pos₀) hg
  have h₂ := Rig.pitched hc near_sq_eps ha ht.pos₀
    (((h.cd_cap ht.pos₀).of_le (by decide)).nearJet ht.near) (h.steep_cap 8 ht.pos₀) hg

  filter_upwards [hp, h.voyage hn, hb, hn.slope, near_axis_timelike hg, h₁, h₂]
    with i hp v b hs hg pt pb
  have hx := (kept hp.1).box
  exact ⟨_, b.bearing_timelike hg, v.bearing_time b hx hs,
    b.pitch pt ((v.cd_T hx).of_le (by decide)) .rfl,
    b.pitch pb ((v.cd_bar hx).of_le (by decide)) .rfl⟩

lemma turn :
    Ev (∀ p ∈ L.right n, bil (F p) axis axis < 0 ∧
      Pitch (F p) (L.R n) p axis ∧ Pitch (F p) (L.tilted n) p axis) := by
  rw [ev_forall]; intro p; rw [ev_imp]; intro hp
  obtain ⟨z, ht⟩ := h.right_tag hn hp
  have hx : Ev (L.ref.point n (L.dock n p) ∈ L.K n) := by
    filter_upwards [hp, h.nr hn] with i hp hb
    rw [(hb p hp).point_eq]
    exact hp.1
  have hg := (c.layer _ _ ht hx).metric.near
  have hc : L.last.C ≠ 0 := one_ne_zero
  have ha : Ev (0 < m) := .of_forall m_pos
  have h₁ := Rig.pitched hc near_m ha ht.pos₀
    ((L.last.cd_T ht.pos₀).nearJet ht.near) (L.last.steep_T hc ht.pos₀) hg
  have h₂ := Rig.pitched hc near_m ha ht.pos₀ (h.gable_near ht) (h.steep_tiltTop 8 ht.pos₀) hg
  filter_upwards [hp, h.voyage hn, h.nr hn, near_axis_timelike hg, h₁, h₂]
    with i hp v hb hg pt pb
  have b := hb p hp
  have hx := (kept hp.1).box
  have pr := b.pitch pt ((v.cd_R hx).of_le (by decide))
    (Eventually.of_forall fun q => (L.last_T _).symm)
  have pg := b.pitch pb ((v.cd_tilted hx).of_le (by decide)) (v.gable_eq hx)
  have ht := b.bearing_timelike hg
  have he : L.ref.bearing n (L.dock n p) = m • axis := by
    rw [Boost.bearing, b.jac_axis, axis, ← tx_smul, mul_one, smul_zero]

  rw [he, bil_smul_smul] at ht
  refine ⟨neg_of_mul_neg_right ht (sq_nonneg _), ⟨pr.cd, pr.climbing, v.R_axis hx⟩,
    pg.cd, pg.climbing, ?_⟩
  have p' := pg.pos
  rwa [he, dotProduct_smul, smul_eq_mul, mul_pos_iff_of_pos_left m_pos] at p'

lemma helm : Ev (L.Helm n F) := by
  filter_upwards [h.voyage hn, c.coast, c.trust, c.steer h hn, c.turn h hn]
    with i v hc ht hs hr using ⟨v, fun p hp => ⟨(hc p hp).lor, (hc p hp).cd.continuousAt⟩,
      fun p hp => (ht p hp.1 hp.2).valid.sliced, hs, hr⟩

end Cargo

/-! ## Temporal splice -/

/-- Start climbing faster upon crossing the level 0 of b. -/
def splice (e : ℝ) (a b : V 4 → ℝ) (p : V 4) := e * a p + expNegInvGlue (b p)

namespace Splice

def rate := deriv expNegInvGlue

lemma cd : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff (n := 1)
lemma continuous_rate : Continuous rate := cd.continuous_deriv le_rfl

lemma rate_eq (x : ℝ) : rate x = x⁻¹ ^ 2 * expNegInvGlue x := by
  apply HasDerivAt.deriv
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

lemma rate_pos {x : ℝ} (hx : 0 < x) : 0 < rate x :=
  (rate_eq x).symm ▸ mul_pos (pow_pos (inv_pos.mpr hx) _) (expNegInvGlue.pos_of_pos hx)
lemma rate_nonneg (x : ℝ) : 0 ≤ rate x :=
  (rate_eq x).symm ▸ mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
lemma rate_zero {x : ℝ} (hx : x ≤ 0) : rate x = 0 := by
  rw [rate_eq, expNegInvGlue.zero_of_nonpos hx, mul_zero]

variable {a b : V 4 → ℝ} {p : V 4} {e : ℝ}
  (ha : ContDiffAt ℝ 1 a p) (hb : ContDiffAt ℝ 1 b p)
include ha hb

lemma regular : ContDiffAt ℝ 1 (splice e a b) p :=
  (contDiffAt_const.mul ha).add (cd.contDiffAt.comp p hb)

lemma gradient :
    grad (splice e a b) p = e • grad a p + rate (b p) • grad b p := by
  apply dot_ext
  intro v
  have da := ha.differentiableAt one_ne_zero
  have db := hb.differentiableAt one_ne_zero
  have dc := cd.differentiable one_ne_zero (b p)
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, grad_dot, grad_dot, grad_dot]
  change fderiv ℝ (fun y => e * a y + (expNegInvGlue ∘ b) y) _ _ = _
  rw [fderiv_fun_add (da.const_mul _) (dc.comp _ db), fderiv_comp _ dc db,
    fderiv_const_mul da, _root_.add_apply, ContinuousLinearMap.comp_apply,
    fderiv_eq_smul_deriv]
  rw [_root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm _ (deriv _ _)]
  rfl

lemma before (ht : b p ≤ 0) : grad (splice e a b) p = e • grad a p := by
  rw [gradient ha hb, rate_zero ht, zero_smul, add_zero]

lemma pos (he : 0 < e) {d : V 4} (h₁ : 0 < grad a p ⬝ᵥ d)
    (h₂ : 0 < grad b p ⬝ᵥ d) :
    0 < grad (splice e a b) p ⬝ᵥ d := by
  rw [gradient ha hb, add_dotProduct, smul_dotProduct, smul_dotProduct]
  exact add_pos_of_pos_of_nonneg (mul_pos he h₁) (mul_nonneg (rate_nonneg _) h₂.le)

end Splice

lemma Climb.smul {g : Mat 4 4} {v : V 4} (h : Climb g v) {c : ℝ} (hc : 0 < c) :
    Climb g (c • v) := by
  rw [Climb, bil_smul_smul]
  exact mul_neg_of_pos_of_neg (pow_pos hc _) h

lemma Climb.add {g : Mat 4 4} {v w d : V 4} (hv : Climb g v) (hw : Climb g w)
    (hg : Lorentz g) (hd : bil g d d < 0) (hv' : 0 < v ⬝ᵥ d) (hw' : 0 < w ⬝ᵥ d)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    Climb g (s • v + t • w) := by
  have h := hg.good_ofTemporal hv
  have h₁ := Cone.ofTemporal_self hg hv
  have h₂ := (h.temporal_iff_bil ⟨hd, hv'⟩).mpr ⟨hw, hw'⟩
  exact h.temporal_bil_neg ((h₁.smul hs).add_mono (h₂.mono.smul ht))

lemma Climbing.eventually {g : Rep} {a : V 4 → ℝ} {p : V 4}
    (h : Climbing (g p) a p) (hg : Lorentz (g p)) (hc : ContinuousAt g p)
    (ha : ContDiffAt ℝ 1 a p) :
    ∀ᶠ y in 𝓝 p, Climbing (g y) a y :=
  (hc.prodMk_nhds (grad_continuous ha)).eventually (Climb.eventually h hg)

namespace Splice
variable {g : Rep} {a b : V 4 → ℝ} {p : V 4}
  (hg : Lorentz (g p)) (hc : ContinuousAt g p)
  (ha : ContDiffAt ℝ 1 a p) (hb : ContDiffAt ℝ 1 b p)
include hg hc ha hb

lemma near_seam (h₁ : Climbing (g p) a p) (h₂ : Climbing (g p) b p)
    (h : ∃ d, bil (g p) d d < 0 ∧ 0 < grad a p ⬝ᵥ d ∧ 0 < grad b p ⬝ᵥ d) :
    ∀ᶠ y in 𝓝 p, Lorentz (g y) → ∀ e : ℝ, 0 < e → Climbing (g y) (splice e a b) y := by
  obtain ⟨d, hd, hv, hw⟩ := h
  filter_upwards [h₁.eventually hg hc ha, h₂.eventually hg hc hb,
    ha.eventually (by decide), hb.eventually (by decide),
    (hc.bil continuousAt_const continuousAt_const).eventually (gt_mem_nhds hd),
    ((grad_continuous ha).dotProduct continuousAt_const).eventually (lt_mem_nhds hv),
    ((grad_continuous hb).dotProduct continuousAt_const).eventually (lt_mem_nhds hw)]
    with y h₁ h₂ ca cb hd hv hw hg e he
  rw [Climbing, gradient ca cb]
  exact Climb.add h₁ h₂ hg hd hv hw he (rate_nonneg _)

lemma near_after (hp : 0 < b p) (h₂ : Climbing (g p) b p) :
    ∀ᶠ z in 𝓝 ((0:ℝ), p), Climbing (g z.2) (splice z.1 a b) z.2 := by
  let v (z : ℝ × V 4) := z.1 • grad a z.2 + rate (b z.2) • grad b z.2
  have sd : ContinuousAt Prod.snd ((0:ℝ), p) := continuousAt_snd
  have hv : ContinuousAt v (0, p) :=
    (continuousAt_fst.smul ((grad_continuous ha).comp sd)).add
      (((continuous_rate.continuousAt.comp hb.continuousAt).comp sd).smul
        ((grad_continuous hb).comp sd))
  have h : Climb (g p) (v (0,p)) := by
    simpa only [v, zero_smul, zero_add] using Climb.smul h₂ (rate_pos hp)
  filter_upwards [((hc.comp sd).prodMk_nhds hv).eventually (h.eventually hg),
    continuousAt_snd.eventually (ha.eventually (by decide)),
    continuousAt_snd.eventually (hb.eventually (by decide))] with z h ca cb
  rw [Climbing, gradient ca cb]
  exact h

omit hg hc ha hb

lemma select {K : Set (V 4)} (hK : IsCompact K)
    (hs : ∀ p ∈ K, Lorentz (g p) ∧ ContinuousAt g p)
    (ha : ∀ p ∈ K, ContDiffAt ℝ 1 a p)
    (hb : ∀ p ∈ K, ContDiffAt ℝ 1 b p)
    (hl : ∀ p ∈ K, b p ≤ 0 → Climbing (g p) a p)
    (hr : ∀ p ∈ K, 0 ≤ b p → Climbing (g p) b p)

    (hm : ∀ p ∈ K, b p = 0 →
      ∃ d, bil (g p) d d < 0 ∧ 0 < grad a p ⬝ᵥ d ∧ 0 < grad b p ⬝ᵥ d) :
    ∃ e > 0, ∀ p ∈ K, Climbing (g p) (splice e a b) p := by
  have hc : ∀ᶠ e in 𝓝 (0:ℝ), ∀ p ∈ K, 0 < e → p ∈ K → Climbing (g p) (splice e a b) p := by
    apply hK.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨hg, hc⟩ := hs p hp
    obtain h|h|h := lt_trichotomy (b p) 0
    · filter_upwards [((hb p hp).continuousAt.comp continuousAt_snd).eventually (gt_mem_nhds h)]
        with z hz he hy
      rw [Climbing, before (ha _ hy) (hb _ hy) (le_of_lt hz)]
      exact Climb.smul (hl _ hy (le_of_lt hz)) he
    · filter_upwards [continuousAt_snd.eventually (near_seam hg hc (ha p hp) (hb p hp)
        (hl p hp h.le) (hr p hp h.ge) (hm p hp h))] with z hz he hy using hz (hs _ hy).1 _ he
    · filter_upwards [near_after hg hc (ha p hp) (hb p hp) h (hr p hp h.le)]
      exact fun _ hz _ _ => hz
  obtain ⟨e, he, h⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0:ℝ))).and
    (hc.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e, he, fun p hp => h p hp he hp⟩

end Splice

/-! ## A time for the whole passage -/

def horizontal (p : V 4) := p 0
lemma cd_hor {p : V 4} : ContDiffAt ℝ 1 horizontal p := cd_zero.contDiffAt
lemma grad_hor_dot (p d : V 4) : grad horizontal p ⬝ᵥ d = d 0 := by
  rw [grad_dot]
  exact fderiv_zero_slot ..

lemma grad_hor (p : V 4) : grad horizontal p = Pi.single 0 1 :=
  dot_ext fun d => by simp [grad_hor_dot]

/-- The active face differential is timelike, on the same side as dτ. -/
def Facing (g : Mat 4 4) (τ f : V 4 → ℝ) (p : V 4) :=
  ∃ d, bil g d d < 0 ∧ 0 < grad τ p ⬝ᵥ d ∧ Pitch g f p d

namespace Plan
variable [Request] [Design] [Moment]

structure Watches (L : Plan) (n : Nav) (F : Rep) (τ : V 4 → ℝ) : Prop where
  time : ∀ p ∈ L.K n, Pitch (F p) τ p axis
  entry : ∀ p ∈ L.bottom n, ∀ᶠ y in 𝓝 p, ∃ c : ℝ, 0 < c ∧
    grad τ y = c • grad horizontal y
  face_inc : ∀ p ∈ L.K n, L.bar n p = 0 → Facing (F p) τ (L.bar n) p
  face_ref : ∀ p ∈ L.K n, L.tilted n p = 0 → Facing (F p) τ (L.tilted n) p

namespace Helm
variable {L : Plan} {n : Nav} {F : Rep} {p : V 4} (h : L.Helm n F)
include h

lemma climb_rear (hp : p ∈ L.rear n) : Climbing (F p) horizontal p := by
  rw [Climbing, grad_hor]
  exact (h.slice p hp).good.temporal_bil_neg (h.slice p hp).temporal

lemma cd₁ (hp : p ∈ L.K n) : ContDiffAt ℝ 1 (L.T n) p :=
  (h.cd_T (kept hp).box).of_le (by decide)
lemma cd₂ (hp : p ∈ L.K n) : ContDiffAt ℝ 1 (L.R n) p :=
  (h.cd_R (kept hp).box).of_le (by decide)

lemma first : ∃ e > 0, ∀ p ∈ L.left n, Climbing (F p) (splice e horizontal (L.T n)) p := by
  apply Splice.select h.compact_left (fun _ hp => h.safe _ hp.1)
    (fun _ _ => cd_hor) (fun _ hp => h.cd₁ hp.1)
    (fun _ hp ht => h.climb_rear ⟨hp.1, ht⟩)
  · intro p hp ht
    obtain ⟨_, _, _, hd, _⟩ := h.steer p hp (h.beyond (kept hp.1).toRun ht).1
    exact hd.climbing
  · intro p hp ht
    obtain ⟨d, hd, he, hf, _⟩ := h.steer p hp (h.beyond (kept hp.1).toRun ht.ge).1
    exact ⟨d, hd, by rwa [grad_hor_dot], hf.pos⟩

lemma bar_active (hp : p ∈ L.K n) (hb : L.bar n p = 0) :
    p ∈ L.left n ∧ L.b₀ ≤ L.spot n p 0 := by
  have hk := kept hp
  have hr := hk.topR
  rw [tilted, hb, zero_add] at hr
  refine ⟨⟨hp, nonpos_of_mul_nonpos_right hr h.tilt⟩, ?_⟩
  rw [bar, cap, sub_eq_zero] at hb
  rw [hb]
  refine le_trans ?_ ((h.early_high (h.unit hk.box) (by rarith)).trans
    (h.high_upper (h.nonneg hk.box)))
  have ha := h.a_early; unfold a at ha; darith [ha]

lemma tilted_active (hp : p ∈ L.K n) (ht : L.tilted n p = 0) :
    p ∈ L.right n := by
  rw [tilted] at ht
  exact ⟨hp, nonneg_of_mul_nonneg_right (by darith [ht, (kept hp).topI]) h.tilt⟩

lemma watches : ∃ τ, L.Watches n F τ := by
  obtain ⟨c, hc, hcl⟩ := h.first
  let u := splice c horizontal (L.T n)
  have cd (p) (hp : p ∈ L.K n) : ContDiffAt ℝ 1 u p := Splice.regular cd_hor (h.cd₁ hp)
  have hu (p) (hp : p ∈ L.K n) : 0 < grad u p ⬝ᵥ axis :=
    Splice.pos cd_hor (h.cd₁ hp) hc (by rw [grad_hor_dot]; exact one_pos)
      (h.T_axis (kept hp).box)
  obtain ⟨e, he, hcr⟩ := Splice.select h.compact h.safe cd (fun _ hp => h.cd₂ hp)
    (fun _ hp hr => hcl _ ⟨hp, hr⟩)
    (fun _ hp hr => (h.turn _ ⟨hp, hr⟩).2.1.climbing)
    (fun _ hp hr => ⟨axis, (h.turn _ ⟨hp, hr.ge⟩).1, hu _ hp, h.R_axis (kept hp).box⟩)
  have hax (p) (hp : p ∈ L.K n) : 0 < grad (splice e u (L.R n)) p ⬝ᵥ axis :=
    Splice.pos (cd p hp) (h.cd₂ hp) he (hu p hp) (h.R_axis (kept hp).box)
  refine ⟨_, fun p hp => ⟨Splice.regular (cd p hp) (h.cd₂ hp), hcr p hp, hax p hp⟩,
    ?_, ?_, ?_⟩
  · intro p hp
    have ct := h.cd₁ hp.1
    have cr := h.cd₂ hp.1
    have ht := h.bottom_T hp
    have hr := h.R_neg (kept hp.1).toRun ht.le

    filter_upwards [ct.eventually (by decide), cr.eventually (by decide),
      ct.continuousAt.eventually (gt_mem_nhds ht), cr.continuousAt.eventually (gt_mem_nhds hr)]
      with y ct cr ht hr
    refine ⟨e*c, mul_pos he hc, ?_⟩
    rw [Splice.before (Splice.regular cd_hor ct) cr (le_of_lt hr),
      Splice.before cd_hor ct (le_of_lt ht), smul_smul]
  · intro p hp hb
    obtain ⟨hl, h₁⟩ := h.bar_active hp hb
    obtain ⟨d, hd, ht, hpt, hpb⟩ := h.steer p hl h₁
    refine ⟨d, hd, ?_, hpb⟩
    rw [Splice.before (cd p hp) (h.cd₂ hp) hl.2, smul_dotProduct]
    exact mul_pos he (Splice.pos cd_hor (h.cd₁ hp) hc (by rwa [grad_hor_dot]) hpt.pos)
  · intro p hp ht
    obtain ⟨hd, _, hf⟩ := h.turn p (h.tilted_active hp ht)
    exact ⟨axis, hd, hax p hp, hf⟩

end Helm
end Plan

/-! ## Conformal wall from the chosen orientation -/

def vessel (F : Rep) (τ : V 4 → ℝ) : Wall (flat 4) :=
  { Canvas.wall 1 F with h := ⟨fun p => Cone.ofTemporal (F p) (grad τ p)⟩ }

lemma vessel_factor (F : Rep) (τ : V 4 → ℝ) :
    (vessel F τ).Ω = Canvas.factor 1 := wall_factor_one F

lemma temporal_grad {g : Lor (flat 4)} {f : V 4 → ℝ} {p : V 4} (hc : ContDiffAt ℝ 1 f p)
    (ht : (g.cone p).temporal (grad f p)) :
    g.TemporalAt f p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hc, ?_⟩
  intro v hv hn
  rw [jac_mulVec_line, mderiv_flat, ← grad_dot]
  exact ht v hv hn

/-- Suitable point with ambient margin. -/
structure Safe (k : ℕ∞ω) (F : Rep) (τ : V 4 → ℝ) (p : V 4) : Prop where
  coast : Coast k F p
  time : Pitch (F p) τ p axis

namespace Safe
open Cone.Extensions
variable {k : ℕ∞ω} {F : Rep} {τ : V 4 → ℝ} {p : V 4} (h : Safe k F τ p)
include h

lemma good : ((vessel F τ).h.cone p).Good :=
  h.coast.lor.good_ofTemporal h.time.climbing

lemma temporal : (vessel F τ).h.TemporalAt τ p :=
  temporal_grad h.time.cd (Cone.ofTemporal_self h.coast.lor h.time.climbing)

lemma continuous : ContinuousAt (vessel F τ).h.cone p :=
  h.coast.cd.continuousAt.tendsto.cone_ofTemporal (grad_continuous h.time.cd)
    h.coast.lor h.time.climbing (h.coast.lorentz.mono fun _ hg => hg.isSymm)

lemma eventually : ∀ᶠ y in 𝓝 p, Safe k F τ y := by
  filter_upwards [h.coast.toSound.eventually, eventually_eventually_nhds.mpr h.coast.boundary,
      h.time.cd.eventually (by decide), h.time.climbing.eventually
        h.coast.lor h.coast.cd.continuousAt h.time.cd,
      ((grad_continuous h.time.cd).dotProduct continuousAt_const).eventually
        (lt_mem_nhds h.time.pos)] with y s b c t a using ⟨⟨s, b⟩, c, t, a⟩

lemma wall_time (hp : 1 * rad (sp p) = π / 2) :
    (vessel F τ).h.time p (tx 1 0) := by
  obtain ⟨c, hc, hi⟩ := h.coast.boundary.self_of_nhds hp
  refine ⟨?_, h.time.pos⟩
  rw [hi _ _ (by simp) (by simp)]
  simpa using hc

omit h

lemma wall_good [Canvas.FreeAPI] (hk : 2 ≤ k) (hk' : k ≤ ∞)
    {U : Set (V 4)} (ho : Canvas.Open 1 U) (hs : ∀ p ∈ U, Safe k F τ p) :
    (vessel F τ).Good k U := by
  refine Canvas.FreeAPI.wall_good (g := (vessel F τ).h) one_pos hk hk' ho ?_ ?_
    (fun p hp => (hs p hp).coast.boundary.self_of_nhds) (fun p hp => (hs p hp).wall_time)
  · refine ⟨{p | Safe k F τ p}, fun _ hp => hs _ hp, ?_⟩
    rw [Lor.regular_flat, Lor.goodOn_flat]
    exact ⟨⟨fun _ hp => good hp, fun _ hp => (continuous hp).continuousWithinAt⟩,
      isOpen_iff_mem_nhds.mpr (fun _ hp => eventually hp),
      fun _ hp => (coast hp).cd.contDiffWithinAt⟩
  · intro p hp hr
    rw [one_mul] at hr
    have hf := (factor_pos (p := p) (by darith [show radius p < π/2 from hr, Real.pi_pos])).mpr hr
    rw [phys_one, one_pow]
    exact (hs p hp).coast.ric hf

end Safe

lemma Safe.face {k : ℕ∞ω} {F : Rep} {τ f : V 4 → ℝ} {p : V 4}
    (h : Safe k F τ p) (hf : Facing (F p) τ f p) :
    ∀ᶠ y in 𝓝 p, (vessel F τ).h.TemporalAt f y := by
  obtain ⟨d, hd, hv, hp⟩ := hf
  have hc := h.coast.cd.continuousAt
  filter_upwards [h.eventually,
    (hc.bil continuousAt_const continuousAt_const).eventually (gt_mem_nhds hd),
    ((grad_continuous h.time.cd).dotProduct continuousAt_const).eventually (lt_mem_nhds hv),
    hp.cd.eventually (by decide), hp.climbing.eventually h.coast.lor hc hp.cd,
    ((grad_continuous hp.cd).dotProduct continuousAt_const).eventually (lt_mem_nhds hp.pos)]
    with y s hd hv c t hw using
      temporal_grad c ((s.good.temporal_iff_bil ⟨hd, hv⟩).mpr ⟨t, hw⟩)

lemma Safe.fence {k : ℕ∞ω} {F : Rep} {τ f : V 4 → ℝ} {p : V 4}
    (h : Safe k F τ p) (hc : ContinuousAt f p) (hl : f p ≤ 0)
    (hf : f p = 0 → Facing (F p) τ f p) :
    ∃ U ∈ 𝓝 p, ∀ y, (vessel F τ).h.Causal U y p → f y ≤ 0 := by
  obtain lt|eq := hl.lt_or_eq
  · exact ⟨{y | f y < 0}, hc.eventually (gt_mem_nhds lt), fun _ hy => le_of_lt hy.left_mem⟩
  · refine ⟨{y | (vessel F τ).h.TemporalAt f y}, h.face (hf eq), fun y hy => ?_⟩
    have ht : (vessel F τ).h.TemporalOn f {y | (vessel F τ).h.TemporalAt f y} := fun _ => id
    exact (hy.temporal_le ht).trans hl

/-- Get a relative-open set from through-the-wall validity with margin. -/
lemma canvas_hood {K : Set (V 4)} {P : V 4 → Prop}
    (h : ∀ p ∈ K, radius p ≤ π/2 ∧ (∀ᶠ y in 𝓝 p, radius y ≤ π/2 → P y)) :
    ∃ U, K ⊆ U ∧ Canvas.Open 1 U ∧ ∀ y ∈ U, P y := by
  refine ⟨{p | radius p ≤ π/2 ∧ (∀ᶠ y in 𝓝 p, radius y ≤ π/2 → P y)}, fun _ => h _,
    ⟨fun _ hp => ball_one.mpr hp.1, ?_⟩, fun _ hp => hp.2.self_of_nhds hp.1⟩
  intro p hp
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_eventually_nhds.mpr hp.2)] with y hy he using ⟨ball_one.mp hy, he⟩

lemma vessel_slice {F g : Rep} {τ : V 4 → ℝ} {p : V 4}
    (he : F p = g p) (he' : ∃ c : ℝ, 0 < c ∧ grad τ p = c • grad horizontal p) :
    (vessel F τ).h.cone p = (Canvas.wall 1 g).h.cone p := by
  change Cone.ofTemporal (F p) _ = Cone.ofSlice (g p)
  rw [he]
  refine Cone.eq rfl ?_
  obtain ⟨c, hc, h⟩ := he'
  intro d
  rw [Cone.ofTemporal_time, h, smul_dotProduct, grad_hor_dot, smul_eq_mul,
    mul_pos_iff_of_pos_left hc]
  rfl

lemma vessel_emb {F g : Rep} {τ : V 4 → ℝ} {k : ℕ∞ω} {U : Set (V 4)}
    (he : ∀ p ∈ U, (vessel F τ).h.cone p = (Canvas.wall 1 g).h.cone p) :
    (Canvas.wall 1 g).Emb (vessel F τ) k U U id where
  cdNear := ⟨_, isOpen_univ, subset_univ _, reg_flat.id.cdOn⟩
  det := by intros; rw [jac_id, det_one]; exact one_ne_zero
  phys := by
    refine ⟨isOpen_interior, mapsTo_id _, reg_flat.id.cdOn, ?_, ?_⟩
    · intro p hp
      rw [id_eq, jac_id, Cone.pull_one]
      simp only [Wall.g, he p (interior_subset hp)]
      rfl
    · intros; rw [jac_id, det_one]; exact one_ne_zero
  face := fun _ hp => hp
  mark := fun _ _ => rfl
  injOn := injOn_id _

lemma temporal_minus {g : Rep} {p : V 4} (hs : Sliced (g p)) (r : ℝ) :
    (Canvas.wall 1 g).h.TemporalAt (fun y => horizontal y - r) p := by
  apply temporal_grad (cd_hor.sub contDiffAt_const)
  have he : grad (fun y => horizontal y - r) p = grad horizontal p :=
    dot_ext fun v => by rw [grad_dot, grad_dot, fderiv_sub_const]
  rw [he, grad_hor]
  exact hs.temporal

/-! ## Building the piece -/

variable [Request] [Design]

namespace Plan
variable [Moment]

structure Ready (L : Plan) (k : ℕ∞ω) (n : Nav) (g F : Rep) (τ : V 4 → ℝ) : Prop
    extends L.Voyage n where
  order : 30 ≤ k
  highOrder : k ≤ ∞
  coast : ∀ p ∈ L.K n, Coast k F p
  base : ∀ p ∈ L.bottom n, Match F g p
  trusts : ∀ p ∈ L.bottom n, Trust k g p
  watches : L.Watches n F τ

def crossing (L : Plan) (n : Nav) (F : Rep) (τ : V 4 → ℝ) (U : Set (V 4)) : Passage :=
  ⟨vessel F τ, U, L.K n, L.bottom n⟩

namespace Ready
variable {L : Plan} {k : ℕ∞ω} {n : Nav} {g F : Rep} {τ : V 4 → ℝ} {p : V 4}
  (h : L.Ready k n g F τ)
include h

lemma of_le {j} (hl : 30 ≤ j) (hj : j ≤ k) : L.Ready j n g F τ :=
  { h with order := hl
           highOrder := hj.trans h.highOrder
           coast := fun _ hp => (h.coast _ hp).of_le hj
           trusts := fun _ hp => (h.trusts _ hp).of_le ((by decide : 2 ≤ (30:ℕ∞ω)).trans hl) hj }

lemma safe (hp : p ∈ L.K n) : Safe k F τ p :=
  ⟨h.coast _ hp, h.watches.time _ hp⟩

lemma two : 2 ≤ k := le_trans (by decide) h.order

lemma down (he : p ∈ L.K n \ L.bottom n) : (vessel F τ).Down (L.K n) p := by
  have s := h.safe he.1
  have hp := kept he.1
  obtain ⟨A, ha, hf⟩ := s.fence (h.cd_bar hp.box).continuousAt hp.topI
    (h.watches.face_inc _ he.1)
  obtain ⟨B, hb, hg⟩ := s.fence (h.cd_tilted hp.box).continuousAt hp.topR
    (h.watches.face_ref _ he.1)
  have ht : 2 * r0 < p 0 := hp.enter.lt_of_ne fun ht => he.2 ⟨he.1, ht.symm⟩
  let C := {y | L.bar n y ≤ 0 → L.tilted n y ≤ 0 → y ∈ L.K n}
  refine ⟨(A ∩ B) ∩ C,
    inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem ha hb)) ?_, ?_⟩
  · rw [vessel_factor]
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h.near_mem he.1),
      mem_nhdsWithin_of_mem_nhds ((continuous_apply _).continuousAt.eventually (lt_mem_nhds ht))]
      with y hΩ hm ht using hm hΩ (le_of_lt ht)
  · intro y hy
    exact hy.left_mem.2 (hf y (hy.mono (fun _ hy => hy.1.1)))
      (hg y (hy.mono (fun _ hy => hy.1.2)))

lemma meet (hp : p ∈ L.bottom n) :
    ∀ᶠ y in 𝓝 p, radius y ≤ π/2 →
      (vessel F τ).h.cone y = (Canvas.wall 1 g).h.cone y := by
  filter_upwards [h.base _ hp, h.watches.entry _ hp] with y he ha hy
  have hw := (factor_nonneg (p := y) (by darith [hy, Real.pi_pos])).mpr hy
  exact vessel_slice (he hw) ha

lemma horizontal (hp : p ∈ L.bottom n) :
    (vessel F τ).h.TemporalAt (fun y => y 0) p := by
  apply temporal_grad cd_hor
  rw [(h.meet hp).self_of_nhds (kept hp.1).box.2]
  change (Cone.ofSlice (g p)).temporal (grad Layer.horizontal p)
  rw [grad_hor]
  exact (h.trusts _ hp).valid.sliced.temporal

variable [Canvas.FreeAPI]

lemma hood : ∃ U, L.K n ⊆ U ∧ (vessel F τ).Good k U := by
  obtain ⟨U, hu, ho, hs⟩ := canvas_hood (P := Safe k F τ) (fun _ hp =>
    ⟨(kept hp).box.2, (h.safe hp).eventually.mono fun _ s _ => s⟩)
  exact ⟨U, hu, Safe.wall_good h.two h.highOrder ho hs⟩

variable [Canvas.API]

lemma bottom (U : Set (V 4)) :
    (L.crossing n F τ U).piece.Bottom k (port g (L.bottom n)) id := by
  obtain ⟨O, hu, ho, hs⟩ := canvas_hood (K := L.bottom n) (P := fun y =>
    Safe k F τ y ∧ Canvas.Valid 1 k g y ∧
      (vessel F τ).h.cone y = (Canvas.wall 1 g).h.cone y) fun p hp => by
        refine ⟨(kept hp.1).box.2, ?_⟩
        filter_upwards [(h.safe hp.1).eventually, (h.trusts _ hp).near, h.meet hp]
          with y s v e hy using ⟨s, v hy, e hy⟩
  have ht := (Safe.wall_good h.two h.highOrder ho (fun y hy => (hs y hy).1)).toLocal
  have hv := (Canvas.API.wall_good one_pos h.two h.highOrder ho
    (fun y hy => (hs y hy).2.1)).toLocal
  refine ⟨?_, ⟨O, O, hv, ht, hu, vessel_emb (fun y hy => (hs y hy).2.2)⟩,
    image_id _, ?_⟩
  · exact ⟨⟨O, hv, hu⟩, h.compact_bottom,
      fun _ hp => temporal_minus (h.trusts _ hp).valid.sliced _,
      fun _ hp => sub_eq_zero.mpr hp.2⟩
  · exact fun _ _ => Eventually.of_forall fun y hy =>
      ⟨sub_nonneg.mpr (kept hy).enter, fun he => ⟨hy, sub_eq_zero.mp he⟩⟩

lemma good {U} (hu : L.K n ⊆ U) (hw : (vessel F τ).Good k U)
    (pol : Pol) {b : cyl → cyl} (hb : ∃ z, IsWarp b z) :
    (L.crossing n F τ U).Good k pol b L.w g := by
  refine ⟨⟨h.order, ⟨U, hw.toLocal, hu⟩, h.compact,
    ⟨τ, fun _ hp => (h.safe hp).temporal⟩, fun _ hp => hp.1, h.compact_bottom,
    fun _ => h.down⟩, h.bottom U, h.seam_subset, h.bottom_subset, hu, hw, ?_⟩
  obtain ⟨z, hz⟩ := hb
  cases pol with
  | past => exact hw.reverse.remark hz
  | future => exact hw.remark hz

end Ready
end Plan

/-! ## Assembly through ADi -/

variable [Scene] [Sparse]

namespace Plan.Sailing
variable {L : Plan} {s : Bool} {k j : ℕ} {n : Hy Nav} {B g F : Hy Rep}
  (h : L.Sailing s k j n B g)
include h

lemma ready (c : Cargo L s k n g F) :
    ∃ τ : Hy (V 4 → ℝ), Ev (L.Ready (grade s k) n g F τ) := by
  rw [← ev_exists]
  filter_upwards [h.loaded, c.helm h.ok h.tame, c.coast, c.base] with i l r hc hb
  obtain ⟨τ, ht⟩ := r.watches
  exact ⟨τ, r.toVoyage, le_grade _ h.order, grade_le _ _, hc, hb,
    fun _ hp => (l.trust_bottom hp).of_le h.two (grade_mono _ h.le_j), ht⟩

lemma arrive [CargoAPI] [Canvas.FreeAPI] [Canvas.API] (p : Pol) {T : Hy ℝ}
    {b : Hy (cyl → cyl)} (hb : Adjusted T b) :
    ∃ A : Hy Passage, Arrived L s k p n g b A ∧
      ∀ i, 30 ≤ i → i ≤ k → Ev (A.Good (grade s i) p b L.w g) := by
  obtain ⟨F, c⟩ := CargoAPI.make h.order h.extra h.ok h.ahead h.survey h.leg
  obtain ⟨τ, ht⟩ := h.ready c
  obtain ⟨U, hu⟩ := ev_exists.mp (ht.mono fun r => r.hood)
  have good (i : ℕ) (lo : 30 ≤ i) (hi : i ≤ k) :
      Ev ((L.crossing n F τ U).Good (grade s i) p b L.w g) := by
    filter_upwards [ht, hu, hb.warp] with _ r hu hw
    have r' := r.of_le (le_grade s lo) (grade_mono _ hi)

    exact r'.good hu.1 (hu.2.of_le r'.two (grade_mono _ hi)) p hw
  refine ⟨L.crossing n F τ U, ⟨good _ h.order le_rfl, .of_forall (vessel_factor _ _),
    .of_forall rfl, .of_forall rfl, ht.mono (fun r _ => r.horizontal), ?_, ?_⟩, good⟩
  · intro t z hz hd hi
    obtain ⟨he, hp⟩ := h.ok.incident_has h.tame hz hd hi
    exact ⟨hp.mono (fun hp => hp.1),
      c.incident _ _ he (hp.mono fun hp => hp.1) (hp.mono fun hp => hp.2)⟩
  · intro t z hz hd hi
    have he := ExteriorTag.mk hz (hd.mono fun hd => hd.1)
    have hp := h.ok.layer_has h.tame he hi
    exact ⟨hp, c.layer _ _ he hp⟩

end Plan.Sailing

theorem propagate [Navigation] [Clocks] [PilotAPI] [DivisionAPI] [CargoAPI] [ReadoutAPI]
    [Canvas.API] [Canvas.FreeAPI] [Wall.FGAPI] [CurvatureAPI] [ConformalAPI] : API where
  run s k p {T B g b w} hk hB hb hg := by
    obtain ⟨L, rfl, h⟩ := hg.window.exists_plan
    have hs : L.Sailing s (100 * k) (cost k) (navigate B) B g :=
      ⟨by omega, by unfold cost; omega, h, hB, survey h hB, hg⟩
    obtain ⟨A, ha, hg⟩ := hs.arrive p hb
    exact ⟨A, ReadoutAPI.report hk (hs.ok.of_le hs.le_j) hB hb hs.tame ha (hg k hk (by omega))⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.propagate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
