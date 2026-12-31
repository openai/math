module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.PulseLaw

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# The leg pulse in incident coordinates

ADh2: metric estimate and shear/news limit after the first boost.

In this version the optical coordinates are fixed to agree **exactly**
with leg coordinates on this annulus. Use the longitudinal-slot
estimate of `LegEnd` directly there to handle all amplification.

See `Hit` for the setup at an annulus tag. The main steps:

* `Band`: coordinate change. Absorbing the conformal factor,
  its Jacobian J has scale √ε on vU and scale 1/√ε on vD,
  the latter mapping into the model null-ray direction (1,θ).
  Hence the rank-one expansion of `Band.dual` for the inverse
  transpose, with only the longitudinal term (ell) amplified.
* `Hit.metric`: for the difference of inverse metrics, apply
  `rank_one`. Compensation comes from the longitudinal slot
  mod ray (bad), which has difference of order ε².
* `Hit.news`: normalized shear difference is essentially `readWave`,
  whose time derivative is easy to read off from the leg estimate.
* `origin`: combine with curvature formulas to initialize estimates
  and the signal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Set Filter Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix

open SmoothBranching.Extensions
open scoped Ultra.JPrice

/-! ## A rank-one amplification lemma for quadratic forms -/

section
variable {b : Budget} {k : ℕ} {δ α : Hy ℝ} {t : Hy (V 4)}

public lemma rank_one {g : Hy Rep} {l e f : Hy (V 4 → V 4)} {u v : Hy (V 4 → ℝ)}
    (sym : Ev (∀ᶠ y in 𝓝 t, (g y).IsSymm))
    (hg : JetAt b k δ g t)
    (hu : JetAt b k α⁻¹ u t) (hv : JetAt b k α⁻¹ v t)
    (he : JetAt b k 1 e t) (hf : JetAt b k 1 f t)
    (A : JetAt b k (α ^ 2 * δ) (fun y => bil (g y) (l y) (l y)) t)
    (B : JetAt b k (α * δ) (fun y => bil (g y) (e y) (l y)) t)
    (C : JetAt b k (α * δ) (fun y => bil (g y) (f y) (l y)) t) :
    JetAt b k δ (fun y => bil (g y) (u y • l y + e y) (v y • l y + f y)) t := by
  have hd : JetAt b k δ (fun y =>
      u y * (v y * bil (g y) (l y) (l y) + bil (g y) (f y) (l y)) +
      (v y * bil (g y) (e y) (l y) + bil (g y) (e y) (f y))) t := by
    ajprice [A, B, C, hu, hv, he, hf, hg]
  refine hd.congr ?_
  filter_upwards [sym] with i hi
  filter_upwards [hi] with y hy
  rw [bil_add_left, bil_smul_left, bil_add_right, bil_add_right,
    bil_smul_right, bil_smul_right, bil_comm hy (l y) (f y)]

public lemma jet_of_bil {g : Hy Rep}
    (h : ∀ v w, JetAt b k δ (fun y => bil (g y) v w) t) :
    JetAt b k δ g t := by
  have he : JetAt b k δ (fun y i j => g y i j) t := .pi fun i => .pi fun j => by
    simpa only [bil_single] using h (Pi.single i 1) (Pi.single j 1)
  exact he

public lemma near_inverse {g : Hy Rep} {t₀ : V 4}
    (h : NearJet k g (fun _ => eta 4) t t₀) :
    NearJet k (fun y => (g y)⁻¹) (fun _ => eta 4) t t₀ := by
  simpa only [id_eq, inv_eta] using h.post (contDiffAt_id.matrix_inv eta_det_ne)

public lemma double_inv {g : Hy Rep} {t₀ : V 4}
    (h : NearJet k (fun y => (g y)⁻¹) (fun _ => eta 4) t t₀) :
    Ev ((fun y => (g y)⁻¹⁻¹) =ᶠ[𝓝 t] g) := by
  have d : ∀ᶠ x : Mat 4 4 in 𝓝 (eta 4), x.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually_ne eta_det_ne
  filter_upwards [h.near.ev d.eventually_nhds, h.cd] with i hi hc
  filter_upwards [hc.continuousAt.eventually hi] with y hy
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ne_eq, inv_eq_zero] at hy
  exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)

end

public lemma inverse_pull_bil {J : Mat 4 4} (hd : J.det ≠ 0)
    {p q v w : V 4} (hv : Jᵀ *ᵥ p = v) (hw : Jᵀ *ᵥ q = w) (g : Mat 4 4) :
    bil (pull g J)⁻¹ v w = bil g⁻¹ p q := by
  subst v; subst w
  have he : (pull g J)⁻¹ = pull g⁻¹ J⁻¹ᵀ := by
    rw [inv_pull, pull, transpose_transpose]
  rw [he, bil_pull, mulVec_mulVec, mulVec_mulVec, ← transpose_mul, mat_mul_inv hd,
    transpose_one, one_mulVec, one_mulVec]

public lemma dual_check {J : Mat 4 4} {p v : V 4} {A : Rig} {θ : V 3}
    (hC : A.C ≠ 0) (hθ : rad θ = 1)
    (hu : p ⬝ᵥ J *ᵥ A.vU θ = v ⬝ᵥ A.vU θ)
    (hd : p ⬝ᵥ J *ᵥ A.vD θ = v ⬝ᵥ A.vD θ)
    (hs : ∀ s, θ ⬝ᵥ s = 0 → p ⬝ᵥ J *ᵥ tx 0 s = v ⬝ᵥ tx 0 s) :
    Jᵀ *ᵥ p = v := by
  refine dual_of fun w => ?_
  rw [← Rig.split hC θ w]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, hu, hd, hs _ (screen_perp hθ w)]

/-! ## Annular geometry -/

variable [Request] [Design]

section
variable [Moment]

def ρ (L : Plan) (t : V 4) := L.inc.x t / r0

/-- Tag to annular argument (ann gives the macro point). -/
def leg (L : Plan) (t : V 4) := tx (t 0) (ρ L t • angle t)

def stretch (t : V 4) := depth t / (√eps * r0)

def r (L : Plan) (t : V 4) := depth t * ρ L t / L.inc.N t

def drop (L : Plan) (t : V 4) := depth t * (Real.sin (L.inc.x t) / r0) ^ 2

def J (L : Plan) (n : Nav) (t : V 4) :=
  stretch t • jacmat (L.inc.world n) (L.inc.cast t)

def phys (L : Plan) (g : Rep) (t : V 4) := physAnn g (leg L t)

structure Band (L : Plan) (n : Nav) (t : V 4) : Prop
    extends Boost.Bridge L.inc n t (L.inc.point n t) where
  depth_pos : 0 < depth t
  straight : n.shoot =ᶠ[𝓝 (L.inc.ray t)] fun z => tx (rad z) z

variable {L : Plan} {n : Nav} {t : V 4}

lemma ρ_pos : 0 < ρ L t := div_pos (L.inc.pos_x _) r0_pos
lemma leg_zero (L : Plan) (t : V 4) : leg L t 0 = t 0 := rfl

namespace Band
variable (h : Band L n t)
include h

lemma unit : rad (angle t) = 1 := rad_angle h.pos

lemma eventually : ∀ᶠ y in 𝓝 t, Band L n y := by
  have c := (L.inc.cd_ray (k := 0) h.pos).continuousAt
  filter_upwards [h.toBridge.near_tag,
    (cd_depth (k := 0) h.pos).continuousAt.eventually (lt_mem_nhds h.depth_pos),
    c.eventually h.straight.eventuallyEq_nhds] with y hy hp he using ⟨hy, hp, he⟩

lemma leg_radius : radius (leg L t) = ρ L t := by
  rw [leg, radius_tx, rad_smul, abs_of_pos ρ_pos, h.unit, mul_one]

lemma leg_angle : angle (leg L t) = angle t := by
  rw [leg, angle_tx, dir_smul ρ_pos, dir_eq h.unit]

lemma macroPoint : ann (leg L t) = L.inc.point n t := by
  rw [ann, h.leg_radius, leg_zero, leg, sp_tx, smul_smul, ρ, mul_div_cancel₀ _ r0_pos.ne',
    Boost.point, h.straight.eq_of_nhds, L.inc.rad_ray h.pos, ← tx_add, add_zero]
  rfl

lemma stretch_pos : 0 < stretch t := div_pos h.depth_pos (mul_pos h.regular.ang r0_pos)

lemma scale : Canvas.factor 1 (ann (leg L t)) =
    stretch t * L.inc.stretch (L.inc.point n t) := by
  rw [h.macroPoint, h.toBridge.scale, h.toBridge.omega]
  rw [← mul_div_assoc, mul_div_right_comm]; rfl

lemma factor : 0 < Canvas.factor 1 (ann (leg L t)) := by
  rw [h.scale]
  exact mul_pos h.stretch_pos h.toBridge.stretch_pos

lemma det : (J L n t).det ≠ 0 := by
  rw [J, det_smul]
  exact mul_ne_zero (pow_ne_zero _ h.stretch_pos.ne') h.atlas.det

lemma boost (g : Rep) :
    L.inc.boost n g (L.inc.cast t) = pull (phys L g t) (J L n t) := by
  rw [h.boost_eq, J, pull_smul, phys, physAnn, Canvas.phys, smul_pull, smul_smul, h.scale,
    h.macroPoint, mul_pow, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 h.stretch_pos.ne'), inv_pow]

lemma rpos : 0 < r L t := div_pos (mul_pos h.depth_pos ρ_pos) h.pos_N

lemma dpos : 0 < drop L t :=
  mul_pos h.depth_pos (pow_pos (div_pos (Real.sin_pos_of_mem_Ioo (L.inc.range_x t)) r0_pos) 2)

lemma J_U :
    J L n t *ᵥ L.inc.rig.vU (angle t) = tx (√eps * depth t) 0 := by
  rw [J, smul_mulVec, h.jac_vU, ← tx_smul, smul_zero]
  congr 1
  have ha : 0 < √eps := h.regular.ang
  have hr := r0_pos
  rw [stretch, ← eps_mul]
  field_simp
  rw [Real.sq_sqrt eps_pos.le]

lemma diff_shoot (s : V 3) :
    jacmat n.shoot (L.inc.ray t) *ᵥ s = tx (angle t ⬝ᵥ s) s := by
  have hr : 0 < rad (L.inc.ray t) := L.inc.rad_ray h.pos ▸ L.inc.pos_x _
  replace hr := rad_pos_iff.mp hr
  rw [jacmat_mulVec, h.straight.fderiv_eq]
  change fderiv ℝ (fun z => tx (rad z) (id z)) _ _ = _
  rw [fderiv_tx (differentiableAt_rad hr) differentiableAt_id, fderiv_rad hr, L.inc.dir_ray h.pos,
    fderiv_id]
  rfl

lemma J_D :
    J L n t *ᵥ L.inc.rig.vD (angle t) =
      (-(drop L t / √eps)) • tx 1 (angle t) := by
  rw [J, smul_mulVec, h.jac_vD, h.diff_shoot, rad_eq_one.mp h.unit, smul_smul]
  congr 1
  change _ * -(Real.sin (L.inc.x t) ^ 2 / r0) = _
  rw [stretch, drop]
  ring

lemma J_scr {s : V 3} (hs : angle t ⬝ᵥ s = 0) :
    J L n t *ᵥ tx 0 s = r L t • tx 0 s := by
  rw [J, smul_mulVec, h.jac_screen hs, h.diff_shoot, hs, smul_smul]
  congr 1
  change _ * (_ * (√eps / _)) = _
  rw [stretch, r, ρ]
  have ha : 0 < √eps := h.regular.ang
  field_simp

lemma shear_boost (g : Rep) :
    shear (angle t) (L.inc.boost n g (L.inc.cast t)) =
      (r L t)^2 • shear (angle t) (phys L g t) := by
  have e : J L n t * scr (angle t) = r L t • scr (angle t) := by
    apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, smul_mulVec, scr_mulVec, h.J_scr (proj_perp h.unit _)]
  rw [shear_apply, shear_apply, scrTF_tf, scrTF_tf, h.boost, ← pull_mul, e, pull_smul, tf_smul]

end Band
end

section
omit [Request] [Design]

def ell (t : V 4) := tx 1 (-angle t)

lemma ell_ray {t : V 4} (ht : rad (angle t) = 1) :
    ell t ⬝ᵥ tx 1 (angle t) = 0 := by
  rw [ell, Rig.tx_dot, tx_zero, sp_tx, neg_dotProduct, rad_eq_one.mp ht, one_mul, add_neg_cancel]

end

section
variable [Moment]

def high (L : Plan) (v t : V 4) :=
  (√eps)⁻¹ * (depth t)⁻¹ * (v ⬝ᵥ L.first.vU (angle t))

def low (L : Plan) (v t : V 4) :=
  -√eps * (drop L t)⁻¹ * (v ⬝ᵥ L.first.vD (angle t))

def body (L : Plan) (v t : V 4) :=
  low L v t • tx 0 (angle t) + (r L t)⁻¹ • tx 0 (screen (angle t) v)

variable {L : Plan} {n : Nav} {t : V 4}

lemma body_ray (v : V 4) (ht : rad (angle t) = 1) :
    body L v t ⬝ᵥ tx 1 (angle t) = low L v t := by
  rw [body, add_dotProduct, smul_dotProduct, smul_dotProduct, Rig.tx_dot, Rig.tx_dot, sp_tx,
    dotProduct_comm _ (angle t), rad_eq_one.mp ht, dotProduct_comm, screen_perp ht]
  simp

lemma Band.dual (h : Band L n t) (v : V 4) :
    (J L n t)ᵀ *ᵥ (high L v t • ell t + body L v t) = v := by
  have ha : 0 < √eps := h.regular.ang
  have rig : L.inc.rig = L.first := rfl
  refine dual_check h.regular.C h.unit ?_ ?_ ?_
  · rw [h.J_U, dotProduct_comm, Rig.tx_dot, zero_dotProduct, add_zero]
    simp only [body, ell, Pi.add_apply, Pi.smul_apply, tx_zero, mul_zero, add_zero, smul_eq_mul,
      mul_one, rig, high]
    have hd := h.depth_pos
    field_simp
  · rw [h.J_D, dotProduct_smul, add_dotProduct, smul_dotProduct, ell_ray h.unit,
      smul_zero, zero_add, body_ray v h.unit, smul_eq_mul, low, rig]
    have hd := h.dpos
    field_simp
  · intro s hs
    rw [h.J_scr hs, dotProduct_smul, add_dotProduct, smul_dotProduct, ell, Rig.tx_dot,
      tx_zero, mul_zero, sp_tx, neg_dotProduct, hs, neg_zero, add_zero, smul_zero, zero_add,
      body, add_dotProduct, smul_dotProduct, Rig.tx_dot, zero_mul, sp_tx, hs, add_zero, smul_zero,
      zero_add, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ h.rpos.ne',
      Rig.tx_dot, zero_mul, sp_tx, zero_add, dotProduct_comm _ s, ← dot_screen hs,
      dotProduct_comm]

def diffInv (L : Plan) (B g : Rep) (t : V 4) :=
  (phys L g t)⁻¹ - (phys L B t)⁻¹

lemma Band.bad_part (h : Band L n t) (B g : Rep) (p : V 4) :
    bil (diffInv L B g t) p (ell t) =
      (diffInv L B g t *ᵥ ell t) 0 * (p ⬝ᵥ tx 1 (angle t)) +
      p ⬝ᵥ tx 0 (bad g (leg L t) - bad B (leg L t)) := by
  let v := diffInv L B g t *ᵥ ell t
  have e : bad g (leg L t) - bad B (leg L t) = sp v - v 0 • angle t := by
    simp only [bad, h.leg_angle, v, diffInv, phys, ell, sub_mulVec, sp_sub, Pi.sub_apply, sub_smul]
    exact sub_sub_sub_comm ..
  rw [e, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add, ← tx_smul, ← tx_add,
    add_zero, mul_one, add_sub_cancel, tx_sp]
  rfl

lemma Band.inverse (h : Band L n t) (B g : Rep) (v w : V 4) :
    bil ((L.inc.boost n g (L.inc.cast t))⁻¹ - (L.inc.boost n B (L.inc.cast t))⁻¹) v w =
      bil (diffInv L B g t) (high L v t • ell t + body L v t)
        (high L w t • ell t + body L w t) := by
  rw [h.boost, h.boost, diffInv, sub_bil, sub_bil,
    inverse_pull_bil h.det (h.dual v) (h.dual w),
    inverse_pull_bil h.det (h.dual v) (h.dual w)]

end

/-! ## Regularity from leg inputs -/

section
open scoped SmoothAt
variable [Moment] {L : Plan} {n : Nav} {t : V 4} {k j : ℕ∞ω}

lemma cd_ann {u : V 4} (hp : 0 < radius u) : ContDiffAt ℝ k ann u :=
  ((contDiffAt_const.mul (cd_radius hp)).add
    (contDiffAt_const.mul cd_zero.contDiffAt)).tx ((contDiffAt_const (c := r0)).smul (spCLM 3).contDiff.contDiffAt)

structure Ready (k : ℕ∞ω) (g : Rep) (u : V 4) : Prop where
  pos : 0 < radius u
  cd_phys : ContDiffAt ℝ k (physAnn g) u
  det : (physAnn g u).det ≠ 0
  symm : ∀ᶠ y in 𝓝 u, (physAnn g y).IsSymm

lemma Band.ready (h : Band L n t) {g : Rep}
    (hv : Canvas.Valid 1 j g (L.inc.point n t)) (hk : k ≤ j) :
    Ready k g (leg L t) := by
  have hp : 0 < radius (leg L t) := h.leg_radius.symm ▸ ρ_pos
  have hr : 0 < radius (ann (leg L t)) := h.macroPoint.symm ▸ h.range.1
  have f := pow_ne_zero 2 h.factor.ne'
  rw [← h.macroPoint] at hv
  refine ⟨hp, ((((cd_factor hr).pow 2).inv f).smul
    (hv.near_cd.self_of_nhds.of_le hk)).comp _ (cd_ann hp), ?_, ?_⟩
  · rw [physAnn, Canvas.phys, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero f)) hv.near_sliced.self_of_nhds.det_ne
  · filter_upwards [(cd_ann (k := 0) hp).continuousAt.eventually hv.near_sliced] with _ hy
    exact hy.isSymm.smul _

variable {u : V 4} {B g : Rep}

lemma Ready.cd_bad (h : Ready k g u) : ContDiffAt ℝ k (bad g) u := by
  have hi := h.cd_phys.matrix_inv h.det
  have ha : ContDiffAt ℝ k angle u := cd_angle h.pos
  unfold bad
  smooth_at

lemma cd_wave (hb : Ready k B u) (hg : Ready k g u) :
    ContDiffAt ℝ k (wave B g) u :=
  ((cd_radius hg.pos).div_const _).smul
    (cd_shear (cd_angle hg.pos) (hg.cd_phys.sub hb.cd_phys))

lemma cd_discrepancy (hb : Ready j B u) (hg : Ready j g u)
    {w : Window} (hn : ContDiffAt ℝ k w.news (tx (u 0) (angle u))) (hk : k+1 ≤ j) :
    ContDiffAt ℝ k (discrepancy w B g) u :=
  ((cd_wave hb hg).pd 0 hk).sub
    (hn.comp u (cd_zero.contDiffAt.tx (cd_angle hg.pos)))

/-- Normalized shear difference. -/
def shearDiff (L : Plan) (n : Nav) (B g : Rep) (t : V 4) :=
  eps⁻¹ • (Law.Shear L (L.inc.boost n g) t - Law.Shear L (L.inc.boost n B) t)

def lead (L : Plan) (t : V 4) := depth t ^ 2 * ρ L t

def readWave (L : Plan) (B g : Rep) (t : V 4) :=
  lead L t • wave B g (leg L t)

lemma Band.read (h : Band L n t) (B g : Rep) :
    readWave L B g t = (L.inc.N t)^2 • shearDiff L n B g t := by
  rw [shearDiff, Law.Shear, Law.Shear, h.shear_boost, h.shear_boost, ← smul_sub, ← map_sub,
    smul_smul, smul_smul, readWave, wave, smul_smul, h.leg_radius, h.leg_angle, shear_apply]
  apply congrArg (fun c : ℝ => c • scrTF (angle t) (phys L g t - phys L B t))
  rw [lead, r]
  have hn := h.pos_N
  field_simp

lemma cd_ρ (hp : 0 < radius t) : ContDiffAt ℝ k (ρ L) t :=
  (L.inc.cd_x hp).div_const _

lemma cd_leg (hp : 0 < radius t) : ContDiffAt ℝ k (leg L) t :=
  cd_zero.contDiffAt.tx ((cd_ρ hp).smul (cd_angle hp))

lemma cd_lead (hp : 0 < radius t) : ContDiffAt ℝ k (lead L) t :=
  ((cd_depth hp).pow 2).mul (cd_ρ hp)

lemma pd_read (hp : 0 < radius t)
    (hw : DifferentiableAt ℝ (wave B g) (leg L t)) :
    pd 0 (readWave L B g) t = lead L t • pd 0 (wave B g) (leg L t) := by
  obtain ⟨a, x, rfl⟩ : ∃ a x, tx a x = t := ⟨_, _, tx_sp _⟩
  have hd : DifferentiableAt ℝ (readWave L B g) (tx a x) :=
    ((cd_lead hp).differentiableAt one_ne_zero).smul
      (hw.comp _ ((cd_leg hp).differentiableAt one_ne_zero))
  apply (hasDerivAt_tx_left hd).unique
  rw [leg, tx_zero] at hw ⊢
  refine ((hasDerivAt_tx_left hw).const_smul _).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => by
    simp only [readWave, leg, lead, ρ, Boost.x, depth, radius_tx, tx_zero, angle_tx, Pi.smul_apply]

end

/-! ## At the leg -/

variable [Scene] [Sparse]

structure Hit (L : Plan) (smooth : Bool) (j : ℕ) (n : Hy Nav)
    (B g : Hy Rep) (t : Hy (V 4)) (t₀ : V 4) : Prop where
  ok : L.Ok j
  bg : Ahead B
  chart : Surveyed L n B
  solution : LegEnd smooth j L.w B g
  tag : IncidentTag t t₀
  upper : Ev (t 0 ≤ L.high 85 (angle t))
  overlap : Ev (0.34 ≤ depth t)
  strip : Ev (L.inc.point n t ∈ L.w.strip)

namespace Hit
open Ultra.NearJet.Extensions
variable {L : Plan} {s : Bool} {j : ℕ} {n : Hy Nav} {B g : Hy Rep}
variable {t : Hy (V 4)} {t₀ : V 4} (h : Hit L s j n B g t t₀)
include h

lemma band : Ev (Band L n t) := by
  have o : Ev (0.32 ≤ depth t) := h.overlap.mono ((by norm_num : (0.32 : ℝ) ≤ 0.34).trans)
  filter_upwards [h.tag.bridge_inc h.ok h.chart.tame, h.tag.leg h.ok h.chart.tame o, o]
    with _ hb hs ho using ⟨hb, lt_of_lt_of_le (by norm_num) ho, hs⟩

lemma shoe : Ev (ann (leg L t) ∈ Layer.shoe) := by
  filter_upwards [h.tag.shoe_inc h.ok h.chart.tame, h.band] with _ hy hb
  rw [hb.macroPoint]
  exact hy

lemma ready : Ev (Ready j B (leg L t) ∧ Ready j g (leg L t)) := by
  filter_upwards [h.tag.shoe_inc h.ok h.chart.tame, h.band, h.strip, h.bg.valid, h.solution.valid]
    with _ hy hb hs hv hv'
  exact ⟨hb.ready (hv _ hy) ((le_grade s le_rfl).trans (grade_le ..)), hb.ready (hv' _ hs) (le_grade _ le_rfl)⟩

omit [Sparse] in
lemma depth_pos : 0 < depth t₀ := by
  have he : 0.34 ≤ depth t₀ := ge_of_tendsto h.tag.near_depth h.overlap
  exact lt_of_lt_of_le (by norm_num) he

lemma legJet :
    NearJet j (leg L) (fun y => tx (y 0) ((depth y)⁻¹ • angle y)) t t₀ :=
  (h.tag.jet_u.prodMk ((h.tag.jet_x_inc h.ok h.depth_pos).smul h.tag.jet_angle)).post
    (contDiffAt_fst.tx contDiffAt_snd)

lemma annJet :
    NearJet j (ann ∘ leg L) (fun _ => 0) t t₀ := by
  have hr : NearJet j (ρ L) _ t t₀ := h.tag.jet_x_inc h.ok h.depth_pos
  have hr0 : NearJet j (fun _ => r0) _ t t₀ := .const near_r0 h.tag.near
  have hu := (hr0.mul hr).add ((NearJet.const near_m h.tag.near).mul h.tag.jet_u)
  have hw := (hu.prodMk (hr0.smul (hr.smul h.tag.jet_angle))).post
    (contDiffAt_fst.tx contDiffAt_snd)
  refine hw.congr ?_ (Eventually.of_forall fun _ => by simp [tx_zero_zero])
  filter_upwards [h.band] with _ hb
  filter_upwards [hb.eventually] with y hy
  rw [Function.comp_apply, ann, hy.leg_radius, leg_zero, leg, sp_tx]

lemma factorJet :
    NearJet j (fun y => Canvas.factor 1 (ann (leg L y))) (fun _ => 1) t t₀ := by
  have hr : NearJet j (ρ L) _ t t₀ := h.tag.jet_x_inc h.ok h.depth_pos
  refine (((NearJet.const near_r0 h.tag.near).mul hr).post
    Real.contDiff_cos.contDiffAt).congr ?_ (Eventually.of_forall fun _ => by simp)
  filter_upwards [h.band] with _ hb
  filter_upwards [hb.eventually] with y hy
  rw [hy.macroPoint, Canvas.factor, one_mul, ← radius, hy.radius_eq, ρ, mul_div_cancel₀ _ r0_pos.ne']

lemma physJet [Canvas.EmptyAPI] :
    NearJet j (phys L B) (fun _ => eta 4) t t₀ := by
  have hj : (j : ℕ∞ω) ≤ ∞ := (le_grade s le_rfl).trans (grade_le ..)
  have hb : NearJet j B Canvas.emptyMetric (ann (leg L t)) 0 := by
    refine .of_jnorm_sub h.annJet.near ?_ (Canvas.EmptyAPI.smooth.contDiffAt.of_le hj) ?_
    · filter_upwards [h.shoe, h.bg.valid] with _ hy hv using (hv _ hy).near_cd.self_of_nhds.of_le hj
    · apply near_zero_iff.mpr
      have ht := h.bg.empty _ h.shoe j
      change jnorm j (fun y => B y - Canvas.emptyMetric y) _ ≺ 1
      price [ht]
  have hf := h.factorJet.post (g := fun x => (x ^ 2)⁻¹)
    ((contDiffAt_id.pow 2).inv (by simp))
  refine (hf.smul (h.annJet.andThen hb)).congr (.of_forall .rfl) ?_
  exact Eventually.of_forall fun _ => by rw [Canvas.emptyMetric_zero]; simp

lemma input :
    JetAt P j eps (fun y => phys L g y - phys L B y) t ∧
    JetAt P j (eps^2) (fun y => bad g (leg L y) - bad B (leg L y)) t ∧
    jnorm (j-1) (discrepancy L.w B g) (leg L t) ≺ 1 := by
  have he : Ev (ann (leg L t) ∈ L.w.strip) := by
    filter_upwards [h.band, h.strip] with _ hb hs using hb.macroPoint.symm ▸ hs
  obtain ⟨hg, hb, hd⟩ := h.solution.estimates _ he (bounded_of_near h.tag.near_time)
  have hj : JetAt P j 1 (leg L) t := jet_of_near h.legJet
  refine ⟨hj.comp_left ⟨?_, hg⟩ (.const _), hj.comp_left ⟨?_, hb⟩ (.const _), hd⟩
  · filter_upwards [h.ready] with _ h using h.2.cd_phys.sub h.1.cd_phys
  · filter_upwards [h.ready] with _ h using h.2.cd_bad.sub h.1.cd_bad

lemma symm : Ev (∀ᶠ y in 𝓝 t, (diffInv L B g y).IsSymm) := by
  filter_upwards [h.ready, h.band] with _ h hb
  have c := (cd_leg (k := 0) (L := L) hb.pos).continuousAt
  filter_upwards [c.eventually h.1.symm, c.eventually h.2.symm] with y h₁ h₂ using h₂.inv.sub h₁.inv

omit [Sparse] in
lemma ellJet : JetAt P j 1 ell t :=
  jet_of_near (h.tag.jet_angle.post (contDiffAt_const.tx contDiffAt_id.neg))

omit [Sparse] in
lemma angleJet : JetAt P j 1 angle t := jet_of_near h.tag.jet_angle

omit [Sparse] in
lemma highJet (v : V 4) : JetAt P j (√eps)⁻¹ (high L v) t := by
  have hd : JetAt P j 1 (fun y => (depth y)⁻¹) t :=
    jet_of_near (h.tag.jet_depth.inv h.depth_pos.ne')
  have hu : JetAt P j 1 (fun y => L.first.vU (angle y)) t :=
    jet_of_near (h.tag.jet_angle.post L.first.cd_vU.contDiffAt)
  unfold high
  ajprice [hd, hu]

lemma lowJet (v : V 4) : JetAt P j (√eps) (low L v) t := by
  have hd : JetAt P j 1 (fun y => (drop L y)⁻¹) t := by
    have hr := h.depth_pos
    unfold drop
    simp only [pow_two]
    have hs := h.tag.jet_sin_inc (k := j) h.ok hr
    exact jet_of_near ((h.tag.jet_depth.mul (hs.mul hs)).inv (by positivity))
  have hu : JetAt P j 1 (fun y => L.first.vD (angle y)) t :=
    jet_of_near (h.tag.jet_angle.post L.first.cd_vD.contDiffAt)
  unfold low
  ajprice [hd, hu]

lemma bodyJet (v : V 4) : JetAt P j 1 (body L v) t := by
  have hd := h.depth_pos
  have hr : JetAt P j 1 (fun y => (r L y)⁻¹) t :=
    jet_of_near (((h.tag.jet_depth.mul (h.tag.jet_x_inc h.ok hd)).div
      (h.tag.jet_N_inc L) one_ne_zero).inv (by positivity))
  unfold body screen
  ajprice [hr, h.angleJet, h.lowJet v, eps_lt]

variable [Canvas.EmptyAPI]

lemma invJet : JetAt P j eps (diffInv L B g) t :=
  (Jump.of_right h.physJet h.input.1).inv_eta.diff

omit [Canvas.EmptyAPI] in
lemma double :
    JetAt P j ((√eps)^2 * eps) (fun y => bil (diffInv L B g y) (ell y) (ell y)) t := by
  have a : JetAt P j ((√eps)^2 * eps) (fun y =>
      ell y ⬝ᵥ tx 0 (bad g (leg L y) - bad B (leg L y))) t := by
    ajprice [h.input.2.1, h.ellJet, Ev.of_forall eps_pos]
  refine a.congr ?_
  filter_upwards [h.band] with _ hb
  filter_upwards [hb.eventually] with y hy
  rw [hy.bad_part, ell_ray hy.unit, mul_zero, zero_add]

lemma mixed (v : V 4) :
    JetAt P j (√eps * eps) (fun y => bil (diffInv L B g y) (body L v y) (ell y)) t := by
  have a : JetAt P j (√eps * eps) (fun y =>
      (diffInv L B g y *ᵥ ell y) 0 * low L v y +
      body L v y ⬝ᵥ tx 0 (bad g (leg L y) - bad B (leg L y))) t := by
    ajprice [h.invJet, h.ellJet, h.lowJet v, h.bodyJet v, h.input.2.1, eps_lt, Ev.of_forall eps_pos]
  refine a.congr ?_
  filter_upwards [h.band] with _ hb
  filter_upwards [hb.eventually] with y hy
  rw [hy.bad_part, body_ray _ hy.unit]

lemma metric :
    MetricJump L true j (L.inc.boost n g) (L.inc.boost n B) t t₀ := by
  let f : Hy Rep := L.inc.atTag (L.inc.boost n g)
  let b : Hy Rep := L.inc.atTag (L.inc.boost n B)
  have amp : JetAt P j eps (fun y => (f y)⁻¹ - (b y)⁻¹) t := by
    refine jet_of_bil (fun v w => ?_)
    have a := rank_one h.symm h.invJet (h.highJet v) (h.highJet w)
      (h.bodyJet v) (h.bodyJet w) h.double (h.mixed v) (h.mixed w)
    refine a.congr ?_
    filter_upwards [h.band] with _ hb
    filter_upwards [hb.eventually] with y hy using hy.inverse B g v w
  have hb : NearJet j b (fun _ => eta 4) t t₀ := h.chart.inc.metric.near h.tag
  have i := Jump.of_right (near_inverse hb) amp
  exact h.chart.inc.metric.metricJump h.tag
    (i.inv_eta.congr (double_inv i.left) (double_inv i.right) .rfl).diff

/-! ## Shear convergence -/

lemma shearJet : JetAt P j 1 (shearDiff L n B g) t := by
  have hj := h.metric
  have ha := Jump.std (fast := true) (cd_angle (k := j) h.tag.pos₀) h.tag.near
  have c : JetAt P j eps (fun y =>
      Law.Shear L (L.inc.boost n g) y - Law.Shear L (L.inc.boost n B) y) t :=
    ((ha.prodMk hj).post (cd_shear contDiffAt_fst contDiffAt_snd)).diff
  unfold shearDiff
  ajprice [c]

lemma errJet :
    JetAt P j (√eps) (fun y => shearDiff L n B g y - readWave L B g y) t := by
  have hL : JetAt P j 1 L.first.L t := jet_of_near ((L.first.cd_L h.tag.pos₀).nearJet h.tag.near)
  have hN : JetAt P j 1 L.inc.N t := jet_of_near (h.tag.jet_N_inc L)
  have c : JetAt P j (√eps) (fun y =>
      (-√eps * L.first.L y * (1 + L.inc.N y)) • shearDiff L n B g y) t := by
    ajprice [hL, hN, h.shearJet]
  refine c.congr ?_
  filter_upwards [h.band] with _ hb
  filter_upwards [hb.eventually] with y hy
  rw [hy.read]
  nth_rw 1 [← one_smul ℝ (shearDiff L n B g y)]
  rw [← sub_smul]
  congr 1
  change 1 - (1 + √eps * L.first.L y)^2 =
    -√eps * L.first.L y * (1 + (1 + √eps * L.first.L y))
  ring

omit [Canvas.EmptyAPI] [Sparse] in
lemma early_limit : t₀ 0 < L.w.hi (angle t₀) + L.w.gap :=
  (h.tag.high₀ h.ok h.upper).trans_lt (h.ok.high_gap (by norm_num))

omit [Canvas.EmptyAPI] in
lemma discNear (hj : 1 ≤ j) :
    NearJet (j-1) (fun y => discrepancy L.w B g (leg L y)) (fun _ => 0) t t₀ := by
  have hz := h.legJet.of_le (Nat.sub_le j 1)
  refine hz.andThen (NearJet.of_jnorm hz.near ?_ (near_zero_iff.mpr h.input.2.2))
  have he : ((j-1 : ℕ) : ℕ∞ω) + 1 ≤ j := by exact_mod_cast Nat.sub_add_cancel hj |>.le
  filter_upwards [h.band, h.ready, h.upper] with _ hb hr hu
  refine cd_discrepancy hr.1 hr.2 ?_ he
  rw [hb.leg_angle, leg_zero]
  exact (h.ok.window.news_cd _ hb.unit _ (hu.trans
    (h.ok.high_gap (by norm_num)).le)).of_le (by exact_mod_cast Nat.sub_le j 1)

omit [Canvas.EmptyAPI] in
lemma leadJet : NearJet j (lead L) depth t t₀ := by
  have hd : NearJet j depth depth t t₀ := h.tag.jet_depth
  unfold lead
  simp only [sq]
  refine ((hd.mul hd).mul (h.tag.jet_x_inc h.ok h.depth_pos)).congr (.of_forall .rfl) ?_
  filter_upwards [hd.cd₀.continuousAt.eventually_ne h.depth_pos.ne'] with _ hy
  rw [mul_assoc, mul_inv_cancel₀ hy, mul_one]

omit [Canvas.EmptyAPI] in
lemma readGerm (hj : 1 ≤ j) :
    Ev (∀ᶠ y in 𝓝 t, DifferentiableAt ℝ (readWave L B g) y ∧
      pd 0 (readWave L B g) y =
        lead L y • (discrepancy L.w B g (leg L y) + L.w.news (tx (y 0) (angle y)))) := by
  have hj' : (1 : ℕ∞ω) ≤ j := by exact_mod_cast hj
  filter_upwards [h.band, h.ready] with _ hb hr
  filter_upwards [hb.eventually, (cd_leg (k := 1) hb.pos).continuousAt.eventually
      (((cd_wave hr.1 hr.2).of_le hj').eventually (by simp))] with y hy hw
  refine ⟨((cd_lead hy.pos).differentiableAt one_ne_zero).smul
    ((hw.differentiableAt one_ne_zero).comp _ ((cd_leg hy.pos).differentiableAt one_ne_zero)), ?_⟩
  rw [pd_read hy.pos (hw.differentiableAt one_ne_zero), discrepancy, leg_zero, hy.leg_angle,
    sub_add_cancel]

lemma news (hj : 1 ≤ j) :
    NearJet (j-1) (pd 0 (shearDiff L n B g)) (Law.news L) t t₀ := by
  have he := Nat.sub_le j 1
  have hr : NearJet (j-1) (pd 0 (readWave L B g)) (Law.news L) t t₀ := by
    have hn := ((h.ok.window.news_cd _ h.tag.unit₀ _ h.early_limit.le).comp
      (f := fun x : V 4 => tx (x 0) (angle x)) t₀
      (cd_zero.contDiffAt.tx (cd_angle h.tag.pos₀))).nearJet h.tag.near
    refine ((h.leadJet.of_le he).smul ((h.discNear hj).add (hn.of_le he))).congr ?_ ?_
    · filter_upwards [h.readGerm hj] with _ hh
      exact hh.mono fun _ hy => hy.2.symm
    · exact Eventually.of_forall fun _ => by simp only [zero_add]; rfl
  refine near_of_diff hr ?_ tiny_r0
  have hy := ((h.errJet.mono sqrt_eps_le).of_le
    (.of_forall (Nat.sub_add_cancel hj).le)).pd 0
  refine hy.congr ?_
  filter_upwards [h.readGerm hj, h.shearJet.cd] with _ hh hd
  have hj' : (1 : ℕ∞ω) ≤ j := by exact_mod_cast hj
  filter_upwards [hh, (hd.of_le hj').eventually (by simp)] with y hy hs
  exact (pd_sub (hs.differentiableAt one_ne_zero) hy.1).symm

end Hit

/-! ## Flux at an origin -/

variable {L : Plan} {s : Bool} {j k : ℕ} {n : Hy Nav} {B g G : Hy Rep}
variable {t : Hy (V 4)} {t₀ : V 4}

omit [Sparse] in
lemma tracks_early (hx : Home L t t₀)
    (hG : Ev (L.inc.Exact (grade s k) G t))
    (he : Ev (G =ᶠ[𝓝 (L.inc.cast t)] B)) : L.Tracks s k B G t where
  sound := hG
  metric := by
    refine JetAt.zero.congr ?_
    filter_upwards [he, hx.site] with _ he hs
    filter_upwards [hs.continuous.eventually he] with y hy using sub_eq_zero.mpr hy
  curvature _ := by
    refine JetAt.zero.congr ?_
    filter_upwards [he, hx.site] with _ he hs
    filter_upwards [Law.div_congr hs he] with y hy using sub_eq_zero.mpr hy

variable [Canvas.EmptyAPI] [CurvatureAPI]

/-- Incident estimates and signal at a point of origin (leg annulus
or early agreement). -/
public theorem origin (hk : 2 ≤ k) (hj : k+2 ≤ j)
    (ho : L.Ok j) (hb : Ahead B)
    (hn : Surveyed L n B) (hg : LegEnd s j L.w B g)
    (ht : IncidentTag t t₀) (hu : Ev (t 0 ≤ L.high 85 (angle t)))
    (hG : Ev (L.inc.Exact (grade s k) G t))
    (horig : Ev (L.Origin n B g G t)) :
    L.Tracks s k (L.inc.boost n B) G t ∧ Law.Signal L k (L.inc.boost n B) G t t₀ := by
  have hx := ht.home ho
  rcases ev_or.mp horig with he | ha
  · obtain ⟨he, eq⟩ := ev_and.mp he
    have e : t₀ 0 < L.w.early :=
      (le_of_tendsto ht.near_time he).trans_lt (sub_lt_self _ zero_lt_one)
    exact ⟨tracks_early hx hG eq, Law.signal_of_early ho (by omega) hx e eq⟩
  obtain ⟨depth, ha⟩ := ev_and.mp ha
  obtain ⟨strip, eq⟩ := ev_and.mp ha
  have h : Hit L s j n B g t t₀ := ⟨ho, hb, hn, hg, ht, hu, depth, strip⟩
  have eq' : Ev (L.inc.atTag G =ᶠ[𝓝 t] L.inc.atTag (L.inc.boost n g)) := by
    filter_upwards [eq, hx.site] with _ he hs using he.comp_tendsto hs.continuous
  have m : MetricJump L true j G (L.inc.boost n B) t t₀ :=
    h.metric.congr (eq'.mono fun he => he.symm) (.of_forall .rfl) .rfl
  refine ⟨⟨hG, (m.of_le (by omega : k ≤ j)).diff, fun _ =>
    (m.divided hx hj h.depth_pos.ne').diff⟩, ?_⟩
  have hk' : 2 ≤ grade s k := le_grade s hk
  refine Law.signal_of_news ho (by omega) (m.of_le hj) hx
    (hG.mono fun hy => Sound.of_le hy hk')
    ((hn.inc.sound _ _ ht).mono fun hy => Sound.of_le hy (hk'.trans (grade_le ..)))
    h.depth_pos.ne' h.early_limit ?_
  refine ((h.news (by omega)).of_le (by omega : k+1 ≤ j-1)).congr ?_ .rfl
  filter_upwards [eq'] with _ he
  have same : shearDiff L n B g =ᶠ[𝓝 t]
      eps⁻¹ • (Law.Shear L G - Law.Shear L (L.inc.boost n B)) := by
    filter_upwards [he] with y hy
    unfold Boost.atTag at hy
    simp only [shearDiff, Pi.smul_apply, Pi.sub_apply, Law.Shear, hy]
  filter_upwards [same.eventuallyEq_nhds] with y hy
  exact (DFunLike.congr_fun hy.fderiv_eq (Pi.single 0 1)).trans (pd_const_smul _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pulse
