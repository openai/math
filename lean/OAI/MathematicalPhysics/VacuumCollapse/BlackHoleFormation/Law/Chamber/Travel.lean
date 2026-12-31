module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.ChamberKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourcePrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# One-slab comparison

First obtain differential inequalities and a sufficient condition for
causal travel paying a little more for exact directions.

Integrate the necessary inequalities via scalar tests. The first controls
the energy `depth + displacement^2` throughout the causal diamond by the
initial depth. The second then controls change of log-depth vs. price to
within square-root initial depth. A converse constructs exact-direction
signals at the same accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped SmoothBranching.RealArith

open Filter Set SmoothBranching.World SmoothBranching.Graph
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open SmoothBranching.ADS.Star (Core)

section Local

variable {ρ : ℝ} {c : Core} {K : ℝ} (m : Market ρ c) (b : (actual c).Control eCoords K)
  {p y v : V 4}

/-! ## Radial sampling -/

lemma deriv_middle {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ × F → ℝ} {x : E} {r : ℝ} {y : F}
    (hf : DifferentiableAt ℝ f (x, r, y)) :
    HasDerivAt (fun t => f (x, t, y)) (fderiv ℝ f (x, r, y) (0, 1, 0)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r x).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r y)))

lemma dist_place (q : ℝ × V 3) (r s : ℝ) :
    dist (place q r) (place q s) ≤ |r - s| := by
  rw [place, place, dist_tx, dist_self, max_eq_right dist_nonneg, dist_eq_norm,
    ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ((norm_le_rad _).trans_eq (rad_angle _))

section
variable [SpeedAPI]
include m

lemma speed_sample (hp : p ∈ pre c) :
    ∃ p' ∈ eCoords, p' 0 = p 0 ∧ dist p' p ≤ depth c p ∧
      (actual c).speed p = (actual c).alpha p' * depth c p := by
  -- Vary only the radial coordinate, keeping the slope fixed.
  let q := RadGraph.base p
  let lo := rad (sp p)
  let hi := c.h.r q
  let j := fderiv ℝ c.h.r q
  have hlo : rim ≤ lo := hp.1.2.1
  have hx : rad q.2 = 1 := rad_angle _
  have hn : q.2 ≠ 0 := rad_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hhi : hi < stop := m.horizon.upper hp.1.1 hx
  have hd : depth c p = hi - lo := depth_eq ..
  have hl : lo < hi := sub_pos.mp (hd ▸ depth_pos hp)
  have pos (r) (hr : r ∈ Icc lo hi) : 0 < r := (rim_pos.trans_le hlo).trans_le hr.1
  have mem (r) (hr : r ∈ Icc lo hi) : place q r ∈ eCoords := by
    refine ⟨hp.1.1, ?_⟩
    rw [mem_annulus, rad_place q (pos r hr)]
    exact ⟨hlo.trans hr.1, hr.2.trans hhi.le⟩
  let f r := speed c.ge (q, r, j)
  let f' r := -(actual c).alpha (place q r)
  have jet (r) (hr : r ∈ Icc lo hi) : (actual c).jet (place q r) = (q, r, j) := by
    rw [Stage.jet, base_place hx (pos r hr), rad_place q (pos r hr)]
    rfl
  have deriv (r) (hr : r ∈ Icc lo hi) : HasDerivAt f (f' r) r := by
    have hg := m.reg _ (mem r hr).1
    have hs := speed_cd (by decide) hn (pos r hr) hg.1 (sliced m (mem r hr)) j
    unfold f'
    rw [Stage.alpha, jet r hr, alpha, neg_neg]
    exact deriv_middle (hs.differentiableAt (by decide))
  have hzero : f hi = 0 := by
    have e : place q hi = c.h.proj p := place_pt _ hx
    have e' : (actual c).speed (place q hi) = 0 := by rw [e]; exact speed_proj m hp.1
    rw [Stage.speed, jet hi ⟨hl.le, le_rfl⟩] at e'
    exact e'
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope f f' hl
    (fun _ h => (deriv _ h).continuousAt.continuousWithinAt)
    (fun _ h => deriv _ (Ioo_subset_Icc_self h))
  refine ⟨_, mem r (Ioo_subset_Icc_self hr), rfl, ?_, ?_⟩
  · have hdist := dist_place q r lo
    have e : place q lo = p := place_base _
    rw [e, abs_of_pos (sub_pos.mpr hr.1)] at hdist
    exact hdist.trans ((sub_le_sub_right hr.2.le _).trans_eq hd.symm)
  · change f lo = _
    rw [hd]
    unfold f' at h
    rarith [(eq_div_iff (sub_pos.mpr hl).ne').mp h, hzero]

include b

lemma speed_bound (hp : p ∈ pre c) :
    (actual c).speed p ≤ K * depth c p := by
  obtain ⟨_, hp', _, _, he⟩ := speed_sample m hp
  rw [he]
  exact mul_le_mul_of_nonneg_right (le_of_abs_le (b.alpha_bd hp')) (depth_pos hp).le

lemma speed_error (hp : p ∈ pre c) (hy : y ∈ eCoords) (ht : y 0 = p 0) :
    |(actual c).speed p - (actual c).alpha y * depth c p| ≤
      (K * (depth c p + dist p y)) * depth c p := by
  obtain ⟨p', hp', ht', hd, he⟩ := speed_sample m hp
  rw [he, ← sub_mul, abs_mul, abs_of_pos (depth_pos hp)]
  apply mul_le_mul_of_nonneg_right _ (depth_pos hp).le
  refine (b.alpha_lip hp' hy (ht'.trans ht.symm)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((dist_triangle p' p y).trans (add_le_add_left hd _)) b.pos.le

end

/-! ## Necessary differential inequalities -/

lemma absorb {a d z K : ℝ} (hK : 0 < K)
    (h : a ^ 2 ≤ K * z) : 4 * d * a ≤ 4 * K * d ^ 2 + z := by
  rw [← mul_le_mul_iff_right₀ hK]
  rarith [h, sq_nonneg (2*K*d - a)]

section
variable [SpeedAPI]
include m b

lemma energy_ineq (hp : p ∈ pre c) (hy : y ∈ eCoords) (ht : y 0 = p 0)
    (hv : v 0 = 1) (hc : (Cone.ofSlice (c.ge p)).causal v) :
    fderiv ℝ (depth c) p v + 2 * ((p - y) ⬝ᵥ (v - (actual c).vel y)) ≤
      8 * K * (depth c p + rad (p - y) ^ 2) := by
  let d := rad (p - y)
  let w := (actual c).vel p
  let u := v - (actual c).vel y
  have hd : 0 ≤ d := rad_nonneg _
  have hr : dist p y ≤ d := (dist_eq_norm ..).trans_le (norm_le_rad _)
  have hl : ‖u‖ ≤ ‖v - w‖ + K * d := by
    rw [show ‖u‖ = dist v ((actual c).vel y) from (dist_eq_norm ..).symm, ← dist_eq_norm]
    refine (dist_triangle v w _).trans (add_le_add le_rfl ?_)
    exact (b.vel_lip hp.1 hy ht.symm).trans (mul_le_mul_of_nonneg_left hr b.pos.le)
  have hw : w 0 = 1 := (actual c).vel_time hp.1 (sliced m hp.1)
  have hf := (b.elliptic hp.1 (show (v - w) 0 = 0 by rw [Pi.sub_apply, hv, hw, sub_self])).1
  rarith [((causal_criterion m hp.1 hv).mp hc).trans (speed_bound m b hp),
    dotProduct_le (p - y) u, hd * rad_le_two (by decide) u,
    hd * hl, absorb (d := d) b.pos hf, b.pos * depth_pos hp]

lemma log_ineq (hp : p ∈ pre c) (hy : y ∈ eCoords) (ht : y 0 = p 0)
    (hv : v 0 = 1) (hc : (Cone.ofSlice (c.ge p)).causal v) :
    fderiv ℝ (depth c) p v / depth c p - (actual c).alpha y ≤
      K * (depth c p + dist p y) := by
  have hw : (v - (actual c).vel p) 0 = 0 := by
    rw [Pi.sub_apply, hv, Stage.vel_time _ hp.1 (sliced m hp.1), sub_self]
  have hf := nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (b.elliptic hp.1 hw).1) b.pos
  rw [sub_le_iff_le_add, div_le_iff₀ (depth_pos hp)]
  rarith [(causal_criterion m hp.1 hv).mp hc, hf,
    le_of_abs_le (speed_error m b hp hy ht)]

end

/-! ## A sufficient differential inequality -/

/-- A candidate tracking signal: same direction as generator `z` at time `t`,
given a prescription `Q` of small positive depth. -/
def pulse (c : Core) (z : V 3) (Q : ℝ → ℝ) (t : ℝ) : V 4 :=
  track c z t - Q t • ray (track c z t)

lemma pulse_time (c : Core) (z : V 3) (Q : ℝ → ℝ) (t : ℝ) : pulse c z Q t 0 = t := by
  simp only [pulse, ray, Pi.sub_apply, track_time, Pi.smul_apply, tx_zero, smul_zero, sub_zero]

variable {z : V 3} {Q : ℝ → ℝ} {t ε : ℝ}

include m b

lemma pulse_place (hz : rad z = 1) (ht : t ≤ 0) (hq : 0 < Q t) (hk : K * Q t ≤ 1) :
    pulse c z Q t ∈ pre c ∧ depth c (pulse c z Q t) = Q t ∧
      dirAt (pulse c z Q t) = c.h.flow (t, z) := by
  let r := c.h.r (t, c.h.flow (t, z))
  have room := b.room (track_mem m hz ht)
  have room' : 1 ≤ K * (r - rim) := by
    rw [Stage.margin, RadGraph.base, track_time, ← dirAt, dir_track m hz ht] at room
    exact room
  have lo : rim ≤ r - Q t :=
    le_sub_comm.mp ((mul_le_mul_iff_right₀ b.pos).mp (hk.trans room'))
  have pos := rim_pos.trans_le lo
  have hx := m.horizon.rad_flow ht hz
  have hi : r - Q t ≤ stop :=
    (sub_le_self _ hq.le).trans (m.horizon.upper ht hx).le
  have hs : sp (pulse c z Q t) = (r - Q t) • c.h.flow (t, z) := by
    rw [pulse, sp_sub, sp_smul, ray, sp_tx, dir_track m hz ht, sub_smul]
    exact congrArg (· - _) (c.h.sp_pt _)
  have ha : dirAt (pulse c z Q t) = c.h.flow (t, z) := by
    rw [dirAt, hs, angle_smul pos, angle_eq hx]
  have hr : rad (sp (pulse c z Q t)) = r - Q t := by
    rw [hs, rad_smul, hx, mul_one, abs_of_pos pos]
  have hd : depth c (pulse c z Q t) = Q t := by
    rw [depth_eq, hr, RadGraph.base, pulse_time, ← dirAt, ha]
    exact sub_sub_cancel _ _
  refine ⟨⟨⟨(pulse_time ..).trans_le ht, ?_⟩, neg_pos.mp (hq.trans_eq hd.symm)⟩, hd, ha⟩
  rw [mem_annulus, hr]; exact ⟨lo, hi⟩

/-- To emit with positive depth, sacrifice order `depth^2` in instantaneous
depth velocity. This covers both the radial Taylor error and the fee for
our order-depth deviation from the optimal velocity. -/
lemma sufficient [SpeedAPI]
    (hp : p ∈ pre c) (hy : y ∈ eCoords) (ht : y 0 = p 0) (hclose : dist p y ≤ depth c p)
    (hv : v 0 = 1) (hvclose : dist v ((actual c).vel y) ≤ 26 * K * depth c p)
    (hε : 1000 * K ^ 3 * depth c p ≤ ε)
    (hd : fderiv ℝ (depth c) p v = ((actual c).alpha y - ε) * depth c p) :
    (Cone.ofSlice (c.ge p)).causal v := by
  rw [causal_criterion m hp.1 hv, hd]
  let w := (actual c).vel p
  have hw : (v - w) 0 = 0 := by
    rw [Pi.sub_apply, hv, show w 0 = 1 from (actual c).vel_time hp.1 (sliced m hp.1), sub_self]
  have hw' : ‖v - w‖ ≤ 27 * K * depth c p := by
    have ht' := dist_triangle v ((actual c).vel y) w
    rw [dist_comm ((actual c).vel y)] at ht'
    rw [← dist_eq_norm]
    rarith [ht', hvclose, b.vel_lip hp.1 hy ht.symm, b.pos * hclose]
  have hf := (b.elliptic hp.1 hw).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' 2) b.pos.le)
  have hk : K ≤ K ^ 3 := by rarith [b.pos * one_le_pow₀ (n := 2) b.one]
  have hq := depth_pos hp
  rarith [hf, (abs_le.mp (speed_error m b hp hy ht)).1,
    b.pos * hclose * hq, hk * hq * hq, pow_pos b.pos 3 * hq * hq, hε * hq]

lemma pulse_vel [SpeedAPI] (hz : rad z = 1) (ht : t ≤ 0) (hq : 0 < Q t)
    (hε : ε ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivAt Q (((actual c).alpha (track c z t) - ε) * Q t) t) :
    ∃ v, HasDerivAt (pulse c z Q) v t ∧ dist v ((actual c).vel (track c z t)) ≤ 26*K*Q t := by
  let y := track c z t
  let w := (actual c).vel y
  let a := ((actual c).alpha y - ε) * Q t
  let r' := fderiv ℝ ray y w
  let loss := Q t • r' + a • ray y
  have hy : y ∈ eCoords := track_mem m hz ht
  have dy : HasDerivAt (track c z) w t := by
    have d := ((cd_track m hz ht).differentiableAt one_ne_zero).hasDerivAt
    rw [(speed_track m hz ht).2] at d
    exact d
  have dr := (diff_ray hy).hasFDerivAt.comp_hasDerivAt t dy
  refine ⟨w - loss, dy.sub (hd.smul dr), ?_⟩
  change dist (w - loss) w ≤ _
  rw [dist_comm, dist_eq_norm, sub_sub_cancel]
  have hr : ‖Q t • r'‖ ≤ Q t * (24 * K) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    refine mul_le_mul_of_nonneg_left (((fderiv ℝ ray y).le_opNorm w).trans ?_) hq.le
    exact mul_le_mul (fderiv_ray hy) (b.vel_bd hy) (norm_nonneg w) (by rarith)
  have ha : ‖a • ray y‖ ≤ 2 * K * Q t := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (norm_ray _)).trans ?_
    unfold a
    rw [abs_mul, abs_of_pos hq]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ?_) hq.le
    have hx := abs_le.mp (b.alpha_bd hy)
    constructor <;> rarith [hx, hε.1, hε.2, b.one]
  refine (norm_add_le _ _).trans ?_
  rarith [hr, ha]

lemma pulse_causal_vel [SpeedAPI] (hz : rad z = 1) (ht : t ≤ 0)
    (hq : 0 < Q t) (hs : 1000 * K ^ 3 * Q t ≤ ε)
    (hε : ε ∈ Icc (0 : ℝ) 1)
    (hd : HasDerivAt Q (((actual c).alpha (track c z t) - ε) * Q t) t)
    (hp : pulse c z Q t ∈ pre c)
    {S : Set ℝ} (htS : t ∈ S) (hu : UniqueDiffOn ℝ S)
    (he : ∀ s ∈ S, depth c (pulse c z Q s) = Q s) :
    ∃ v, HasDerivAt (pulse c z Q) v t ∧ (Cone.ofSlice (c.ge (pulse c z Q t))).causal v := by
  obtain ⟨v, dv, hv⟩ := pulse_vel m b hz ht hq hε hd
  have hy := track_mem m hz ht
  have hv0 : v 0 = 1 :=
    let f : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    (f.hasFDerivAt.comp_hasDerivAt t dv).unique ((hasDerivAt_id t).congr_of_eventuallyEq
      (Eventually.of_forall (pulse_time c z Q)))
  refine ⟨v, dv, sufficient (ε := ε) m b hp hy (pulse_time ..).symm ?_ hv0 ?_ ?_ ?_⟩
  · rw [he t htS, pulse, dist_comm, dist_eq_norm, sub_sub_cancel,
      norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    exact mul_le_of_le_one_right hq.le (norm_ray _)
  · rw [he t htS]; exact hv
  · rw [he t htS]; exact hs
  · have hq' := (cd_depth m hp.1).differentiableAt one_ne_zero
    have dd := hq'.hasFDerivAt.comp_hasDerivAt t dv
    rw [he t htS]
    exact (hu t htS).eq_deriv S dd.hasDerivWithinAt
      (hd.hasDerivWithinAt.congr he (he t htS))

end Local

/-! ## Causal comparison principle -/

open Real (exp log)

public abbrev sends (c : Core) := (Lor.ofSlice c.ge).Causal (pre c)

variable {ρ : ℝ} {c : Core} (m : Market ρ c) {p q : V 4}

include m in
lemma diamond (hpq : sends c p q) (f : V 4 → ℝ)
    (hc : ∀ x ∈ pre c, ContDiffAt ℝ 1 f x)
    (hd : ∀ (γ : ℝ → V 4) (v : V 4), sends c p (γ 0) → sends c (γ 0) q →
      HasDerivAt γ v 0 → HasDerivAt (fun t => γ t 0) 1 0 →
      v 0 = 1 → (Cone.ofSlice (c.ge (γ 0))).causal v →
      ∃ a ≤ (0 : ℝ), HasDerivAt (fun t => f (γ t)) a 0) :
    f q ≤ f p := by
  suffices h : ∀ x, sends c p x → sends c x q →
      (Lor.ofSlice c.ge).WTimeAt (-f) x by
    obtain ⟨_, hu, hm, rfl, rfl⟩ := hpq
    exact neg_le_neg_iff.mp (hu.test_le (-f) zero_le_one Subset.rfl fun _ ht =>
      h _ (hu.causal_of_le hm ht.1 (Icc_subset_Icc le_rfl ht.2))
        (hu.causal_of_le hm ht.2 (Icc_subset_Icc ht.1 le_rfl)))
  intro x ha hb
  have hx := hc x hb.left_mem
  have hs := sliced m hb.left_mem.1
  have hdf := (hx.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hx.neg, ?_⟩
  intro v hv
  rw [jac_mulVec]
  change 0 ≤ fderiv ℝ (-f) x v
  rw [fderiv_neg, neg_apply, neg_nonneg]
  rcases eq_or_ne v 0 with rfl | hn
  · rw [map_zero]
  have hv0 := hs.causal_pos hv hn
  let w := (v 0)⁻¹ • v
  have hw : w 0 = 1 := inv_mul_cancel₀ hv0.ne'
  let γ := fun t : ℝ => x + t • w
  have he : γ 0 = x := by unfold γ; rw [zero_smul, add_zero]
  have dg : HasDerivAt γ w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have dt : HasDerivAt (fun t => γ t 0) 1 0 := by
    rw [← hw]
    exact (ContinuousLinearMap.proj (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt _ dg
  obtain ⟨a, ha', h⟩ := hd γ w (by rw [he]; exact ha) (by rw [he]; exact hb)
    dg dt hw (by rw [he]; exact Cone.causal.smul hv (inv_pos.mpr hv0).le)
  have hf : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by rw [he]; exact hdf
  have hw' := ((hf.comp_hasDerivAt _ dg).unique h).trans_le ha'
  unfold w at hw'
  rw [map_smul, smul_eq_mul] at hw'
  exact nonpos_of_mul_nonpos_right hw' (inv_pos.mpr hv0)

lemma cd_time : ContDiffAt ℝ 1 (fun p : V 4 => p 0) p :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff.contDiffAt

include m in
lemma time_le (hpq : sends c p q) : p 0 ≤ q 0 := by
  refine neg_le_neg_iff.mp (diamond m hpq (fun x => -x 0) (fun _ _ => cd_time.neg) ?_)
  exact fun _ _ _ _ _ dt _ _ => ⟨-1, by rarith, dt.neg⟩

public lemma cross_time (hpq : sends c p q) {t : ℝ} (ha : p 0 ≤ t) (hb : t ≤ q 0) :
    ∃ r : V 4, sends c p r ∧ r 0 = t ∧ sends c r q := by
  obtain ⟨γ, hu, hm, rfl, rfl⟩ := hpq
  have hc : ContinuousOn (fun s => γ s 0) (Icc 0 1) :=
    (continuous_apply (0 : Fin 4)).comp_continuousOn hu.continuousOn
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le_one hc ⟨ha, hb⟩
  exact ⟨_, hu.causal_of_le hm hs.1 (Icc_subset_Icc le_rfl hs.2), he,
    hu.causal_of_le hm hs.2 (Icc_subset_Icc hs.1 le_rfl)⟩

/-! ## The energy test and the log test -/

def energy (c : Core) (z : V 3) (x : V 4) : ℝ :=
  depth c x + rad (x - track c z (x 0)) ^ 2

variable [SpeedAPI] {K : ℝ} (b : (actual c).Control eCoords K) {z : V 3}
include m b

lemma energy_bound (hpq : sends c p q) (hz : rad z = 1) :
    energy c z q ≤ exp (8*K*(q 0-p 0)) * energy c z p := by
  -- Freeze the integrating factor at `q`.
  have endval : exp (8*K*(q 0-q 0)) = 1 := by rw [sub_self, mul_zero, Real.exp_zero]
  conv_lhs => rw [← one_mul (energy c z q), ← endval]
  refine diamond m hpq (fun x => exp (8*K*(q 0-x 0)) * energy c z x) ?_ ?_
  · intro x hx
    refine (contDiffAt_const.mul (contDiffAt_const.sub cd_time)).exp.mul ?_
    refine (cd_depth m hx.1).add (contDiff_sq_rad.contDiffAt.comp x ?_)
    exact contDiffAt_id.sub ((cd_track m hz hx.1.1).comp (f := fun p => p 0) x cd_time)
  intro γ v _ hc dg dt hv causal
  have hx := hc.left_mem
  have dy := ((cd_track m hz hx.1.1).differentiableAt one_ne_zero).hasDerivAt
  rw [(speed_track m hz hx.1.1).2] at dy
  have ds := dy.scomp (h := fun t => γ t 0) _ dt
  rw [one_smul] at ds
  have dd := ((contDiff_sq_rad.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _
    (dg.sub ds))
  rw [fderiv_sq_rad] at dd
  have de := (((cd_depth m hx.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
    dg).add dd
  have hm := ((dt.const_sub (q 0)).const_mul (8*K)).exp
  refine ⟨_, ?_, hm.mul de⟩
  have h := energy_ineq m b hx (track_mem m hz hx.1.1) rfl hv causal
  dsimp only [energy, Pi.sub_apply, Function.comp_apply]
  rarith [Real.exp_pos (8*K*(q 0-γ 0 0)) * h]

def drift (K D : ℝ) := √(10 * exp (8*K*D))

omit m b [SpeedAPI] in
lemma drift_pos (K D : ℝ) : 0 < drift K D :=
  Real.sqrt_pos.mpr (mul_pos (by rarith) (Real.exp_pos _))

lemma displacement {D : ℝ} (hpq : sends c p q) (hz : rad z = 1)
    (ha : dirAt p = c.h.flow (p 0, z)) (hD : q 0 - p 0 ≤ D) :
    depth c q + dist q (track c z (q 0)) ≤ drift K D * √(depth c p) := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hinit : energy c z p ≤ 5 * depth c p := by
    have h := rad_le_two (by decide) (p - track c z (p 0))
    rw [← dist_eq_norm] at h
    have hs := h.trans (mul_le_mul_of_nonneg_left (dist_track_le hp ha) (by rarith))
    rw [energy]
    rarith [pow_le_pow_left₀ (rad_nonneg _) hs 2, depth_pos hp * depth_le_one m hp]
  have he : energy c z q ≤ exp (8*K*D) * (5 * depth c p) := by
    have hex : exp (8*K*(q 0-p 0)) ≤ exp (8*K*D) :=
      Real.exp_le_exp.mpr (by rarith [b.pos * hD])
    exact ((energy_bound m b hpq hz).trans
      (mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_right hex (by rarith [depth_pos hp]))
  rw [drift, ← Real.sqrt_mul (by rarith [Real.exp_pos (8*K*D)]), dist_eq_norm]
  refine (add_le_add le_rfl (norm_le_rad _)).trans (Real.le_sqrt_of_sq_le ?_)
  unfold energy at he
  rarith [he, depth_pos hq * depth_le_one m hq,
    sq_nonneg (depth c q - rad (q - track c z (q 0)))]

omit b in
lemma tab_cd {t : ℝ} (ht : t ≤ 0) (hz : rad z = 1) :
    ContDiffAt ℝ 1 (tab c z) t :=
  m.price_time_cd le_rfl ht hz

omit b in
lemma tab_deriv {t : ℝ} (ht : t ≤ 0) (hz : rad z = 1) :
    HasDerivAt (tab c z) ((actual c).alpha (track c z t)) t := by
  rw [alpha_track m hz ht]
  exact m.price_deriv_zero ht hz

lemma sharp {D : ℝ} (hpq : sends c p q) (hz : rad z = 1)
    (ha : dirAt p = c.h.flow (p 0, z)) (hD : q 0 - p 0 ≤ D) :
    log (depth c q) - tab c z (q 0) ≤
      log (depth c p) - tab c z (p 0) + (D*K*drift K D) * √(depth c p) := by
  let err := K * (drift K D * √(depth c p))
  suffices h : log (depth c q) - tab c z (q 0) - err * q 0 ≤
      log (depth c p) - tab c z (p 0) - err * p 0 by
    have hn : 0 ≤ err := mul_nonneg b.pos.le
      (mul_nonneg (drift_pos _ _).le (Real.sqrt_nonneg _))
    unfold err at hn h
    rarith [h, hn * hD]
  refine diamond m hpq (fun x => log (depth c x) - tab c z (x 0) - err * x 0) ?_ ?_
  · intro x hx
    exact (((cd_depth m hx.1).log (depth_pos hx).ne').sub
      ((tab_cd m hx.1.1 hz).comp (f := fun x => x 0) x cd_time)).sub
      (contDiffAt_const.mul cd_time)
  intro γ v hl hr dg dt hv causal
  have hx := hr.left_mem
  have hd := ((cd_depth m hx.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ dg
  have da := (tab_deriv m hx.1.1 hz).scomp (h := fun t => γ t 0) _ dt
  rw [one_smul] at da
  refine ⟨_, ?_, ((hd.log (depth_pos hx).ne').sub da).sub (dt.const_mul err)⟩
  rw [mul_one, sub_nonpos]
  refine (log_ineq m b hx (track_mem m hz hx.1.1) rfl hv causal).trans ?_
  exact mul_le_mul_of_nonneg_left
    (displacement m b hl hz ha ((sub_le_sub_right (time_le m hr) _).trans hD)) b.pos.le

/-! ## Bounded-step comparison -/

omit m b in
/-- Clause order: price size bound; necessary condition for a signal;
there is room at every label; approximate converse by exact-angle emission. -/
public structure Steps (c : Core) (D C δ : ℝ) : Prop where
  swing {z : V 3} (hz : rad z = 1) {t u : ℝ} (le : t ≤ u) (hu : u ≤ 0)
      (span : u - t ≤ D) : |tab c z u - tab c z t| ≤ C
  need {p q : V 4} {z : V 3} (sig : sends c p q) (span : q 0 - p 0 ≤ D)
      (hz : rad z = 1) (start : dirAt p = c.h.flow (p 0, z)) :
    dist (dirAt q) (c.h.flow (q 0, z)) ≤ C * √(depth c p) ∧
    log (depth c q) - tab c z (q 0) ≤
      log (depth c p) - tab c z (p 0) + C * √(depth c p)
  room {z : V 3} (hz : rad z = 1) {t : ℝ} (ht : t ≤ 0) {s : ℝ} (hs : s ∈ Ioc 0 δ) :
    ∃ p ∈ pre c, p 0 = t ∧ dirAt p = c.h.flow (t, z) ∧ depth c p = s
  launch {p : V 4} (hp : p ∈ pre c) (small : depth c p ≤ δ) {z : V 3}
      (hz : rad z = 1) (start : dirAt p = c.h.flow (p 0, z))
      {t : ℝ} (after : p 0 < t) (ht : t ≤ 0) (span : t - p 0 ≤ D) :
    ∃ q, sends c p q ∧ q 0 = t ∧ dirAt q = c.h.flow (t, z) ∧
      log (depth c p) - tab c z (p 0) ≤ log (depth c q) - tab c z t + C * √(depth c p)

lemma tab_swing {t u D : ℝ} (hz : rad z = 1) (h : t ≤ u) (hu : u ≤ 0)
    (hD : u - t ≤ D) : |tab c z u - tab c z t| ≤ K*D := by
  have hnorm : ‖tab c z u - tab c z t‖ ≤ K * ‖u-t‖ :=
    (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun x => (actual c).alpha (track c z x))
      (fun _ hx => (tab_deriv m hx hz).hasDerivWithinAt)
      (fun _ hx => b.alpha_bd (track_mem m hz hx)) (h.trans hu) hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hD b.pos.le)

omit m b [SpeedAPI] in
lemma pulse_start (start : dirAt p = c.h.flow (p 0, z))
    (Q : ℝ → ℝ) (hQ : Q (p 0) = depth c p)
    (ang : dirAt (track c z (p 0)) = c.h.flow (p 0, z)) :
    pulse c z Q (p 0) = p := by
  rw [pulse, ray, ang, ← start, hQ, ← proj_eq_track start, depth, neg_smul, sub_neg_eq_add,
    dirAt, ← c.h.sub_proj, add_sub_cancel]

lemma fire [Lor.PathTheory] {D C : ℝ} (hc : D ≤ C)
    (hp : p ∈ pre c) (hz : rad z = 1) (ha : dirAt p = c.h.flow (p 0,z))
    {t : ℝ} (hlt : p 0 < t) (ht : t ≤ 0) (hd : t - p 0 ≤ D)
    (small : (1000*K^3*exp (K*D)) * √(depth c p) ≤ 1) :
    ∃ q, sends c p q ∧ q 0 = t ∧ dirAt q = c.h.flow (t, z) ∧
      log (depth c p) - tab c z (p 0) ≤ log (depth c q) - tab c z t + C * √(depth c p) := by
  let ε := √(depth c p)
  have hε : ε ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (depth_le_one m hp)⟩
  let P u := log (depth c p) + (tab c z u - tab c z (p 0)) - ε * (u - p 0)
  let Q u := exp (P u)
  have hpos (u) : 0 < Q u := Real.exp_pos _
  let I := Icc (p 0) t
  have cheap (u) (hu : u ∈ I) : 1000*K^3*Q u ≤ ε := by
    have ub : Q u ≤ depth c p * exp (K*D) := by
      have ds := (sub_le_sub_right hu.2 (p 0)).trans hd
      have e : depth c p * exp (K*D) = exp (log (depth c p) + K*D) := by
        rw [Real.exp_add, Real.exp_log (depth_pos hp)]
      unfold Q P
      rw [e, Real.exp_le_exp]
      rarith [le_of_abs_le (tab_swing m b hz hu.1 (hu.2.trans ht) ds), hε.1 * hu.1]
    have es : ε ^ 2 = depth c p := Real.sq_sqrt (depth_pos hp).le
    rarith [pow_pos b.pos 3 * ub, small * hε.1, es * (K^3 * exp (K*D))]
  have cheap' (u) (hu : u ∈ I) : K*Q u ≤ 1 := by
    have hk : K ≤ 1000 * K^3 := by
      rarith [b.pos, b.pos * one_le_pow₀ (n := 2) b.one]
    rarith [cheap u hu, hk * hpos u, hε.2]
  have placed (u) (hu : u ∈ I) :=
    pulse_place m b hz (hu.2.trans ht) (Q := Q) (hpos u) (cheap' u hu)
  let γ := pulse c z Q
  have causal (u) (hu : u ∈ I) :
      ∃ v, HasDerivAt γ v u ∧ (Cone.ofSlice (c.ge (γ u))).causal v := by
    refine pulse_causal_vel m b hz (hu.2.trans ht) (hpos u) (cheap u hu) hε ?_
      (placed u hu).1 hu (uniqueDiffOn_Icc hlt) (fun s hs => (placed s hs).2.1)
    have dp : HasDerivAt P ((actual c).alpha (track c z u) - ε) u := by
      have de : HasDerivAt (fun v => ε * (v-p 0)) ε u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).sub_const (p 0)).const_mul ε
      exact (((tab_deriv m (hu.2.trans ht) hz).sub_const _).const_add _).sub de
    rw [mul_comm]
    exact dp.exp
  have hstart : γ (p 0) = p := by
    refine pulse_start ha Q ?_ (dir_track m hz hp.1.1)
    unfold Q P
    rw [sub_self, sub_self, mul_zero, sub_zero, add_zero, Real.exp_log (depth_pos hp)]
  have sig : sends c (γ (p 0)) (γ t) := by
    apply Lor.Causal.of_deriv hlt.le _ (fun u hu => (placed u hu).1)
    · intro u hu
      obtain ⟨v, dv, hv⟩ := causal u hu
      rw [dv.deriv]; exact hv
    · intro u hu
      obtain ⟨_, dv, _⟩ := causal u hu
      exact dv.differentiableAt
  rw [hstart] at sig
  obtain ⟨_, he, hang⟩ := placed t ⟨hlt.le, le_rfl⟩
  refine ⟨pulse c z Q t, sig, pulse_time .., hang, ?_⟩
  rw [he]
  unfold Q
  rw [Real.log_exp]
  unfold P
  rarith [hε.1 * (hd.trans hc)]

public lemma steps [Lor.PathTheory] {D : ℝ} (hD : 0 < D) :
    ∃ C > 0, ∃ δ > 0, Steps c D C δ := by
  let C := max (max D (K*D)) (max (24*drift K D) (D*K*drift K D))
  obtain ⟨⟨hc, hc₁⟩, hc₂, hc₃⟩ : (D ≤ C ∧ K*D ≤ C) ∧ 24*drift K D ≤ C ∧ D*K*drift K D ≤ C := by
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  let A := 1000*K^3*exp (K*D)
  have ha : 0 < A := mul_pos (mul_pos (by rarith) (pow_pos b.pos _)) (Real.exp_pos _)
  let δ := min (1/K) ((1/A)^2)
  have hd : 0 < δ :=
    lt_min (one_div_pos.mpr b.pos) (pow_pos (one_div_pos.mpr ha) 2)
  refine ⟨C, hD.trans_le hc, δ, hd, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz t u h hu span
    exact (tab_swing m b hz h hu span).trans hc₁
  · intro p q z sig span hz start
    have hx := sig.right_mem
    constructor
    · rw [← dir_track m hz hx.1.1]
      refine (dist_dirAt (track_mem m hz hx.1.1) _).trans ?_
      rarith [depth_pos hx, displacement m b sig hz start span, hc₂ * Real.sqrt_nonneg (depth c p)]
    · exact (sharp m b sig hz start span).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc₃ (Real.sqrt_nonneg _)))
  · intro z hz t ht s hs
    have hk := (le_div_iff₀' b.pos).mp (hs.2.trans (min_le_left _ _))
    obtain ⟨hp, he, hang⟩ := pulse_place m b hz ht (Q := fun _ => s) hs.1 hk
    exact ⟨_, hp, pulse_time .., hang, he⟩
  · intro p hp small z hz start t after ht span
    refine fire m b hc hp hz start after ht span ?_
    refine (le_div_iff₀' ha).mp (Real.sqrt_le_iff.mpr ?_)
    exact ⟨(one_div_pos.mpr ha).le, small.trans (min_le_right _ _)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber
