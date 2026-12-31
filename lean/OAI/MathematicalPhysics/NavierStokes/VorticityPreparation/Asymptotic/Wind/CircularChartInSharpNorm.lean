module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Periodic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The circular chart in the sharp norm

Properties of the globally clipped `ring` and its two translates (`room`).
In particular, on the rim (the intended label domain):

* determinant and transverse metric,
* identification modulo deck shifts,
* local isometry and coverage, and
* a quantitative lifting property (`ring_close`).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind
variable [Scale]
open Set Filter
open scoped FastCol

/-! ## Clipping -/

/-- Smooth clip, with threshold the square of a fixed number. -/
private def clip (a x : 𝓡) := x * cstep (a - x ^ 2)

private theorem clip_regular (a : 𝓡) : Regular (clip a) := by unfold clip; fun_prop

private theorem clip_zero {a x : 𝓡} (h : a ≤ x ^ 2) : clip a x = 0 := by
  rw [clip, cstep_zero_of_nonpos (sub_nonpos.mpr h), mul_zero]

private theorem clip_eq {a x : 𝓡} (h : x ^ 2 < a - 1) :
    clip a =ᶠ[nhds x] fun y => y := by
  filter_upwards [(continuousAt_id.pow 2) (gt_mem_nhds h)] with y hy
  rw [clip, cstep_one_of_one_le (le_sub_comm.mp (show y ^ 2 ≤ a - 1 from hy.le)), mul_one]

private theorem clip_jet {a : 𝓡} (ha : ‖a‖ ≤ 1) (x) :
    JetBound {v | ‖v‖ ≤ 1} (clip a) x 1 := by
  rcases le_or_gt (x ^ 2) a with h | h
  · have hx : ‖x‖ ≤ 1 := le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one (by
      rw [← norm_pow, one_pow]; exact (norm_mono (sq_nonneg _) h).trans ha)
    have ji : JetBound {v | ‖v‖ ≤ 1} (fun y => y) x 1 := JetBound.id hx (fun _ => id)
    have js := (JetBound.const_of ha).sub_same ((ji.pow 2).mono (by simp))
    exact ji.mul_one_left (js.toOffset.feed (cjet_cstep _))
  apply (JetBound.const_of (by simp : ‖(0 : 𝓡)‖ ≤ 1)).congr
  filter_upwards [(continuousAt_id.pow 2) (lt_mem_nhds h)] with y hy
  exact clip_zero hy.le

private theorem clip_bound (x : 𝓡) : |clip 9 x| ≤ 3 := by
  rcases le_or_gt 9 (x ^ 2) with h | h
  · rw [clip_zero h]; norm_num
  rw [clip, abs_mul, abs_of_nonneg (cstep_nonneg _)]
  exact (mul_le_of_le_one_right (abs_nonneg x) (cstep_le_one _)).trans <|
    le_of_pow_le_pow_left₀ (n := 2) (by decide) (by norm_num) (by
      rw [sq_abs]; norm_num; exact h.le)

private def base (x : 𝓡) := 1 + clip 9 x / cpi

private theorem base_jet (x) : JetBound {v | ‖v‖ ≤ 1} base x 1 := by
  unfold base
  apply ((JetBound.const 1).add ((clip_jet (by simp : ‖(9 : 𝓡)‖ ≤ 1) x).div
    (JetBound.const cpi) cpi_ne_zero le_rfl)).mono
  simp [norm_cpi]

private theorem base_good (x) : 0 < base x ∧ ‖base x‖ = 1 := by
  have hr : (0 : ℝ) < 1 + (-3) / Real.pi := by
    rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hp := fixed_lt.mpr hr
  rw [fixed_zero] at hp
  have hl : fixed (1 + (-3) / Real.pi) ≤ base x := by
    simpa [base, cpi, fixed_add, fixed_div, fixed_neg, show fixed (3 : ℝ) = 3 from fixed_natCast 3]
      using add_le_add_right ((div_le_div_iff_of_pos_right cpi_pos).mpr
        (abs_le.mp (clip_bound x)).1) 1
  exact ⟨hp.trans_le hl, le_antisymm (base_jet x).norm
    ((norm_fixed hr.ne').ge.trans (norm_mono hp.le hl))⟩

private def radius (x : 𝓡) := csqrt (base x)

private theorem radius_jet (x) : JetBound {v | ‖v‖ ≤ 1} radius x 1 := by
  obtain ⟨hp, hn⟩ := base_good x
  apply ((base_jet x).csqrt hp hn.ge).mono
  simp [norm_csqrt hp.le, hn]

private theorem radius_regular : Regular radius := by
  unfold radius
  apply RegularOn.csqrt _ (fun x _ => (base_good x).1)
  exact (RegularOn.const _).add ((clip_regular _).div (RegularOn.const _) fun _ _ => cpi_ne_zero)

/-! ## Global bounds -/

private theorem ring_def :
    ring = fun p => ![radius (p 1) * ccos (2 * cpi * p 2),
                      radius (p 1) * csin (2 * cpi * p 2), clip 100 (p 0)] := rfl

theorem ring_regular : Regular ring := by
  rw [ring_def]
  have hr := radius_regular
  have hc := clip_regular 100
  apply RegularOn.pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem ring_jet (p : AsymptoticVector3) :
    JetBound {v | ‖v‖ ≤ 1} ring p 1 := by
  have proj (i) : CJetOffset {v | ‖v‖ ≤ 1} (· i) p 1 :=
    (CJetOffset.id_box p zero_le_one).offset.apply i
  have angle : CJetOffset {v | ‖v‖ ≤ 1} _ p 1 :=
    ((proj 2).const_mul (2 * cpi)).mono (by simp [norm_cpi])
  have rad := (proj 1).feed (radius_jet _)
  rw [ring_def]
  apply JetBound.pi zero_le_one
  intro i
  fin_cases i
  · exact rad.mul_one_left (angle.feed (cjet_ccos _))
  · exact rad.mul_one_left (angle.feed (cjet_csin _))
  · exact (proj 0).feed (clip_jet (by simp) _)

/-! ## Away from the clipping thresholds -/

private theorem radius_sq (x) : radius x * radius x = base x := by
  rw [← sq]; exact sq_csqrt (base_good x).1.le

private theorem radius_pos (x) : 0 < radius x := csqrt_pos.mpr (base_good x).1

private theorem cd_clip {a x : 𝓡} (h : x ^ 2 < a - 1)
    (v) : HasRegularDerivAlongAt x v (clip a) v := by
  refine ⟨(clip_regular a).regAt univ_mem, ?_⟩
  rw [dirDerivWithin_congr_near (clip_eq h)]
  exact HasRegularDerivAlongAt.id.eqn

/-- The choice of squared radius makes the area density constant. -/
private theorem radial {x : 𝓡} (h : x ^ 2 < 9 - 1) (v) :
    2 * cpi * radius x * dirDerivWithin univ v radius x = v := by
  have r := (radius_regular.regAt (x := x) univ_mem).cdat v
  have e := (r.mul r).eqn.symm
  rw [show (fun y => radius y * radius y) = fun y => 1 + clip 9 y / cpi from funext radius_sq,
    ((HasRegularDerivAlongAt.const 1).add ((cd_clip h v).div_const cpi)).eqn] at e
  calc
    _ = cpi * (dirDerivWithin univ v radius x * radius x +
      radius x * dirDerivWithin univ v radius x) := by ring
    _ = _ := by rw [e, zero_add, mul_div_cancel₀ _ cpi_ne_zero]

variable {p q : AsymptoticVector3}

/-- A little larger than the rim: enough slack for a residual ball. -/
private structure Clear (p : AsymptoticVector3) : Prop where
  height : p 0 ^ 2 < 100 - 1
  radial : p 1 ^ 2 < 9 - 1

private theorem tenth {x : 𝓡} (h : ‖x‖ < 1) : |x| ≤ 1 / 10 :=
  (col_abs_lt (by norm_num) (by simpa)).le

private theorem clear_near (hp : p ∈ rim) (hd : ‖q - p‖ < 1) : Clear q := by
  have bound (i) {a b} (hx : |p i| ≤ b) (hb : (1 / 10 + b) ^ 2 < a - 1) :
      q i ^ 2 < a - 1 := by
    have h : |q i| ≤ 1 / 10 + b :=
      (show |q i| ≤ |q i - p i| + |p i| by simpa using abs_add_le (q i - p i) (p i)).trans
        (add_le_add (tenth ((norm_le_pi_norm (q - p) i).trans_lt hd)) hx)
    exact (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2).trans_lt hb
  exact ⟨bound _ hp.1 (by norm_num), bound _ hp.2 (by norm_num)⟩

private theorem clear_rim (hp : p ∈ rim) : Clear p := clear_near hp (by simp)

private theorem Clear.z (c : Clear p) : clip 100 (p 0) = p 0 := (clip_eq c.height).eq_of_nhds

private theorem Clear.y (c : Clear p) : clip 9 (p 1) = p 1 := (clip_eq c.radial).eq_of_nhds

theorem ring_z (hp : p ∈ rim) : ring p 2 = p 0 :=
  (clear_rim hp).z

/-! ## Differential and metric -/

private theorem dirDerivWithin_ring (hp : p ∈ rim) (v : AsymptoticVector3) :
    dirDerivWithin univ v ring p =
      let z := 2 * cpi * p 2
      let d := 2 * cpi * v 2
      let r := radius (p 1)
      let s := dirDerivWithin univ (v 1) radius (p 1)
      ![s * ccos z + r * (-csin z * d), s * csin z + r * (ccos z * d), v 0] := by
  have co (i) := (HasRegularDerivAlongAt.id (x := p) (v := v)).apply i
  have z := (co 2).const_mul (2 * cpi)
  have r := (co 1).after radius (radius_regular.regAt univ_mem)
  have a := HasRegularDerivAlongAt.comp (f := fun x : AsymptoticVector3 => x 0)
    (cd_clip (clear_rim hp).height (v 0)) (co 0)
  rw [ring_def]
  exact ((r.mul z.ccos).vecCons ((r.mul z.csin).vecCons (a.vecCons .vecEmpty))).eqn

/-- Pullback metric in the transverse directions. -/
theorem ring_hor_dot (hp : p ∈ rim) (v : AsymptoticVector2) :
    dirDerivWithin univ (inj2 v) ring p ⬝ᵥ dirDerivWithin univ (inj2 v) ring p =
      v 0 ^ 2 + (v 1 / (2 * cpi)) ^ 2 / (1 + p 1 / cpi) := by
  have d : dirDerivWithin univ (v 1) radius (p 1) = v 1 / (2 * cpi) / radius (p 1) := by
    rw [eq_div_iff (radius_pos _).ne', eq_div_iff (mul_ne_zero (by norm_num) cpi_ne_zero)]
    linear_combination radial (clear_rim hp).radial (v 1)
  have r : radius (p 1) ^ 2 = 1 + p 1 / cpi := by
    rw [sq, radius_sq, base, (clear_rim hp).y]
  simp [dirDerivWithin_ring hp, dotProduct, Fin.sum_univ_succ]
  rw [← r, ← div_pow, ← d]
  linear_combination dirDerivWithin univ (v 1) radius (p 1) ^ 2 * csin_sq_add_ccos_sq (2 * cpi * p 2)

theorem ring_det (hp : p ∈ rim) :
    (jacobianWithin univ ring p).det = 1 := by
  simp [Matrix.det_fin_three, jacobianWithin_apply,
    dirDerivWithin_ring hp, asymptoticUnitVec, dirDerivWithin_zero_dir]
  calc
    _ = (2 * cpi * radius (p 1) * dirDerivWithin univ 1 radius (p 1)) *
        (csin (2 * cpi * p 2) ^ 2 + ccos (2 * cpi * p 2) ^ 2) := by ring
    _ = 1 := by rw [radial (clear_rim hp).radial, csin_sq_add_ccos_sq, mul_one]

theorem ring_iso (hp : p ∈ rim) (hd : ‖q - p‖ < 1) :
    ‖ring q - ring p‖ = ‖q - p‖ :=
  unit_iso_det (ring_regular.mono (subset_univ _)) (fun x _ => ring_jet x)
    (by rw [ring_det hp, norm_one]) (Metric.mem_ball_self zero_lt_one)
    (by rwa [Metric.mem_ball, dist_eq_norm])

theorem ring_fill (hp : p ∈ rim) {y} (hd : ‖y - ring p‖ < 1) :
    ∃ q, ‖q - p‖ < 1 ∧ ring q = y := by
  rw [← dist_eq_norm] at hd
  obtain ⟨q, hq, rfl⟩ := unit_fill_det (ring_regular.mono (subset_univ _))
    (fun x _ => ring_jet x) (by rw [ring_det hp, norm_one]) (Metric.mem_ball.mpr hd)
  exact ⟨q, by rwa [← dist_eq_norm], rfl⟩

/-! ## Deck action -/

theorem ring_rotate (θ : 𝓡) (p : AsymptoticVector3) :
    O2.rotate θ (ring p) = ring (shift θ p) := by
  ext i
  fin_cases i <;> simp [ring_def, shift, O2.rotate, O2.act_apply, O2.act2_zero, O2.act2_one,
    O2.cos, O2.sin, mul_add, ccos_add, csin_add] <;> ring

theorem ring_repeats : Repeats ring :=
  fun n hn p => (ring_rotate n p).symm.trans (O2.act_proper_int hn _)

private theorem level (hp : Clear p) :
    ring p 0 ^ 2 + ring p 1 ^ 2 = 1 + p 1 / cpi := by
  simp only [ring_def, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← mul_add, add_comm (ccos _ ^ 2), csin_sq_add_ccos_sq, mul_one,
    sq, radius_sq, base, hp.y]

private theorem same (hp : Clear p) (hq : Clear q) (e : ring p = ring q) :
    Same p q := by
  have hy : p 1 = q 1 :=
    div_left_inj' cpi_ne_zero |>.mp <| add_left_cancel (a := 1) (by
      rw [← level hp, ← level hq, e])
  have hx : p 0 = q 0 := hp.z.symm.trans ((congrFun e 2).trans hq.z)
  have hr : radius (p 1) ≠ 0 := (radius_pos _).ne'
  simp only [ring_def, ← hy] at e
  have hc : ccos (2 * cpi * p 2) = ccos (2 * cpi * q 2) :=
    mul_left_cancel₀ hr (congrFun e 0)
  have hs : csin (2 * cpi * p 2) = csin (2 * cpi * q 2) :=
    mul_left_cancel₀ hr (congrFun e 1)
  refine ⟨q 2 - p 2, ?_, ?_⟩
  · have e : wave (2 * cpi * q 2) = wave (2 * cpi * p 2) := by rw [wave_trig, wave_trig, hc, hs]
    rwa [wave_eq_wave, ← mul_sub,
      mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) cpi_ne_zero)] at e
  · ext i; fin_cases i <;> simp [shift, hx, hy]

/-- Identification modulo deck shifts. -/
theorem ring_eq (hp : p ∈ rim) (hq : q ∈ rim) :
    ring p = ring q ↔ Same p q := by
  refine ⟨same (clear_rim hp) (clear_rim hq), ?_⟩
  rintro ⟨n, hn, rfl⟩
  exact (ring_repeats n hn p).symm

/-- Find a nearby lift in the correct deck class. -/
theorem ring_close (hp : p ∈ rim) (hq : q ∈ rim) (hd : ‖ring q - ring p‖ < 1) :
    ∃ n ∈ cInt, ‖shift n q - p‖ = ‖ring q - ring p‖ := by
  obtain ⟨y, hy, e⟩ := ring_fill hp hd
  obtain ⟨n, hn, he⟩ := same (clear_rim hq) (clear_near hp hy) e.symm
  exact ⟨n, hn, by rw [he, ← e, ring_iso hp hy]⟩

theorem ring_rim (hp : p ∈ rim) :
    ring p = let r := csqrt (1 + p 1 / cpi)
             ![r * ccos (2 * cpi * p 2), r * csin (2 * cpi * p 2), p 0] := by
  simp only [ring_def, radius, base, (clear_rim hp).z, (clear_rim hp).y]

theorem ring_lip (p q : AsymptoticVector3) : ‖ring p - ring q‖ ≤ ‖p - q‖ := by
  simpa using ring_regular.lip_unit isOpen_univ (x := q) (y := p)
    (fun _ _ => mem_univ _) (fun x _ => ring_jet x)

theorem hor_bound_of_rim (hp : p ∈ rim) : ‖hor p‖ ≤ 1 :=
  hor_of_strip (norm_ofNat_col 9).le ⟨hp.1, hp.2.trans (by norm_num)⟩

theorem Same.eq (e : Same p q) (z : p 2 = q 2) : p = q := by
  obtain ⟨n, _, rfl⟩ := e
  change p 2 = p 2 + n at z
  simp [left_eq_add.mp z, shift]

/-! ## Two separated rooms -/

private def pedestal (b : Bool) : AsymptoticVector3 := if b then mk3 0 4 else 0

private theorem room_def (b : Bool) : room b = fun p => ring p + pedestal b := by
  cases b
  · funext p; simp [room, pedestal]
  · rfl

theorem room_regular (b : Bool) : Regular (room b) := by
  rw [room_def]
  exact ring_regular.add (.const _)

theorem room_jet (b : Bool) (p : AsymptoticVector3) :
    JetBound {v | ‖v‖ ≤ 1} (room b) p 1 := by
  rw [room_def]
  exact (ring_jet p).add_same (JetBound.const_of (by cases b <;> simp [pedestal]))

theorem room_rotate (b : Bool) (θ : 𝓡) (p : AsymptoticVector3) :
    O2.rotate θ (room b p) = room b (shift θ p) := by
  simp only [room_def, map_add, ring_rotate]
  congr 1
  cases b
  · simp [pedestal]
  · simp [pedestal, O2.rotate, O2.act_apply]

theorem room_repeats (b : Bool) : Repeats (room b) :=
  fun n hn p => by simp only [room_def, ring_repeats n hn]

theorem room_det (b : Bool) (hp : p ∈ rim) :
    (jacobianWithin univ (room b) p).det = 1 := by
  rw [room_def, jacobianWithin_add_const, ring_det hp]

theorem room_sub (b : Bool) (q p : AsymptoticVector3) :
    room b q - room b p = ring q - ring p := by simp [room_def]

theorem room_fill (b : Bool) (hp : p ∈ rim) {y} (hd : ‖y - room b p‖ < 1) :
    ∃ q, ‖q - p‖ < 1 ∧ room b q = y := by
  simp only [room_def] at hd ⊢
  rw [add_comm, ← sub_sub] at hd
  obtain ⟨q, hq, e⟩ := ring_fill hp hd
  exact ⟨q, hq, eq_sub_iff_add_eq.mp e⟩

theorem strip_subset_rim : strip 1 ⊆ rim :=
  fun _ h => ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

theorem room_separate {b b' : Bool} (hp : p ∈ strip 1) (hq : q ∈ strip 1)
    (hd : ‖room b' q - room b p‖ < 1) : b' = b := by
  have h := tenth ((norm_le_pi_norm _ 2).trans_lt hd)
  simp only [room_def, Pi.sub_apply, Pi.add_apply, ring_z (strip_subset_rim hp),
    ring_z (strip_subset_rim hq)] at h
  have d : |pedestal b' 2 - pedestal b 2| < 4 := by
    rw [show pedestal b' 2 - pedestal b 2 =
      (q 0 + pedestal b' 2 - (p 0 + pedestal b 2)) + (p 0 - q 0) by abel]
    exact (abs_add_le ..).trans_lt ((add_le_add h
      ((abs_sub ..).trans (add_le_add hp.1 hq.1))).trans_lt (by norm_num))
  cases b <;> cases b' <;> first | rfl | norm_num [pedestal] at d

end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
