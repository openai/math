module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.CycleSphere
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Density.Proof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Seed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.GasLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereRotation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Low frequencies on the spherical family

[V] C6 counterpart: mode-by-mode density.
Here we instantiate the assumptions of `Density.Ctx.dense` with the seed
and its global frame.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Global

set_option autoImplicit false

-- begin internal

section
open scoped Price
open Density Similarity Red Filter

private theorem through_belt {x : X 4} (hx : x ∈ through) :
    x 0 ≤ 5 * len x.tail := by
  have : x 0 ≤ lip * len x := hx
  unfold lip at this
  by_cases hp : x 0 ≤ 0
  · exact hp.trans (mul_nonneg (by norm_num) (len_nonneg _))
  rw [le_inv_mul_iff₀ (by positivity)] at this
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (le_of_not_ge hp)) this 2
  rw [mul_pow, Real.sq_sqrt (by positivity), X.len_sq_tail] at hsq
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (len_nonneg _))
  linarith only [hsq, sq_nonneg (len x.tail)]

variable {n : ℕ} {s : Seed}

private theorem unpack {d w : ℕ} {b : X d → X 3 → ℝ}
    (h : RepGas w b) (hb : COn ((2*n + 100 : ℕ) : ℕ∞) (pack b) {0}ᶜ) :
    RegularGas ((n + 30 : ℕ) : ℕ∞) w b := by
  have h0 : pack b 0 = 0 := by
    unfold pack
    change _ * b 0 _ = _
    rw [h.zeroX, mul_zero]
  exact ⟨h, h.glaze.mpr ⟨h0, hb.lower (Nat.cast_le.mpr (by omega))⟩⟩

private theorem through_of_y {x : X 4} (hx : x.tail ≠ 0)
    (hy : s.polar.yCoord x ≤ s.polar.d) : x ∈ through := by
  rw [← s.chart.event_coords hx]
  exact (s.through_iff _ _ (len_ang hx)).mpr hy

private theorem motion_frame (h : Global n s) : s.polar.Motion s.g s.frame.b where
  center hx hc := by
    filter_upwards [s.motion.center hx hc,
      (continuous_apply _).continuousAt.eventually (gt_mem_nhds hx)] with u k hn
    exact (h.match_bright u (le_trans (le_of_lt hn)
      (mul_nonneg Ctx.lip_pos.le (len_nonneg _)))).trans k
  turn := s.motion.turn
  exterior z hx hp hy := by
    rw [h.match_bright z.1 (through_of_y hx hy.2)]
    exact s.motion.exterior z hx hp hy
  gap := by
    obtain ⟨ε, he, g⟩ := s.motion.gap
    refine ⟨ε, he, fun z hx hp hy => ?_⟩
    rw [h.match_bright z.1 (through_of_y hx
      (hy.2.trans (s.shape.c_lt.trans s.shape.lt_d).le))]
    exact g z hx hp hy

private theorem κ_one (small : Suitable n s.cfg) : s.κ < 1 := by
  have l := s.κ_lt.trans small.small
  unfold rate at l; price

private def ctx (h : Global n s) (small : Suitable n s.cfg) : Ctx where
  n := n
  big := small.big
  reg := s.reg
  ample := small.reg.trans (Nat.le_add_right ..)
  g := s.g
  g_zero := s.g_zero
  temporal := s.temporal _
  g_css := s.g_css
  g_rot {q} hq {x} hx := by
    rw [← rot_mv]
    exact s.g_rot (R q) (fun _ => by rw [R_mv, Spin.len_act_of_mem hq]) _
      (fun _ => by rw [rot_mv, R_mv, Spin.actT]) x (through_belt hx)
  gentle := h.gentle
  barrier := s.barrier

  b := s.frame.b
  b_reg := unpack h.reg.2.1 h.reg.2.2
  b_css x {a} ha := congrFun (congrArg Prod.snd (h.css a ha)) x
  b_rot {q} hq {x} hx p := by
    rw [h.match_bright _ ((Ctx.act_through hq).mpr hx), h.match_bright _ hx,
      Spin.actT, ← R_mv, ← R_mv]
    exact s.bright_rot _ (fun _ => by rw [R_mv, Spin.len_act_of_mem hq]) x p
  β := s.beta
  β_reg := unpack h.reg.1.2.1.1 h.reg.1.2.1.2
  β_css := s.beta_css

  tr_zero := congrArg (fun w => w.2.2.2.1) h.solved
  launch x p := by
    rw [h.match_bright _ (by rw [X.cons_zero]; exact mul_nonneg Ctx.lip_pos.le (len_nonneg _))]
    rfl
  einstein {x} hx := by rw [s.einstein _ hx, mom, mom, h.match_bright _ hx]

  p := s.polar
  shape := s.shape
  chart := s.chart
  physics := s.physics
  motion := motion_frame h
  through_event := s.through_iff
  before_event := s.before_iff
  q'_c := by rw [s.deriv_q_c]; exact ⟨s.κ_pos, κ_one small⟩
  q'_d := by
    rw [s.deriv_q_d, Set.mem_Ioo]
    price [s.χ_upper, s.χ_lower, s.κ_pos, κ_one (s := s) small]

end

-- end internal

/-- Mode density for the linearized response at this global spherical seed frame.
The test perturbations have high **finite** regularity and prescribed frequency;
density is in the order-zero strip norm. -/
theorem dense {n : ℕ} {s : Seed} (h : Global n s) (small : Suitable n s.cfg) :
    s.frame.DenseModes n := /-impl-/ (ctx h small).dense s.pole

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Global
