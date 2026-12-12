module

import Mathlib.Analysis.InnerProductSpace.Calculus
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Bochner

/-!
# The differential bound
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open OAI.NumberTheory.Transcendence PeriodBounds Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec SchwarzBounds Filter _root_.Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

open Metric InnerProductSpace Laplacian

/-- A nonlinear potential bound at the center of a disk, by
a doubling lemma and paraboloid contact. -/
lemma lap_bound {f : ℂ → ℝ} {c : ℂ} {R K : ℝ} (Rp : 0 < R) (kp : 0 < K)
    (cont : ContinuousOn f (closedBall c R))
    (test : ∀ z ∈ ball c R, 0 < f z → ∀ (u : ℂ → ℝ), ContDiffAt ℝ 2 u z →
      IsLocalMax (fun w => f w - u w) z → (f z)^2 ≤ K * Δ u z) :
    f c * R ^ 2 ≤ 64*K := by
  by_contra! big
  let d w := R - dist w c
  obtain ⟨x,hx,h⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c,mem_closedBall_self Rp.le⟩
    (show ContinuousOn (fun w => f w * d w ^ 2) (closedBall c R) from
      cont.mul ((continuous_const.sub (continuous_id.dist continuous_const)).continuousOn.pow _))
  have b : 64*K < f x * d x ^ 2 :=
    lt_of_lt_of_le (by simpa [d]) (h (mem_closedBall_self (x := c) Rp.le))
  have xp : 0 < f x := pos_of_mul_pos_left (lt_trans (by positivity) b) (sq_nonneg _)
  have dp : 0 < d x :=
    lt_of_le_of_ne (sub_nonneg.mpr (mem_closedBall.mp hx)) (by intro e; rw [← e] at b; nlinarith)
  let D := closedBall x (d x/2)
  have close {y} (hy : y ∈ D) : d x/2 ≤ d y := by
    have := mem_closedBall.mp hy
    unfold d at *
    linarith [dist_triangle y x c]
  have small {y} (hy : y ∈ D) : y ∈ ball c R :=
    mem_ball.mpr (sub_pos.mp ((half_pos dp).trans_le (close hy)))
  have sub : D ⊆ closedBall c R := fun _ hy => ball_subset_closedBall (small hy)
  let a := 16*f x/d x^2
  have ap : 0 < a := by unfold a; positivity
  let u := a • (fun w : ℂ => ‖w-x‖^2)
  have xn : x ∈ D := mem_closedBall_self (half_pos dp).le
  obtain ⟨z,hz,m⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨_,xn⟩
    ((cont.mono sub).sub (f := f) (g := u) (by unfold u; fun_prop))
  have e : f x ≤ f z - a*‖z-x‖^2 := by simpa [u] using m xn
  have fz : f x ≤ f z := e.trans (sub_le_self _ (by positivity))

  have ad : a*d x^2 = 16*f x := div_mul_cancel₀ _ (by positivity)
  have iz : z ∈ ball x (d x/2) := by
    have l : f z * (d x/2)^2 ≤ f x * d x^2 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos dp).le (close hz) _)
        (xp.le.trans fz)) (h (sub hz))
    have : f z ≤ 4*f x := by
      apply le_of_mul_le_mul_right _ (pow_pos (half_pos dp) 2)
      linarith only [l]
    rw [mem_ball,dist_eq_norm]
    refine lt_of_le_of_ne (by simpa [dist_eq_norm] using mem_closedBall.mp hz) ?_
    intro q; rw [q] at e; linarith
  have cd : ContDiffAt ℝ 2 (fun w : ℂ => ‖w-x‖^2) z :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have j := test z (small hz) (xp.trans_le fz) u (contDiffAt_const.smul cd)
    (m.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds iz) ball_subset_closedBall))
  have l (g : ℂ → ℝ) : Δ (fun w => g (w-x)) z = Δ g (z-x) := by
    rw [Lap.coord Complex.orthonormalBasisOneI,Lap.coord Complex.orthonormalBasisOneI,
      show fderiv ℝ (fun w => g (w-x)) = (fun w => fderiv ℝ g (w-x)) from
        funext fun _ => fderiv_comp_sub _, fderiv_comp_sub]
  rw [laplacian_smul a cd,l (fun w => ‖w‖^2),Lap.norm_sq,Complex.finrank_real_complex,smul_eq_mul] at j
  have q := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ xp.le fz 2).trans j) (sq_nonneg (d x))
  norm_num at q
  linarith only [q,mul_lt_mul_of_pos_left b xp,congrArg (fun v => K*v) ad]

variable {B : Pairing n} {F : ℂ → Filtration n}

lemma energy_test {z} (hz : Regular B F z)
    (u : ℂ → ℝ) (c : ContDiffAt ℝ 2 u z)
    (m : IsLocalMax (fun w => energy B F w - u w) z) :
    (energy B F z)^2 ≤ cap B * Δ u z := by
  let := Schwarz.of_prerequisites
  obtain ⟨p,g0,h0⟩ := Schwarz.gauge hz
  obtain ⟨g,h,_,a⟩ := Schwarz.normal hz h0.frames.self_of_nhds
  let t w := theta p g w 1
  let v := pair (t z) ∘ t
  have cv : ContDiffAt ℝ 2 v z := (pair (t z)).contDiff.contDiffAt.comp z (theta_smooth hz h)
  have ev := (eventually_eventually_nhds.mpr hz).and h.eventually
  have neg := Lap.nonpos (x := z) (f := v+v-u) (by
    filter_upwards [m, ev] with w mw hw
    change energy B F w - _ ≤ energy B F z - _ at mw
    rw [energy_eq hz h,energy_eq hw.1 hw.2] at mw
    change ‖t w‖ ^ 2 - _ ≤ ‖t z‖ ^ 2 - _ at mw
    simp only [Pi.sub_apply,Pi.add_apply,v,Function.comp_apply,pair_self]
    linarith [pair_bound (t z) (t w)]) ((cv.add cv).sub c)
  rw [(show ContDiffAt ℝ 2 (v + v) z from cv.add cv).laplacian_sub c, cv.laplacian_add cv] at neg
  have l : Δ v z = 2 * ‖commTerm (t z)‖ ^ 2 :=
    ((theta_smooth hz h).laplacian_CLM_comp_left).trans
      (theta_lap (ev.mono fun _ h => Schwarz.harmonic h.1 h.2) (theta_smooth hz h) a)
  rw [l] at neg
  rw [energy_eq hz h]
  exact (cap_le h).trans (mul_le_mul_of_nonneg_left (by
    change ‖commTerm (t z)‖ ^ 2 ≤ _
    linarith [sq_nonneg ‖commTerm (t z)‖])
    (zero_le_one.trans cap_ge_one))

lemma energy_bound {z : ℂ} {R : ℝ} (rp : 0 < R)
    (h : ∀ w ∈ closedBall z R, Regular B F w) :
    energy B F z * R ^ 2 ≤ 64 * cap B :=
  lap_bound rp (lt_of_lt_of_le zero_lt_one cap_ge_one)
    (fun _ hw => (energy_cont (h _ hw)).continuousWithinAt)
    (fun _ hw _ => energy_test (h _ (ball_subset_closedBall hw)))

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
