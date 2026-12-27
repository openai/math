module

import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Sheet

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

def tick (n : ℕ) := Real.log n

theorem tick_nonneg (n) : 0 ≤ tick n := by
  cases n with
  | zero => simp [tick]
  | succ n => exact Real.log_nonneg (by simp)

def echo (N : ℕ) (D : ℂ → ℂ) (z : ℂ) :=
  D z - phi z - Real.log N / 2

structure Book (N : ℕ) (m : ℝ → ℝ) (a : ℕ → ℝ) (D : ℂ → ℂ)
    : Prop extends Sheet m D where
  series {z : ℂ} (hz : 1/2 < z.re) :
    HasSum (fun n => a n * exp (-z * tick n)) (echo N D z)
  weil (n) : |a n| ≤ 2 * tick n * Real.exp (-tick n/2)
  echo_le {z : ℂ} (hz : 1 ≤ z.re) : ‖echo N D z‖ ≤ 19

open BSD.Sonar.Line hiding re one_le
open BSD.P1

theorem Sheet.density {N m D} (b : Sheet m D)
    (y x : ℝ) (hx : x ∈ Icc 1 2) {M : ℝ} (he : ‖echo N D (x+I*y)‖ ≤ M) :
    let g := fun τ => m τ * (x / (x^2+(τ-y)^2))
    Summable g ∧ |(∑' τ, g τ) - (Real.log N / 2 + Real.log (20+|y|))| ≤ M + 13 := by
  have p := b.poisson x y hx
  refine ⟨p.summable, ?_⟩
  rw [p.tsum_eq]
  have h1 := (abs_re_le_norm _).trans he
  have h2 := (abs_re_le_norm _).trans (phi_log (z := x+I*y)
    (by simpa using (show x ∈ Icc (-(1/2)) 2 from ⟨by linarith [hx.1], hx.2⟩)))
  simp [echo,log_re] at h1 h2
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]

namespace Book

variable {N m a D} (b : Book N m a D) {φ : ℝ → ℂ}
include b

theorem density (y x : ℝ) (hx : x ∈ Icc 1 2) :
    let g := fun τ => m τ * (x / (x^2+(τ-y)^2))
    Summable g ∧ |(∑' τ, g τ) - (Real.log N / 2 + Real.log (20+|y|))| ≤ 32 := by
  rw [show (32 : ℝ) = 19 + 13 by norm_num]
  exact b.toSheet.density y x hx (b.echo_le (by simpa using hx.1))

private theorem euler (h : Short φ) :
    HasSum (fun n => a n * φ (tick n))
      ((∫ v, D (Z v) * H φ v) -
        ((∫ v : ℝ, half φ (I*v)) / (2*π) + Real.log N / 2 * φ 0)) := by
  have hc : Continuous (fun v => echo N D (Z v)) := by
    refine continuous_iff_continuousAt.mpr fun v =>
      ContinuousAt.comp (g := echo N D) ?_ continuous_Z.continuousAt
    exact ((b.cont (by norm_num [Z])).sub (phi_strip (by norm_num [Z])).continuousAt).sub
      continuousAt_const
  have he : Integrates φ (echo N D) (∫ v, echo N D (Z v) * H φ v) := by
    refine ⟨(h.test.integrable.norm.const_mul 19).mono'
      (hc.mul h.test.continuous_H).aestronglyMeasurable (.of_forall fun v => ?_), rfl⟩
    rw [norm_mul]; gcongr; exact b.echo_le (by simp [Z])
  have hcst : Integrates φ (fun _ => Real.log N / 2) (Real.log N / 2 * φ 0) :=
    by simpa using (h.test.wave 0).const_mul (Real.log N / 2)
  rw [((he.add (h.drift.2.add hcst)).congr (g := D)
    (by intro; unfold echo; ring)).eq, add_sub_cancel_right]
  refine h.test.series (fun n => (h.test.wave _).const_mul _)
    (b.series (z := 1) (by norm_num)).summable.norm (fun n v => ?_)
    (fun _ => b.series (by norm_num [Z]))
  have le := BSD.Sonar.Line.one_le v
  simp [norm_exp,Z]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ le)

theorem compact (h : Short φ) :
    HasSum (fun τ => m τ * laplace φ (I*τ))
      ((∫ v : ℝ, gamma v * laplace φ (I*v)) / (2*π) + Real.log N * φ 0 +
        ∑' n, (a n * φ (tick n) + a n * φ (-tick n))) := by
  rw [((b.euler h).add (b.euler h.flip)).tsum_eq, neg_zero, ← h.both.2]
  convert b.read h.test h.flip.test using 1
  ring

theorem formula (h : Fine φ)
    (hs : Summable (fun n => a n * φ (tick n) + a n * φ (-tick n))) :
    HasSum (fun τ => m τ * laplace φ (I*τ))
      ((∫ v : ℝ, gamma v * laplace φ (I*v)) / (2*π) + Real.log N * φ 0 +
        ∑' n, (a n * φ (tick n) + a n * φ (-tick n))) := by
  obtain ⟨C,hC,hb⟩ := h.rapid 2
  have lim τ := (h.limit τ).const_mul (m τ : ℂ)
  have bound (T τ) : ‖m τ * laplace (clip φ T) (I*τ)‖ ≤ m τ / (1+τ^2)*C := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (b.nonneg τ), div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((hb T τ).trans ?_) (b.nonneg τ)
    gcongr
    nlinarith [sq_abs τ, abs_nonneg τ]
  have hsum := b.moment.mul_right C
  have ht := tendsto_tsum_of_dominated_convergence hsum lim (.of_forall bound)
  have hw := (h.gamma_limit.2.div_const (2*π)).add ((clip_limit φ 0).const_mul (Real.log N : ℂ))
  have ha : Tendsto (fun T => ∑' n, (a n * clip φ T (tick n) + a n * clip φ T (-tick n))) atTop
      (𝓝 (∑' n, (a n * φ (tick n) + a n * φ (-tick n)))) := by
    refine tendsto_tsum_of_dominated_convergence hs.norm
      (fun n => ((clip_limit φ _).const_mul _).add ((clip_limit φ _).const_mul _))
      (.of_forall fun T n => ?_)
    rw [clip,clip,cutoff.neg,mul_smul_comm,mul_smul_comm, ← smul_add,norm_smul,
      Real.norm_of_nonneg (cutoff.nonneg ..)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff.le_one ..)
  simp_rw [fun T => (b.compact (h.short T)).tsum_eq] at ht
  rw [tendsto_nhds_unique (hw.add ha) ht]
  exact (hsum.of_norm_bounded (fun τ => le_of_tendsto' (lim τ).norm (fun T => bound T τ))).hasSum

end Book
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
