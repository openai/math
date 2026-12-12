module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DifferentialBound
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Rank-tight version of Metric energy test for explicit SchwarzBounds.Bound.
Copies and modifies energy lemmas of ceaa's HodgeMetric.Energy & HodgeMetric.DifferentialBound,
using the number-of-levels estimate instead of width. Also cf decompositions
and compression in SchwarzBounds.Normal.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open OAI.NumberTheory.Transcendence PeriodBounds Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec SchwarzBounds Filter Topology HodgeMetric
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]
variable {B : Pairing n} {F : ℂ → Filtration n} {p : n → ℤ} {g : Gauge n}
open Metric InnerProductSpace Laplacian

@[expose] public def gain (d : ℕ) : ℝ := 1 + d * (d:ℝ)^2
lemma gain_one {d} : 1 ≤ gain d := by unfold gain; exact le_add_of_nonneg_right (by positivity)

lemma gain_le (z : ℂ) :
    let T := theta p g z 1
    (‖T‖ ^ 2)^2 ≤ gain (Fintype.card n) * ‖commTerm T‖ ^ 2 := by
  intro T
  let s := Finset.univ.image p
  let b i := s.filter (· < p i)
  let D : Mat n := diagonal (fun i => -((b i).card : ℂ))
  have e : D * T - T * D = T := by
    have th : ShiftHomog p p (-1) T := shiftHomog_shiftPart
    ext i j
    rw [Matrix.sub_apply,diagonal_mul,mul_diagonal]
    by_cases d : p i - p j = -1
    · have c : (b j).card = (b i).card + 1 := by
        have hi : p i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have he : b j = insert (p i) (b i) := by
          ext z
          simp only [b,Finset.mem_filter,Finset.mem_insert]
          by_cases hz : z = p i
          · subst z; simp [hi]; omega
          · simp only [hz,false_or]; exact and_congr_right (fun _ => by omega)
        rw [he,Finset.card_insert_of_notMem (by simp [b])]
      rw [c]; push_cast
      ring
    · simp [th d]
  have t : pair D (commTerm T) = ‖T‖ ^ 2 := by rw [← pair_comm,e,pair_self]
  rw [← t]
  refine pair_sq _ _ (lt_of_lt_of_le zero_lt_one gain_one) ?_
  unfold gain
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  simp [D,diagonal_apply]
  rw [Finset.sum_eq_single i (fun x _ e => by simp [Ne.symm e]) (by simp),sq_le_sq]
  have c : (b i).card ≤ Fintype.card n :=
    (Finset.card_filter_le ..).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  simpa using c

lemma tight_test {z} (hz : Regular B F z)
    (u : ℂ → ℝ) (c : ContDiffAt ℝ 2 u z)
    (m : IsLocalMax (fun w => energy B F w - u w) z) :
    (energy B F z)^2 ≤ gain (Fintype.card n) * Δ u z := by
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
  exact (gain_le z).trans (mul_le_mul_of_nonneg_left (by
    change ‖commTerm (t z)‖ ^ 2 ≤ _
    linarith [sq_nonneg ‖commTerm (t z)‖])
    (zero_le_one.trans gain_one))

lemma tight_bound {z : ℂ} {R : ℝ} (rp : 0 < R)
    (h : ∀ w ∈ closedBall z R, Regular B F w) :
    energy B F z * R ^ 2 ≤ 64 * gain (Fintype.card n) :=
  lap_bound rp (lt_of_lt_of_le zero_lt_one gain_one)
    (fun _ hw => (energy_cont (h _ hw)).continuousWithinAt)
    (fun _ hw _ => tight_test (h _ (ball_subset_closedBall hw)))

-- Cf Metric.Stride final proof.
public theorem tight : SchwarzBounds.Bound n (32*gain (Fintype.card n)) := by
  let := Schwarz.of_prerequisites
  intro B F p g d h v
  have reg (z : ℂ) (hz : z ∈ closedBall 0 (1/2)) : Regular B F z :=
    (continuous_norm.continuousAt.eventually
      (gt_mem_nhds ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num : (1/2:ℝ) < 1)))).mono
        (fun z hz => d z hz)
  have reg0 := reg 0 (mem_closedBall_self (by norm_num))
  have a := tight_bound (by norm_num : (0:ℝ)<1/2) reg
  rw [energy_eq reg0 h] at a
  have c1 : 1 ≤ gain (Fintype.card n) := gain_one
  have t : ‖theta p g 0 1‖ ≤ 16*gain (Fintype.card n) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [c1,a]
  rw [psi,(Schwarz.harmonic reg0 h).hol v]
  refine (add_le_add le_rfl (norm_add_le ..)).trans ?_
  rw [norm_star,norm_smul]
  linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg v),
    mul_nonneg (norm_nonneg v) (norm_nonneg (theta p g 0 1))]

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
