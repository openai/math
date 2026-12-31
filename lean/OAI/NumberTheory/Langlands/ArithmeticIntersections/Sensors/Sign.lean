module

import OAI.NumberTheory.Langlands.GaussianPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Gaussian signs detect separation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Arith Real

namespace Sign

open ProbabilityTheory

variable {K : LabelKit} {R : Arith} [HaveSys] [Coherent R] {N : Sky K R}
    (G : GLift N) [G.Sound] {A : Lab K}

omit [G.Sound] in
theorem dist_flag (x y : State N.gen A) : dist (G.flag 1 x) (G.flag 1 y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((G.dist_flag_sq ..).trans (one_mul _))

theorem indicator (x y : State N.gen A) (s : ℝ) :
    pairing (G.flag 1 y) (.ind ((G.flag 1 x).ge s)) =
      gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s * pairing x y := by
  have h := ((G.flag 1 x).realizes_snd (G.flag 1 y).toScore).pair_ind
    (((G.flag 1 x).realizes_fst (G.flag 1 y).toScore).event_ge s)
  rw [((G.flag 1 x).realizes_fst (G.flag 1 y).toScore).cut_ge,
    Score.law_pairGrid, (G.pairLaw 1 x y).threshold s] at h
  rw [Score2.pairing_eq, Score2.toScore_ind]
  simpa using h

section
omit [HaveSys]

private lemma dist_sq {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (x y : L) :
    dist (Score2.ind x) (.ind y) ^ 2 = rdist x y := by
  rw [rdist, gap, gap, inf_comm y x]
  have h (a b : L) : pairing (Score2.ind a) (.ind b) = rk (a ⊓ b) := by
    rw [Score2.pairing_eq, Score2.toScore_ind, Score2.toScore_ind, Score.ind_pair_ind]
  have e (a : L) : dist (Score2.ind a) 0 ^ 2 = rk a := by rw [← pairing_self, h, inf_idem]
  specialize h x y
  rw [pairing, e, e] at h
  linarith

def peak (v : ℝ) := (√(2 * π * v))⁻¹

lemma peak_pos {v} (hv : 0 < v) : 0 < peak v := by unfold peak; positivity

lemma peak_mono {v w} (hv : 0 < v) (h : v ≤ w) : peak w ≤ peak v :=
  by unfold peak; gcongr

lemma peak_eq {v} (hv : 0 ≤ v) : gaussianPDFReal 0 v.toNNReal 0 = peak v := by
  simp [gaussianPDFReal, coe_toNNReal _ hv, peak]

abbrev cold := peak (1 / 16)

theorem cold_pos : 0 < cold := peak_pos (by norm_num)

lemma pdf {v : ℝ} (hv : 1/16 ≤ v) (s : ℝ) : gaussianPDFReal 0 v.toNNReal s ≤ cold := by
  have p : 0 < v := by linarith
  refine le_trans ?_ (peak_mono (by norm_num) hv)
  rw [gaussianPDFReal, coe_toNNReal _ p.le]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))

end

/-- If squared radii are comparable, Gaussian signs are quantitatively separated.
Proof via threshold covariance (pair state against sign indicator) and CAT(0) Cauchy-Schwarz. -/
theorem separated (x y : State N.gen A) {M : ℝ}
    (hx : dist x 0 ^ 2 ∈ Set.Ioc 0 M) (hy : dist y 0 ^ 2 ∈ Set.Ioc 0 M)
    (h : 1 ≤ dist x y ^ 2)
    (s : |dist x 0 ^ 2 - dist y 0 ^ 2| ≤ 1/4) :
    peak M ^ 2 ≤ dist ((G.flag 1 x).ge 0) ((G.flag 1 y).ge 0) := by
  have hm := peak_pos (hx.1.trans_le hx.2)
  have d : 1 ≤ dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  have q := (abs_le.mp (pairing_quadrilateral (G.flag 1 x) (G.flag 1 y)
    (.ind ((G.flag 1 x).ge 0)) (.ind ((G.flag 1 y).ge 0)))).2
  rw [dist_flag, indicator, indicator, indicator, indicator,
    peak_eq hx.1.le, peak_eq hy.1.le, pairing_self, pairing_self,
    pairing_comm y x] at q
  rw [dist_eq_rdist, ← dist_sq]
  apply pow_le_pow_left₀ hm.le
  apply le_of_mul_le_mul_right _ (show 0 < dist x y by linarith)
  rw [mul_comm (dist (Score2.ind _) _)]
  refine (mul_le_mul_of_nonneg_left (show dist x y ≤ dist x y ^ 2 by nlinarith)
    hm.le).trans (le_trans ?_ q)
  rw [abs_le] at s
  rw [show dist x y ^ 2 = dist x 0 ^ 2 - pairing x y + (dist y 0 ^ 2 - pairing x y) by
    unfold pairing; ring]
  let u := dist x 0 ^ 2 - pairing x y
  let v := dist y 0 ^ 2 - pairing x y
  have a : 0 ≤ u := by unfold u pairing; linarith
  have b : 0 ≤ v := by unfold v pairing; linarith
  linear_combination u * peak_mono hx.1 hx.2 + v * peak_mono hy.1 hy.2

theorem level (x : State N.gen A) (hx : 1/16 ≤ dist x 0 ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    dist ((G.flag 1 x).ge t) ((G.flag 1 x).ge 0) ≤ cold * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [dist_eq_rdist, rdist_of_le ((G.flag 1 x).ge_antitone ht.le),
    ← Score.law_real_Ici, ← Score.law_real_Ici, G.law_flag]
  simp only [show (1 : PosReal).val = 1 from rfl, one_mul]
  have h := Gaussian.hasDerivAt_tail 0 (Real.toNNReal_pos.mpr
    (show 0 < dist x 0 ^ 2 by linarith)).ne'
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  rw [sub_zero, eq_div_iff ht.ne'] at hc
  linarith [mul_le_mul_of_nonneg_right (pdf hx c) ht.le]

private lemma close_one (x y : State N.gen A) (hx : 1/16 ≤ dist x 0 ^ 2)
    {δ : ℝ} (hp : 0 < δ) (hd : dist x y ≤ δ ^ 2) :
    gap ((G.flag 1 x).ge 0) ((G.flag 1 y).ge 0) ≤ cold * δ + δ := by
  refine (gap_triangle _ ((G.flag 1 x).ge δ) _).trans (add_le_add ((gap_le_rdist ..).trans
    (by rw [← dist_eq_rdist, dist_comm]; exact level G x hx hp.le)) ?_)
  have top : rk (⊤ : (G.row 1 A).bdl.Cut) = 1 := by rw [Sb.rk_top]; exact G.dim ..
  have h := (G.flag 1 x).gap_ge_mul_le (G.flag 1 y) hp.le
  rw [sub_zero, top, sqrt_one, one_mul, dist_flag] at h
  exact le_of_mul_le_mul_right (by rw [← sq δ]; exact h.trans hd) hp

theorem close (x y : State N.gen A) (hx : 1/16 ≤ dist x 0 ^ 2) (hy : 1/16 ≤ dist y 0 ^ 2)
    {δ : ℝ} (hp : 0 < δ) (hd : dist x y ≤ δ ^ 2) :
    dist ((G.flag 1 x).ge 0) ((G.flag 1 y).ge 0) ≤ 2 * (cold + 1) * δ := by
  rw [dist_eq_rdist, rdist]
  linarith [close_one G x y hx hp hd, close_one G y x hy hp ((dist_comm ..).le.trans hd)]

end Sign
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
