module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Nullity.Prox
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.FlagReadout
import Mathlib.Tactic.FinCases
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Tilted threshold cuts in the unary kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

namespace Nullity

open _root_.Filter _root_.Topology
open scoped NNReal

variable {D : DivSys} {F : Fam D} [F.Sound] {i : Bool} {M : F.Model}
variable [AxisAPI] [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

omit [F.Sound] [AxisAPI] [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] in
private lemma hn_neutral (H E : Degree F.Generic) (t)
    (w : ∀ x, E x ≤ 0) (k : E (H.hn.ge t) = 0) :
    (H+E).hn.ge t = H.hn.ge t := by
  let x := H.hn.ge t
  let y := (H+E).hn.ge t
  have e : (H+E).net t x = H.net t x := by
    rw [Degree.net, Degree.net, Degree.add_apply, k, add_zero]
  have ox := (H.isOpt_iff_forall_le t x).mp (H.opt_hn_ge t) y
  have oy := ((H+E).isOpt_iff_forall_le t y).mp ((H+E).opt_hn_ge t) x
  have low : (H+E).net t y ≤ H.net t y := by
    rw [Degree.net, Degree.net, Degree.add_apply]
    exact EReal.sub_le_sub (add_le_of_nonpos_right (w y)) le_rfl
  apply le_antisymm
  · apply Degree.IsOpt.le_hn_ge
    change H.net t y = _
    exact ((ox.antisymm (e ▸ oy.trans low))).trans (H.net_hn_ge t)
  · apply Degree.IsOpt.le_hn_ge
    change (H+E).net t x = _
    exact (oy.antisymm ((low.trans ox).trans e.ge)).trans ((H+E).net_hn_ge t)

lemma tilt (hm : M.Clean i) {X : Score2 F.Generic} (h : F.ThinScore i X.toScore) (t) :
    F.Thin i ((M.axis i + X.degree).hn.ge t) ∧ F.Regular ((M.axis i + X.degree).hn.ge t) := by
  have pf := M.potentialFacts i
  have k := prox hm h (show 0 < (1:ℝ≥0) from zero_lt_one) t
  rw [pf.prox zero_lt_one, one_smul, Degree.hn2_eq _ (pf.tilt_l2 X)] at k
  refine ⟨k, ?_⟩
  let Δ := M.mix 1 1
  have e : Δ + X.degree = M.axis i + X.degree + F.free.axis (!i) := by
    rw [← hm.off, add_right_comm]
    congr 1
    cases i <;> simp [Δ, Model.mix, add_comm]
  have q := M.mix_l2 zero_lt_one zero_lt_one
  apply (F.rr.mix_regular M (a := 1) (b := 1) zero_lt_one zero_lt_one _).mp
  apply (Degree.GridAPI.regular_tilt Δ q X _).mp
  rw [← hn_neutral _ _ _ (F.neutral (!i)).1 k, ← e]
  exact (Δ + X.degree).ef.regular_ge _ ((Δ.pf q).tilt_l2 X)

end Nullity

namespace Nullity

variable {D : DivSys} {F : Fam D} {x y : F.Generic}

/-- Penalized bid to optimize near [x,y]. -/
def bid (H : Degree F.Generic) (t n : ℝ) (x y u : F.Generic) : EReal :=
  H.net t u - ↑(n * (gap x u + gap u y))

private def chain (h : x ≤ y) : FlagChain F.Generic 3 where
  cut := ![⊥, x, y, ⊤]
  mono := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | exact bot_le | exact le_top | exact h | exact le_rfl | contradiction
  cut_zero := rfl
  cut_last := rfl

private def tip (h : x ≤ y) (n : ℝ) := (chain h).point ![n,0,-n]

private lemma tip_degree (h : x ≤ y) {n : ℝ} (hn : 0 ≤ n) (u) :
    (tip h n).degree u = ↑(n * (rk x - (gap x u + gap u y))) := by
  unfold tip
  rw [Score.degree_apply _ _, (chain h).pair_point_ind]
  · congr 1
    simp [FlagChain.readout, FlagChain.bonus, Fin.sum_univ_succ, chain, FlagChain.lo, FlagChain.hi, gap]
    rw [inf_comm x]; ring
  · intro a b e
    fin_cases a <;> fin_cases b <;> simp_all
  · exact (tip h n).l2.l1

private lemma bid_net (H : Degree F.Generic) (t) (h : x ≤ y) {n : ℝ} (hn : 0 ≤ n) (u) :
    (H+(tip h n).degree).net t u = bid H t n x y u + ↑(n*rk x) := by
  rw [Degree.net, Degree.add_apply, tip_degree h hn, bid, Degree.net]
  rw [mul_sub, sub_eq_add_neg (n*_ : ℝ), EReal.coe_add, EReal.coe_neg, add_comm (↑(n * rk x) : EReal)]
  simp only [sub_eq_add_neg]
  rw [add_right_comm (H u), add_assoc ((H u) + _) _ (↑(n*rk x) : EReal)]

variable [F.Sound] {i : Bool} {M : F.Model}
variable [AxisAPI] [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

lemma bid_won (hm : M.Clean i) (h : x ≤ y) (hx : F.Thin i x) (hy : F.Thin i y)
    (t) {n : ℝ} (hn : 0 ≤ n) :
    ∃ u, F.Thin i u ∧ F.Regular u ∧ ∀ z, bid (M.axis i) t n x y z ≤ bid (M.axis i) t n x y u := by
  have q : F.ThinScore i (tip h n).toScore := by
    have p (j) : F.Thin i ((chain h).cut j) := by
      fin_cases j
      · exact thin_bot
      · exact hx
      · exact hy
      · exact thin_top
    exact fun _ => p _
  let H := M.axis i
  let E := H+(tip h n).degree
  let u := E.hn.ge t
  obtain ⟨hu,ru⟩ := tilt hm q t
  refine ⟨u,hu,ru,?_⟩
  have e (a b) : E.net t a ≤ E.net t b ↔ bid H t n x y a ≤ bid H t n x y b := by
    rw [bid_net H t h hn, bid_net H t h hn]
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right
  have l := (E.isOpt_iff_forall_le t u).mp (E.opt_hn_ge t)
  exact fun b => (e _ _).mp (l b)

end Nullity

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
