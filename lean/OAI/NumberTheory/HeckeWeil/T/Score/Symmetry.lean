module
public import OAI.NumberTheory.HeckeWeil.T.Score.Map

/-!
# Scaled pullbacks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}

lemma scaled_pull {C' : Tariff K} (Q : Price E C') {f : E → E} {r : ℝ} (hr : 0 < r)
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y) (T),
      P.val (L.map f) T = scaleBot r (Q.val L T))
    (hs : V.Score s) (T : X → K) :
    P.score (V.map f) (r • s) T = scaleBot r (Q.score V s T) := by
  have bid (n) (m : Marginal V n) : P.lot T (r • s) f m = scaleBot r (Q.lot T s id m) := by
    rw [lot, P.rules.vval_map, lot, View.map_id, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]
    refine congrArg₂ _ (h _ _) (congrArg _ ?_)
    simp [Marginal.mark, tsumScore, Finset.mul_sum]
  apply le_antisymm
  · refine P.le_of_lot (hs.smul r) fun n hn m => ?_
    rw [bid, nsmul_eq_scaleBot hn, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_comm, ← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
      ← nsmul_eq_scaleBot hn, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot hr]
    simpa using Q.lot_le hn hs id T m
  · rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (inv_pos.mpr hr), OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot,
      inv_mul_cancel₀ hr.ne', OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]
    nth_rw 1 [← V.map_id]
    refine Q.le_of_lot hs fun n hn m => ?_
    rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot hr, ← bid, nsmul_eq_scaleBot hn,
      OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_comm, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel_right₀ hr.ne',
      ← nsmul_eq_scaleBot hn]
    exact P.lot_le hn (hs.smul r) f T m

lemma sc_pull {C' : Tariff K} (Q : Price E C') {f : E → E}
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y) (T), P.val (L.map f) T = Q.val L T)
    (hs : V.Score s) (T : X → K) :
    P.score (V.map f) s T = Q.score V s T := by
  simpa using P.scaled_pull Q (f := f) zero_lt_one (fun L T => by rw [h, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]) hs T

end Price

lemma ExactPrice.sc_hom (H : ExactPrice E K) {X : Type} [Finite X]
    {V : View E X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) {a : ℝ} (ha : 0 ≤ a) :
    H.score (V.map (a • ·)) (a • s) T = scaleBot a (H.score V s T) := by
  rcases ha.eq_or_lt with rfl | h
  · by_cases hz : T = 0
    · simp [hz, H.sc_zero]
    have h := H.scaled_pull H.toPrice (r := 2) (by norm_num) (fun L T => H.hom L T (by norm_num))
      ((hs.map ((0 : ℝ) • ·)).smul 0) T
    rw [View.map_map,
      show ((2 : ℝ) • ·) ∘ (fun x : E => (0 : ℝ) • x) = (fun x => (0 : ℝ) • x) by ext; simp,
      smul_smul, mul_zero] at h
    rw [← H.coe_sc (sep_map hv _) _ hz, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe] at h
    rw [← H.coe_sc (sep_map hv _) _ hz, ← H.coe_sc hv _ hz, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_eq_coe]
    linarith
  · exact H.scaled_pull H.toPrice h (fun L T => H.hom L T h) hs T

end OAI.NumberTheory.HeckeWeil.T
