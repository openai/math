module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Transpose
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Coeff
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase

/-!
# Exchanging rows with taps

This file prepares the two sides of the exchange and demonstrates
the transposition identity: a mask with one tap and rows indexed by Y
turns into one row, taps indexed by Y and an exponential phase in the
weight. The coefficients agree up to legwise diagonal maps. No
positions, intercepts, absolute values etc. are needed for the
identity itself. We give formulas connecting the scores in terms
of the intercepts on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

variable {R K L X I Y : Type} [CommRing R] [Field K]

namespace Bose

/-- A simple mask, with arbitrary intercepts. -/
def maskSide [Fintype Y] (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (z : Signal R L X) : Bose R L (X ⊕ Y) :=
  (T.addRows r).addTap a (Signal.rename Sum.inl z - ∑ y, Signal.var (.inr y))

/-- Exchange the simple mask. (We must also insert the phase, below.) -/
def phaseSide [Finite Y] (T : Bose R L X) (b : Pair) (s : Y → Pair) :
    Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => b)).addTaps s (fun _ => Signal.var (.inr ()))

private lemma press_of_map_eq [Finite L] [Finite X] {P : Pricing R K} {φ : R →+* K}
    (T : Bose R L X) (h : P.map = φ) (t : ℝ) (w : BoseWeight K L X) :
    T.press P t w = ((T.map φ).graded t w).pressure P.price := by
  subst φ
  rfl

end Bose

namespace LocalData

variable {p : ℕ} (D : LocalData R K p)

/-- Phase e(s^n z U) for the new row U. -/
def phaseWeight [Finite X] [CharZero K] (n : ℕ)
    (z : Signal R L X) (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Unit) :=
  BoseWeight.rename Sum.inl w *
    D.phase n (Signal.rename Sum.inl z * Signal.var (.inr ()))

/-! ## Diagonal maps -/

section

variable (n : ℕ)

/-- `(π s^n)^k/k!` -/
def markedCoeff (k : ℕ) : K :=
  D.coeff k * (D.s ^ n) ^ k

/-- `(-π s^n)^j/j!` -/
def rowFactor (j : ℕ) : K :=
  (-1) ^ j * D.markedCoeff n j

private lemma markedCoeff_eq (k : ℕ) :
    D.markedCoeff n k = (D.pi * D.s ^ n) ^ k / k.factorial := by
  rw [markedCoeff, coeff, div_mul_eq_mul_div, mul_pow]

private lemma rowFactor_eq (j : ℕ) :
    D.rowFactor n j = (-(D.pi * D.s ^ n)) ^ j / j.factorial := by
  rw [rowFactor, markedCoeff_eq, ← mul_div_assoc, ← neg_pow]

variable [Fintype Y]

/-- Exchange factor on the phase side; multiply by this factor to
return to mask coefficients. -/
def multiplier (d : Deg (X ⊕ Unit) (I ⊕ Y)) : K :=
  (∏ y, D.rowFactor n (d.2 (.inr y))) * (D.markedCoeff n (d.1 (.inr ())))⁻¹

lemma multiplier_block (d : Deg X I) (k : ℕ) (j : Y →₀ ℕ) :
    D.multiplier n (split.symm (d, Finsupp.single () k, j)) =
      (∏ y, D.rowFactor n (j y)) * (D.markedCoeff n k)⁻¹ := by
  change _ * (D.markedCoeff n (Finsupp.single () k ()))⁻¹ = _
  rw [Finsupp.single_eq_same]
  rfl

lemma pure_multiplier [Finite X] [Finite I] (a : Graded K L (X ⊕ Unit) (I ⊕ Y)) :
    a.degreeView.Pure (D.multiplier n) := by
  unfold multiplier
  refine View.Pure.mul (View.pure_prod fun y _ => ?_) ?_
  · exact View.Has.pure (s := a.tap (.inr y)) fun d e h =>
      congrArg _ (h.2 (.inr y) rfl)
  · exact View.Has.pure (s := a.row (.inr ())) fun d e h =>
      congrArg (fun k => (D.markedCoeff n k)⁻¹) (h.1 (.inr ()) rfl)

variable [Fact p.Prime] [CharZero K]

lemma markedCoeff_ne_zero (k : ℕ) : D.markedCoeff n k ≠ 0 :=
  mul_ne_zero (D.coeff_ne_zero _) (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))

lemma rowFactor_ne_zero (j : ℕ) : D.rowFactor n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (D.markedCoeff_ne_zero n _)

lemma multiplier_ne_zero (d : Deg (X ⊕ Unit) (I ⊕ Y)) :
    D.multiplier n d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => D.rowFactor_ne_zero n _)
    (inv_ne_zero (D.markedCoeff_ne_zero n _))

end

/-! ## Comparing arrays -/

private lemma graded_coeff_map (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) :
    ((T.map D.φ).graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * D.image l (T.powers d.2)) := by
  erw [Bose.graded_coeff, Bose.powers_map, image_apply]

variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)

/-- The mask-side array, at scale t. -/
def maskArray : Graded K L (X ⊕ Y) (T.I ⊕ Unit) :=
  ((T.maskSide a r z).map D.φ).graded t (BoseWeight.rename Sum.inl w)

/-- The phase-side array. -/
def phaseArray [CharZero K] : Graded K L (X ⊕ Unit) (T.I ⊕ Y) :=
  ((T.phaseSide b s).map D.φ).graded t (D.phaseWeight n z w)

lemma press_maskSide [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) =
      (D.maskArray T t a r z w).pressure P.price :=
  Bose.press_of_map_eq (T.maskSide a r z) h t _

lemma press_phaseSide [CharZero K] [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.phaseSide b s).press P t (D.phaseWeight n z w) =
      (D.phaseArray T t n b s z w).pressure P.price :=
  Bose.press_of_map_eq (T.phaseSide b s) h t _

open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

-- Common factor in both arrays
private def common (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * D.image l (T.powers d.2)

attribute [local implicit_reducible] addTap addTaps addRows maskSide phaseSide Bose.map

private lemma maskArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).coeff l (split.symm (d, j, Finsupp.single () k)) =
      MvPowerSeries.coeff (sumIndex (d.1, j))
        (rename Sum.inl (common D T w l d) *
          (rename Sum.inl (D.image l z) - ∑ y, MvPowerSeries.X (.inr y)) ^ k) := by
  rw [maskArray, graded_coeff_map]
  change MvPowerSeries.coeff (sumIndex (d.1, j)) (_ * D.image l
    ((T.maskSide a r z).powers (d.2.sumElim (Finsupp.single () k)))) = _
  unfold maskSide
  rw [powers_addTap, powers_addRows]
  simp only [map_mul, map_pow, map_sub, map_sum, image_rename, image_var,
    BoseWeight.rename_apply, mul_assoc, common]

private lemma maskArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) =
      T.score t d - (∑ y, j y * (r y).b) / t + k * a.b / t := by
  change (T.maskSide a r z).score t (splitTap.symm (splitRows.symm (d, j), k)) = _
  unfold maskSide
  rw [score_addTap, score_addRows, Finsupp.sum_fintype _ _ (by simp)]

variable [CharZero K]

private lemma phaseArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).coeff l (split.symm (d, Finsupp.single () k, j)) =
      MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
        (rename Sum.inl (common D T w l d) *
          (PowerSeries.subst
            (rename Sum.inl (D.image l z) * MvPowerSeries.X (.inr ())) (D.exp n) *
            ∏ y, MvPowerSeries.X (.inr ()) ^ j y)) := by
  rw [phaseArray, graded_coeff_map, phaseWeight, Pi.mul_apply, BoseWeight.rename_apply]
  rw [phase_apply]
  change MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
    (_ * D.image l ((T.phaseSide b s).powers (d.2.sumElim j))) = _
  unfold phaseSide
  rw [powers_addTaps, powers_addRows, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul, map_prod, map_pow, image_rename, image_var, common]
  rw [mul_mul_mul_comm]

private lemma phaseArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
      T.score t d - k * b.b / t + (∑ y, j y * (s y).b) / t := by
  change (T.phaseSide b s).score t
    (splitTaps.symm (splitRows.symm (d, Finsupp.single () k), j)) = _
  unfold phaseSide
  rw [score_addTaps, score_addRows, Finsupp.sum_single_index (by simp),
    Finsupp.sum_fintype _ _ (by simp)]

lemma array_score_diff (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) -
      (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
    k * (a.b + b.b) / t - ∑ y, j y * ((r y).b + (s y).b) / t := by
  rw [maskArray_score, phaseArray_score, ← Finset.sum_div]
  simp only [mul_add, Finset.sum_add_distrib, add_div]
  abel

/-- Single-copy diagonal identity, with no condition on leg positions. -/
lemma array_exchange [Fact p.Prime] (l : L) :
    ∀ e, (D.maskArray T t a r z w).coeff l e =
      (D.phaseArray T t n b s z w).coeff l (swap e) * D.multiplier n (swap e) := by
  refine forall_maskDegree fun d j k => ?_
  rw [swap_block, multiplier_block, maskArray_coeff, phaseArray_coeff, ← mul_assoc,
    ← div_eq_mul_inv, eq_div_iff (D.markedCoeff_ne_zero n k), mul_comm _ (D.markedCoeff n k),
    mul_comm _ (∏ y, D.rowFactor n (j y)), markedCoeff_eq]
  simp only [rowFactor_eq]
  exact exchange_coeff ..

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
