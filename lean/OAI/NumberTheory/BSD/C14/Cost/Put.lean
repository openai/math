module

public import OAI.NumberTheory.BSD.C14.Cost.Defs
public import OAI.NumberTheory.BSD.C14.Dual.Penalty
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C14.Dual.Slope

/-!
# Lift cost via local penalty bundle and put

Use

    dist(bar X, Y) = len Y - t * len X + 2 gap(bar X, Y)

to express lift cost by a single put, on the penalty bundle. Also
shows the infimum is attained.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open HeckeWeil.AR ShaFiniteness Stage
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] (v : A.Place) {t : ℝ} {B : A.Bundle}

private theorem dist_formula (ht : 0 ≤ t) (Y : (v.RL t B).DCut) (X : B.DCut) :
    dist (v.dspec t B X) Y =
      len Y - t * len X + 2 * gap (v.dspec t B X) Y := by
  have h : dist (v.dspec t B X) Y = d1 (v.dspec t B X) Y :=
    (d1_toDual (OrderDual.ofDual (v.dspec t B X)) (OrderDual.ofDual Y)).symm
  rw [h, d1, gap, gap, inf_comm Y, v.len_dspec, max_eq_left ht]
  ring

private theorem objective (hv : v.n = 1) (ht : 0 ≤ t) (Y : (v.RL t B).DCut)
    {X : B.DCut} (hx : B.DGood X) :
    dist (v.dspec t B X) Y + 2 * B.fee X =
      len Y - 2 * (t / 2 * len X - (v.penalty t B Y).fee X) := by
  rw [dist_formula v ht, v.fee_penalty t B Y hx, hv]
  ring

private theorem exists_penalty (hv : v.n = 1) (ht : 0 ≤ t) (Y : (v.RL t B).DCut) :
    ∃ X, B.DGood X ∧ dist (v.dspec t B X) Y + 2 * B.fee X =
        len Y - 2 * (v.penalty t B Y).put (t / 2) := by
  obtain ⟨X, hx, h⟩ := (v.penalty t B Y).exists_fee_put (t / 2)
  rw [v.dgood_penalty] at hx
  exact ⟨X, hx, (objective v hv ht Y hx).trans (congrArg (len Y - 2 * ·) h)⟩

theorem liftQuote_eq_put (hv : v.n = 1) (ht : 0 ≤ t) (Y : (v.RL t B).DCut) :
    liftQuote v t B Y = len Y - 2 * (v.penalty t B Y).put (t / 2) := by
  apply le_antisymm
  · obtain ⟨X, hx, h⟩ := exists_penalty v hv ht Y
    exact (liftQuote_le _ _ _ _ hx).trans_eq h
  · apply le_liftQuote
    intro X hx
    rw [objective v hv ht Y hx]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (((v.dgood_penalty t B Y X).mpr hx).le_put _) (by norm_num)) _

theorem exists_eq_liftQuote (hv : v.n = 1) (ht : 0 ≤ t) (Y : (v.RL t B).DCut) :
    ∃ X, B.DGood X ∧ dist (v.dspec t B X) Y + 2 * B.fee X = liftQuote v t B Y := by
  rw [liftQuote_eq_put v hv ht]
  exact exists_penalty v hv ht Y

end OAI.NumberTheory.BSD.C14
