module

public import OAI.NumberTheory.BSD.C14.Cost.Defs
public import OAI.NumberTheory.BSD.C14.Box.PlaceDefs
public import OAI.NumberTheory.BSD.C14.Dual.TensorDefs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C14.Box.PlaceSpec
import OAI.NumberTheory.BSD.C14.Cost.Put
import OAI.NumberTheory.BSD.C14.Dual.PenaltyTensor
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Basic

/-!
# Cylinder invariance of local lift cost
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open HeckeWeil.AR ShaFiniteness Stage Obj AC AC.Bundle
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] (v : A.Place) {t : ℝ} {B D : A.Bundle}

variable (hv : v.n = 1)
include hv

private theorem len_left (Y : (v.RL t B).DCut) :
    len (v.dbox t B D Y ⊤) = len Y * D.rank := by
  have h := (v.penaltyLeft t B D Y).mass_eq
  rw [v.mass_penalty, mass_tens, mass_tens, v.mass_penalty, v.penalty_rank, hv] at h
  simp only [DCut.len_def, BarePlace.vol_RL, rank_tens]
  linear_combination -h

private theorem len_right (Y : (v.RL t D).DCut) :
    len (v.dbox t B D ⊤ Y) = B.rank * len Y := by
  have h := (v.penaltyRight t B D Y).mass_eq
  rw [v.mass_penalty, mass_tens, mass_tens, v.mass_penalty, v.penalty_rank, hv] at h
  simp only [DCut.len_def, BarePlace.vol_RL, rank_tens]
  linear_combination -h

variable [A.Conv] (ht : 0 ≤ t)
include ht

theorem liftQuote_dbox_top (hn : D.Neutral) (Y : (v.RL t B).DCut) :
    liftQuote v t (B ⊗ᵦ D) (v.dbox t B D Y ⊤) = liftQuote v t B Y * D.rank := by
  rw [liftQuote_eq_put v hv ht, liftQuote_eq_put v hv ht, len_left v hv,
    (v.penaltyLeft t B D Y).put_eq, ← put_law, hn.law_tens_right, Law.shift,
    Law.dirac_zero, mul_one, Law.put_amp _ D.rank_nonneg, put_law]
  ring

theorem liftQuote_dbox_top_left (hn : B.Neutral) (Y : (v.RL t D).DCut) :
    liftQuote v t (B ⊗ᵦ D) (v.dbox t B D ⊤ Y) = B.rank * liftQuote v t D Y := by
  rw [liftQuote_eq_put v hv ht, liftQuote_eq_put v hv ht, len_right v hv,
    (v.penaltyRight t B D Y).put_eq, ← put_law, hn.law_tens_left, Law.shift,
    Law.dirac_zero, mul_one, Law.put_amp _ B.rank_nonneg, put_law]
  ring

theorem liftCost_dbox_top (hn : D.Neutral) (hd : 0 < D.rank) (Y : (v.RL t B).DCut) :
    liftCost v t (B ⊗ᵦ D) (v.dbox t B D Y ⊤) = liftCost v t B Y := by
  rw [liftCost, liftCost, rank_tens, liftQuote_dbox_top v hv ht hn,
    ← mul_assoc, mul_div_mul_right _ _ hd.ne']

theorem liftCost_dbox_top_left (hn : B.Neutral) (hb : 0 < B.rank) (Y : (v.RL t D).DCut) :
    liftCost v t (B ⊗ᵦ D) (v.dbox t B D ⊤ Y) = liftCost v t D Y := by
  rw [liftCost, liftCost, rank_tens, liftQuote_dbox_top_left v hv ht hn,
    mul_left_comm t, mul_div_mul_left _ _ hb.ne']

theorem liftPrice_tens_top (hn : D.Neutral) (hd : 0 < D.rank) (Y : B.DCut) :
    liftPrice v t (B ⊗ᵦ D) (Y ⊗ᵈ ⊤) = liftPrice v t B Y := by
  rw [liftPrice, v.dspec_tens, Place.dspec_top, liftCost_dbox_top v hv ht hn hd, liftPrice]

theorem liftPrice_top_tens (hn : B.Neutral) (hb : 0 < B.rank) (Y : D.DCut) :
    liftPrice v t (B ⊗ᵦ D) (⊤ ⊗ᵈ Y) = liftPrice v t D Y := by
  rw [liftPrice, v.dspec_tens, Place.dspec_top, liftCost_dbox_top_left v hv ht hn hb, liftPrice]

end OAI.NumberTheory.BSD.C14
