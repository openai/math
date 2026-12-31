module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer

/-!
# Coefficient size estimates
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

def Ounce (U : ℕ → Coef) : Prop := QP' (fun n => Real.log (Nat.card (U n)))

lemma weight_qp : QP' (fun n => (Scale.weight n).toReal) := by
  simp_rw [Scale.weight, ENNReal.toReal_ofReal (inv_nonneg.mpr (unit_pos _).le)]
  growth unfold [unit, q] [huge_N]

lemma Ounce.wt {U} (h : Ounce U) :
    QP' (fun n => (Scale.weight n).toReal * Real.log (Nat.card (U n))) := by
  unfold Ounce at h
  growth [weight_qp,h,huge_N]

lemma log_card_pair (m : ℕ) [NeZero m] :
    Real.log (Nat.card (Coef.pair m)) = 2 * Real.log m := by
  change Real.log (Nat.card (J m)) = _
  rw [J.nat_card, Nat.cast_pow, Real.log_pow]
  norm_num

lemma ounce_dark : Ounce dark := by
  unfold Ounce
  rw [show (fun n => Real.log (Nat.card (dark n))) = _ from
    funext fun n => log_card_pair (mg n)]
  growth [qp_logM,huge_N]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
