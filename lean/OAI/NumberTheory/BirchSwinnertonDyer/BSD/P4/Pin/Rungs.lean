module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Freq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.XiProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot

/-! # Fundamental binomial at grid cutoffs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin

open P3 Local Common.Hodge _root_.MeasureTheory MeasureTheory

variable (p : Nat.Primes) (q : ℕ)

abbrev rindex (q : ℕ) := ((q+1 : ℕ) : ℤ)

lemma freq_rindex {θ : Phase p} (h : 0 < θ.time) :
    freq p (grid p q) θ = rindex q := by
  rw [freq_apply_eq]
  unfold grid rindex freqVal
  rw [← Phase.period]
  push_cast
  constructor <;> linarith [θ.time_mem.2]

def rung : Mist p :=
  Mist.z p ^ ((p : ℕ)^(q+1)) - p

lemma xi_dvd_rung (θ : Phase p) :
    AInf.xi p (rindex q) ∣ rung p q θ := by
  have z : AInf.zPow p (((p : ℕ)^(q+1) : ℕ) : NNRat) =
      AInf.z p ^ ((p : ℕ)^(q+1)) := by
    simpa [AInf.zPow_one] using AInf.zPow_mul_natCast p 1 ((p : ℕ)^(q+1))
  rw [Nat.cast_pow] at z
  have d := (AInf.associated_xi p (rindex q)).dvd
  rw [rindex, zpow_natCast, z] at d
  simpa [rung,rindex] using d

lemma rung_const (θ θ' : Phase p) :
    rung p q θ = rung p q θ' := by simp [rung]

def ladder : ℕ → Mist p
  | 0 => 1
  | q+1 => rung p q * ladder q

lemma xiProd_dvd_ladder (θ : Phase p) :
    AInf.xiProd p 1 (rindex q) ∣ ladder p q θ := by
  induction q with
  | zero => simp [rindex]
  | succ q ih =>
    rw [show rindex (q+1) = rindex q + 1 by unfold rindex; omega,
      ← AInf.xiProd_mul p (show 1 ≤ rindex q by unfold rindex; omega) (by omega),
      AInf.xiProd_one, ladder, mul_comm (rung p q)]
    exact mul_dvd_mul ih (xi_dvd_rung p q θ)

variable {p q}

lemma freqs_grid {θ : Phase p} (h : 0 < θ.time) {a b}
    (ha : 0 ≤ a) (hb : b ≤ grid p q) :
    freqs p a b θ ⊆ Finset.Ico 1 (rindex q) := by
  rw [freqs_apply, ← freq_rindex p q h]
  refine Finset.Ico_subset_Ico ?_ (freq_mono θ hb)
  have z := freq_mono θ ha
  rw [← grid_zero p, freq_rindex p 0 h] at z
  exact z

lemma interval_ladder {θ : Phase p} (h : 0 < θ.time) {a b}
    (ha : 0 ≤ a) (hb : b ≤ grid p q) :
    (∏ j ∈ freqs p a b θ, AInf.xi p j) ∣ ladder p q θ :=
  dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (freqs_grid h ha hb))
    (xiProd_dvd_ladder p q θ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
