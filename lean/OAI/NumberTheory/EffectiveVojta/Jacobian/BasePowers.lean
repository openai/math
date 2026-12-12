module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.AugmentedDiscrepancy
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittJets
import OAI.NumberTheory.ABC.Witt.JetBasic

/-!
# Jets of base powers

At integer centers, high Frobenius powers in the base slots have constant jets.
-/

public section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

lemma eventually_cast_ne {n : ℤ} (h : n ≠ 0) : ∀ᶠ p : ℕ in atTop, (n : ZMod p) ≠ 0 :=
  (eventually_gt_atTop n.natAbs).mono fun _ hp e => h
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
      (by rwa [Int.natAbs_natCast]))

variable (p s : ℕ) {ι : Type}

lemma lastWeight_cast : (lastWeight p s : ℝ) = (p : ℝ) ^ (s - 1) := Nat.cast_pow ..

lemma deg_basePower_of_weight [NeZero s] (w : ι × Fin s → ℝ) (i : ι) :
    Deg w (lastWeight p s * w (i, 0)) (basePower p s i) :=
  (Deg.X le_rfl).pow _

lemma deg_basePower [NeZero s] (i : ι) :
    Deg (wt p) (lastWeight p s) (basePower p s i) := by
  simpa [wt] using deg_basePower_of_weight p s (wt p) i

variable [Fact p.Prime]

lemma lastWeight_pos : 0 < (lastWeight p s : ℝ) := by
  rw [lastWeight_cast]
  have hp := (Fact.out (p := p.Prime)).pos
  positivity

variable [NeZero s] (z : ι → ℤ)

lemma jet_basePower (i : ι) :
    Jet (center p s z) (lastWeight p s / 2) (basePower p s i) (z i) := by
  refine Charts.jet_value ?_ (half_lt_self (lastWeight_pos p s))
  rw [waeval_X, ← W.base_apply, center, map_intCast]

lemma eval_basePower (i : ι) : waeval (center p s z) (basePower p s i) = z i := by
  rw [(jet_basePower p s z i).waeval (by positivity), map_intCast]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
