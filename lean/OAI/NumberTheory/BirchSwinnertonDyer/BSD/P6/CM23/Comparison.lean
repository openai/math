module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Zero
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.PairLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Clear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Ranks
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Comparison at rank two.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Three89 Interpolation Common

theorem goal_e : Goal X := by
  have geo' := GS.Isogenous.of_iso geo.some
  -- Compare X × F₀ and Y × E.
  have c := pairLaw.comp X Y F0 E 1 ⟨_,geo,rank_t⟩ (EC.hasPeer_zero rank_t)
    (EC.hasPeer_zero rankF0) ⟨_,iso0,rankF0⟩ geo' geom0.symm (by
      rw [rank_t, rankE, rankF0]; exact e_rank)
  exact c.goal goal_t calibration.1 via_quotient

theorem rank_order_e : X.analyticRank = 2 := goal_e.1.trans e_rank

theorem order_e : analyticOrderAt X.entireL 1 = 2 := by
  rw [X.analyticOrderAt_one, rank_order_e, Nat.cast_ofNat]

theorem sha_e : Nat.card X.Sha = 1 := by
  refine X.clear_sha e_no2 _ (goal_e.2.trans B_e) ?_
  have n : X.conductor = 64 * 17^2 := level_e
  calc
    _ < Split.A X := X.norm_leadingCoeff_additive (by rw [n]; decide)
    _ < 22 := by
      rw [Split.A, Split.root,n, div_lt_iff₀ (by positivity)]
      norm_num
      rw [show (18496:ℝ) = 136^2 by norm_num, Real.sqrt_sq (by positivity)]
      linarith [Real.pi_gt_d2]
    _ < _ := by
      rw [reg_e]
      nlinarith [lower_e, basis.2]

/-- Modulus before sign. -/
theorem abs_deriv :
    ‖iteratedDeriv 2 X.entireL 1 / 2‖ = X.period * X.regulator := by
  have h := goal_e.2
  rw [EC.leadingCoeff,rank_order_e,B_e,sha_e] at h
  norm_num at h ⊢
  exact h

/-- No nonzero rational homs across the two sides (in either direction),
tested on each component. -/
theorem no_hom (A B : EC ℚ)
    (h : A = X ∨ A = F0) (k : B = Y ∨ B = E) :
    (∀ f : A.Hom B.toAV, f = 0) ∧ (∀ f : B.Hom A.toAV, f = 0) := by
  suffices s : A.rank ≠ B.rank ∨ A.conductor ≠ B.conductor from
    ⟨A.hom_zero B s, B.hom_zero A (s.imp Ne.symm Ne.symm)⟩
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · left; rw [rank_t,X,e_rank]; decide
  · right; rw [conductorE,X,level_e]; decide
  · right; rw [conductorF0,Y,level_value_t.1]; decide
  · left; rw [rankF0,rankE]; decide

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
