module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
import all OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.EquationCosts

/-!
# Refined cost for D (linear in height)

Modified from ReturnBounds.Heights.CostsProof.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open MvPolynomial Real OAI.NumberTheory.Transcendence PeriodBounds ReturnBounds Equations Arith
open OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc

variable {σ ι : Type} {idx : σ → ι} {e : Equations idx} {q H : ℝ}

private lemma part_degree (h : ∀ i, IntMvSize q H (e.P i)) (hq : 10 ≤ q) (i : ι) :
    ((e.lead i * e.res i).totalDegree : ℝ) ≤ q^3 := by
  refine (Nat.cast_le.mpr ((totalDegree_mul ..).trans
    (Nat.add_le_add (e.low_total i _) (degree_resultant (b := (e.P i).totalDegree)
      (e.low_total i) ?_ _ _)))).trans ?_
  · intro j
    rw [Polynomial.coeff_derivative, ← Nat.cast_add_one]
    rw [← map_natCast (C (σ := σ) (R := ℤ))]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, add_zero]
    exact e.low_total i _
  · rw [Polynomial.natDegree_derivative]
    scl only [hq, (h i).1, (show (e.univar i).natDegree ≤ _ from e.low_deg i)]

variable [Fintype σ]

private lemma part_small (h : ∀ i, IntMvSize q H (e.P i)) (hq : 10 ≤ q) (hH : q ≤ H)
    (n : (Nat.card σ : ℝ) ≤ q) (i : ι) :
    OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic (e.lead i * e.res i) (q^6*H) := by
  have hh : 10 ≤ H := hq.trans hH
  have small : OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic (e.P i) (q^2*H) := by
    refine (small_of_coeff (a := 2*H) (fun m => ?_)).mono ?_
    · rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs]
      exact ((h i).2 m).trans (by scl only [hq,hH])
    · rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
      scl only [n,hq,hH,(h i).1]
  intro A ha
  have bound : Uni.Bound (e.poly i A) 0 (q^2*H) := by
    intro z hz
    rw [eval_poly, value]
    exact small (fun j => Option.elim j z A) (disc_zero.mpr (fun
      | none => hz
      | some j => disc_zero.mp ha j))
  change ‖(aeval A).toRingHom (e.lead i * e.res i)‖ ≤ _
  have lead : ‖(aeval A).toRingHom (e.lead i)‖ ≤ bit(q^2*H) := by
    simpa only [poly, Polynomial.coeff_map, zero_mul, sub_zero]
      using! bound.coeff (e.deg i)
  rw [map_mul, as_rd, Uni.map_rd]
  exact up (bitmul lead (Uni.bitrd0 (e.deg i) (by positivity) bound))
    (by scl only [hq,hH,(Nat.cast_le (α:=ℝ)).mpr (e.low_deg i) |>.trans (h i).1])

variable [Fintype ι]

public theorem size_D (h : ∀ i, IntMvSize q H (e.P i)) (hq : 10 ≤ q)
    (hH : q ≤ H) (n : (Nat.card σ : ℝ) ≤ q) (m : (Nat.card ι : ℝ) ≤ q) :
    IntMvSize (q^4) (q^7*H) e.D := by
  have deg : (e.D.totalDegree : ℝ) ≤ q^4 := by
    refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => part_degree h hq i)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    scl only [hq,m]
  have small : OAI.NumberTheory.Transcendence.PeriodRelations.Specialization.Polydisc.Small ic e.D (q^7*H) := by
    intro A ha
    rw [D, map_prod]
    refine up (bitprod_const (fun i _ => part_small h hq hH n i _ ha)) ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    scl only [hq,m,hH]
  refine ⟨deg, fun i => ?_⟩
  have hi := small.coeff i
  rw [ic, Int.coe_castRingHom, Complex.norm_intCast, ← Int.norm_eq_abs] at hi
  exact hi.trans (by scl only [hq,hH])

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
