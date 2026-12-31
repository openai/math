module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Better

/-!
# Strict gauge correction estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical World Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L I : Type} [Fintype I]
variable {t : Tape I L (QpBar p)} {h b : I → ℝ}

/-- Gauged signal. -/
def Tape.pulse (t : Tape I L (QpBar p)) (f : I → FixedRaw p L) (i : I) : FixedRaw p L :=
  MvPolynomial.aeval f (t.gauge i)

namespace Tape.Valid

lemma stretch (ht : t.Valid h) {r : ℝ} (hr : 1 ≤ r) : t.Margin (fun i => r * h i) := by
  intro i z hz
  by_cases hs : z ∈ (t.gauge i).support
  · refine (ht.margin i z hz).trans_le (Real.exp_le_exp.mpr ?_)
    simpa [mul_sub, Finset.mul_sum, mul_left_comm r] using
      le_mul_of_one_le_left (sub_nonneg.mpr (ht.weight i z hs hz).le) hr
  · simp only [MvPolynomial.mem_support_iff, not_not] at hs
    rw [hs,norm_zero]
    exact Real.exp_pos _

variable [Engine] [Nontrivial N] [Finite L]
variable {D : Stage p N (.fixed L)} {w : World D} {x : Book N} {f : I → FixedRaw p L}

open MvPolynomial

lemma correction (ht : t.Valid h) (hb : t.Margin b) (hf : ∀ i, w.Mark x (f i) (b i)) (i) :
    w.Better x (t.pulse f i - f i ^ t.degree i) (t.degree i * b i) := by
  classical
  have hs : Finsupp.single i (t.degree i) ∈ (t.gauge i).support := by
    rw [mem_support_iff, ht.monic]
    exact one_ne_zero
  rw [pulse, (t.gauge i).as_sum, map_sum, ← Finset.sum_erase_add _ _ hs,
    aeval_monomial, ht.monic, Finsupp.prod_single_index (by simp),
    map_one, one_mul, add_sub_cancel_right]
  refine better_sum _ fun z hz => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  exact (mark_prod _ (fun j => (hf j).pow (z j))).with_coeff _
    (hb i z (Finset.mem_erase.mp hz).1)

lemma pulse_mark (ht : t.Valid h) (hb : t.Margin b) (hf : ∀ i, w.Mark x (f i) (b i)) (i) :
    w.Mark x (t.pulse f i) (t.degree i * b i) := by
  simpa using (ht.correction hb hf i).mark.add ((hf i).pow _)

lemma pulse_better (ht : t.Valid h) (hb : t.Margin b) (hf : ∀ i, w.Better x (f i) (b i)) (i) :
    w.Better x (t.pulse f i) (t.degree i * b i) := by
  simpa using (ht.correction hb (fun i => (hf i).mark) i).add ((hf i).pow (ht.pos i))

end Tape.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
