module

import Mathlib.MeasureTheory.Integral.Bochner.Set

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Stair
public import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Pairing a stair
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]
  {k l : ℕ}


namespace Stair

open NumberTheory.Langlands
open Set MeasureTheory

variable [Ranked L] [CutOK L] (f : Stair L k)

lemma pair_ind (x : L) :
    f.score.pair (.ind x) = ∑ i ∈ Finset.range k, rk (f.rung (i+1) ⊓ x) := by
  let g (t : ℝ) := rk (x ⊓ f.score.ge t) - if t ≤ 0 then rk x else 0
  obtain ⟨h,p⟩ : Integrable g ∧ f.score.pair (.ind x) = ∫ t, g t :=
    Score.pair_ind_by_layer (f.bounded.l2.l1) x
  have int (n : ℕ) : (∫ t in Ioc (0:ℝ) n, g t) =
      ∑ i ∈ Finset.range n, rk (f.rung (i+1) ⊓ x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have d : Disjoint (Ioc (0:ℝ) n) (Ioc (n:ℝ) (n+1)) :=
        disjoint_left.mpr fun _ hlo hhi => hhi.1.not_ge hlo.2
      have e : EqOn g (fun _ => rk (f.rung (n+1) ⊓ x)) (Ioc (n:ℝ) (n+1)) := by
        intro t ht
        have ht' : 0 < t := lt_of_le_of_lt (by positivity) ht.1
        have q : ⌈t⌉₊ = n+1 := (Nat.ceil_eq_iff (by omega)).mpr (by simpa using ht)
        simp [g, ht'.not_ge, ge_score, q, inf_comm]
      rw [Nat.cast_succ, ← Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg n) (by linarith),
        setIntegral_union d measurableSet_Ioc h.integrableOn h.integrableOn, ih,
        setIntegral_congr_fun measurableSet_Ioc e, setIntegral_const, Real.volume_real_Ioc,
        Finset.sum_range_succ]
      simp

  rw [← int, p]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro t ht
  rcases le_or_gt t 0 with h0|h0
  · simp [g,h0,ge_score,(show ⌈t⌉₊ = 0 by simpa using h0),f.zero]
  · have hk : (k:ℝ) < t := not_le.mp (fun h => ht ⟨h0,h⟩)
    simp [g,h0.not_ge,ge_score,f.tail (Nat.lt_ceil.mpr hk), rk_bot]

end Stair

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
