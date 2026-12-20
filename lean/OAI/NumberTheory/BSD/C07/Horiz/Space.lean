module

public import OAI.NumberTheory.BSD.C03.Lit.Power

/-!
# Unary literal coordinate space

Indices for ordinary sections in one horizontal variable at width `w`.
At scale `K D` we use dimension `powerNat w D`. For rational `w > 0`
and sufficiently divisible `D`, this is exactly the dimension of the
sections of `(K D * w) Θ`.

We also use the same type of coordinate space for jet rows (here with
real width, thus rounding genuinely enters).
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.Horiz
open Lit

@[implicit_reducible] def unarySpace (w : ℝ) : Space where
  idx D := Fin (powerNat w D)
  grade := 1
  bound := by
    obtain ⟨n, hn⟩ := exists_nat_gt w
    refine ⟨n, Eventually.of_forall fun D => ?_⟩
    rw [Fintype.card_fin, pow_one, ← powerNat_natCast]
    exact powerNat_mono hn.le D

@[simp] theorem grade_unarySpace (w : ℝ) : (unarySpace w).grade = 1 := rfl

theorem card_unarySpace (w : ℝ) (D : ℕ+) :
    Fintype.card ((unarySpace w).idx D) = powerNat w D :=
  Fintype.card_fin _

theorem rank_unarySpace (w : ℝ) {U : Ultrafilter ℕ+} (hU : (U : Filter ℕ+) ≤ dlarge) :
    (unarySpace w).rank U = max w 0 := by
  simp only [Space.rank, card_unarySpace, grade_unarySpace, pow_one]
  apply Tendsto.limUnder_eq
  apply Tendsto.mono_left _ hU
  rcases le_total w 0 with h|h
  · simp only [powerNat_eq_zero h, Nat.cast_zero, zero_div, max_eq_right h]
    exact tendsto_const_nhds
  · rw [max_eq_left h]
    exact tendsto_powerNat_div h

end OAI.NumberTheory.BSD.Horiz
