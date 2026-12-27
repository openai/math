module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Wax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadDenom

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open P2 _root_.CategoryTheory CategoryTheory Log Hol

lemma gate_pin (k : ℕ) (F) : (k • gate F).IsPin := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact (toll_pin F).smul _

variable {C : Context} (B : Bead C) {τ : ℕ}

/-- Uniform finite denominator for enacted motions, as finite support F varies. -/
lemma gate_denominator (p : Nat.Primes) (k : ℕ) (ht : Small τ) :
    ∃ d : ℕ, 0 < d ∧ ∀ F (m : B.steadyRing), m.val.Admits (k • gate F) →
      (C.R.lie p).FI (d • ((B.enact m.val τ).toFinite p).matrix) := by
  obtain ⟨d,pd,h⟩ := B.denominator p k ht
  refine ⟨d,pd,fun F m hw => ?_⟩
  rw [gate_eq,totalPole, ← Nat.cast_smul_eq_nsmul ℝ, ← Pole.uniform_smul] at hw
  have e (x : ((B.S τ).finite p ⟶ (B.S τ).finite p)) : (d • x).matrix = d • x.matrix :=
    map_nsmul (AddMonoidHom.mk' Proj.Hom.matrix Proj.Hom.matrix_add) _ _
  rw [← e]
  refine h _ _ hw ?_
  rw [Finsupp.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_right (by positivity) (tollWidth_le _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
