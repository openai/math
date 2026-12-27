module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Degree


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology
open Behavior

variable (B : Basin)

private theorem stamp_zero (A : AV ℚ) :
    B.pool.stamp A.toGS = 0 := by
  exact B.pool.stamp_zero _

variable {S : Finset Nat.Primes}

theorem central_av (A : AV ℚ) (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Base (R B A S) A.euler.L (1/2) A.rank A.B := by
  have := sha_finite A
  exact (germ_direct B A hs ha (stamp_zero B A)).base A.B_pos hs ha

theorem global_logarithmic_derivative (A : AV ℚ) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    Global (R B A S) A.euler.L (1/2) A.rank A.B :=
  global_of_base _ (central_av B A hs ha) hs ha

/-! ### Number fields -/

section

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem central_nf (hs : Guarded S) (ha : Entry S (A.res ℚ).toGS.primary) :
    Base (R B (A.res ℚ) S) A.euler.L (1/2) A.rank A.B := by
  have h := central_av B (A.res ℚ) hs ha
  rw [A.B_res] at h
  exact base_of_res A h

/-- Global logarithmic derivative over a number field,
via the restored potential of the Weil restriction. -/
theorem global_logarithmic_derivative_nf (hs : Guarded S)
    (ha : Entry S (A.res ℚ).toGS.primary) :
    Global (R B (A.res ℚ) S) A.euler.L (1/2) A.rank A.B :=
  global_of_base _ (central_nf B A hs ha) hs ha

theorem exists_global_nf : ∃ P, Global P A.euler.L (1/2) A.rank A.B :=
  let ⟨_,hs,ha⟩ := entry_exists (A.res ℚ)
  ⟨_,global_logarithmic_derivative_nf Basin.chosen A hs ha⟩

theorem positive_branch (hz : ZeroFree A.euler.L) :
    HasLead A.euler.L A.rank A.B :=
  let ⟨_,hs,ha⟩ := entry_exists (A.res ℚ)
  Endgame.hasLead_pos (central_nf Basin.chosen A hs ha) hz (av_pos A)

theorem absolute_comparison :
    Arriving A.euler.L (1/2) A.rank A.B ∧
    (ZeroFree A.euler.L → HasLead A.euler.L A.rank A.B) :=
  ⟨(exists_global_nf A).choose_spec.toArriving,positive_branch A⟩

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
