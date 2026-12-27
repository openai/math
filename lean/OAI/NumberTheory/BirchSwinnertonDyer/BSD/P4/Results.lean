module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.LieDegree


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Basin
open Common

lemma degree_zero (B : Basin) (Y : GS ℚ) [Y.IsSplitSemiAV] : B.degree Y = 0 := by
  rw [degree, B.lambda_zero, map_zero]

lemma fee_zero (B : Basin) (A : AV ℚ) : B.fee A = 0 := by
  rw [fee, B.degree_zero, B.degree_zero, mul_zero, add_zero]

end BSD.P4.Basin

namespace BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory Common P3 Paired Vol Fold Depth Potential P5
open Filter Set Real MeasureTheory InnerProductSpace
open scoped TensorProduct Topology

variable (B : Basin) (A : AV ℚ) {S : Finset Nat.Primes}

theorem torsion_volume [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    torsion B A 1 S = 2 * quota A S := by
  simpa [B.fee_zero] using torsion_volume_raw B A hs ha

/-- Marked assertion in absolute form. -/
theorem marked_central_entry [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    ∃ hg, Dyad.Acyclic (atCenter B A S hs hg) ∧
      torsion B A 1 S = 2 * quota A S ∧
      ∀ b, IsIdempotentElem b →
        Tendsto (marked B A b S) (ap 0) (𝓝 (torsion B A b S)) := by
  simpa [B.fee_zero] using marked_central_entry_raw B A hs ha

theorem regularized_limit_entry (hs : Guarded S) (A : AV ℚ) (ha : Entry S A.toGS.primary) :
    Tendsto (fun z => R B A S z - A.rank * gamma B S z)
      (ap 0) (𝓝 (log A.B)) := by
  simpa [B.fee_zero] using regularized_limit_entry_raw B hs A ha

variable {I J : Type*} [Fintype I] [Fintype J]

theorem relative_entry (hs : Guarded S) (X : I → AV ℚ) (Y : J → AV ℚ)
    (hx : ∀ i, Entry S (X i).toGS.primary)
    (hy : ∀ j, Entry S (Y j).toGS.primary)
    (hr : (∑ i, (X i).rank) = ∑ j, (Y j).rank) :
    CentralValue ((∑ i, R B (X i) S) - ∑ j, R B (Y j) S)
      (log ((∏ i, (X i).B) / ∏ j, (Y j).B)) := by
  apply relative_entry_raw B hs X Y hx hy hr
  simp [B.degree_zero]

end BSD.P4.Relative

end OAI.NumberTheory.BirchSwinnertonDyer
