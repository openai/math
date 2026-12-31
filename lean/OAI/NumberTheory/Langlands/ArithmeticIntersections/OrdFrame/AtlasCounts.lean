module

public import OAI.ArithmeticGeometry.Langlands.RateCounts.Counts
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Kit
public import OAI.Combinatorics.Langlands.RatApprox

/-!
# Physical labels: repetition counts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open ArithmeticGeometry.Langlands Combinatorics.Langlands

open Filter

/-- Repetition counts for an ordinary frame of multiplicity one. -/
def counts (U : UFrame ℕ) (h : U.f ≤ atTop) : RateCounts (single U h).labScale where
  count w n := scaledNat n w
  tends w := by
    refine ((tendsto_scaledNat w.2.le).mono_left h).congr fun n => ?_
    change _ = _ / (single U h).R n
    simp [single, R]
  adds := by
    rintro a b _ rfl
    exact ((eventually_scaledNat_add a.2.le b.2.le).filter_mono h).mono fun _ e => e.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
