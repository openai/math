module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Pure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Purity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Finale.Finale

/-!
# Independence, principally polarized case

And the purity of rank-zero coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord

open Common CategoryTheory BSDSpec.Periods

theorem elimination : Elimination := by
  exact P6.Higher.Perennial.elimination

theorem pp {ι : Type} [Finite ι] (A : ι → AV ℚ)
    (hp : ∀ i, ∃ f : (A i).Hom (A i).dual, AV.IsPolarization f ∧ IsIso f)
    (ho : Pairwise (fun i j => Subsingleton ((A i).Hom (A j))))
    (hr : ∀ i, 0 < (A i).rank)
    (hn : ∀ i, (A i).B ≠ 0) :
    AlgebraicIndependent pureField (fun i => ((A i).B : ℂ)) := by
  rw [← P6.Higher.platePure_eq]; exact Finale.pp_plate A hp ho hr hn

theorem rank_zero (A : AV ℚ) (h : A.rank = 0) : (A.B : ℂ) ∈ pureField := by
  rw [← P6.Higher.platePure_eq]; exact Finale.rank_zero_plate A h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord
