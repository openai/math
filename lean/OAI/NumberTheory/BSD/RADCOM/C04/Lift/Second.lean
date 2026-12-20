module

public import OAI.NumberTheory.BSD.RADCOM.C04.First.Arrow
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Delta

/-!
# Numerical data on a second ambient restriction

The right side of the transfer. Scores are divided by Λ, and lengths
by the length of the restricting cut C. In particular height costs
scale by 1/(Λ * len C); reduction durations scale like scores.
The length scaling on `restrictedDelta` is not yet included (it will be
performed by `RankCone.delta`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.Arith
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.C04.Lift
open scoped ENNReal

variable {K : NF} {ν : FinPlace K → ℝ} (A : Arith ν)

/-- Height cost on a restriction. -/
def restrictedCost (Λ : ℝ) (C : A.L) (x : Set.Iic C) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ * len C)⁻¹ * A.eht x

/-- Sector data on a restriction, before scaling lengths. -/
def restrictedDelta (Λ : ℝ) (C : A.L) : SectorData (Set.Iic C) :=
  fun p F s t x y => A.delta p F s (Λ * t) x y / Λ

end OAI.NumberTheory.HeckeWeil.AR.Arith
