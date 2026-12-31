module

public import OAI.NumberTheory.Langlands.NAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesDefs
public import OAI.NumberTheory.Langlands.Law.Realizable

/-!
# Tilt comparison property
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

variable (R : Arith)

/-- Tilt rank: gain in positive part over the kernel. -/
def tiltRank {X Y : R.C} (f : Mor X Y) : ℝ :=
  R.call 0 X - R.call 0 f.ker.obj

variable [NeutralTensor R]

/-- Tilt law on coherent objects with neutral coefficients. -/
def tiltLaw : TLaw R.C R.N := internal R.nAction R.tiltRank

/-- Comparison with neutral laws on tilt. -/
structure TiltComparison : Prop where
  compatible : Law.Compatible R.nAction R.tiltLaw
  rk {X Y : R.C} (f : Mor X Y) : R.tiltLaw.rk f = R.tiltRank f
  mass (X : R.C) : R.tiltLaw.mass X = R.call 0 X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
