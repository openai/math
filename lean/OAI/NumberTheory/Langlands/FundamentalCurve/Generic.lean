module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact

/-!
# Generic point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- Generic fiber as point functor. -/
def PointFunctor.generic (R : Arith) : PointFunctor R where
  D := R.G
  F := R.ηT
  rightExact := by exact R.exact.rightExact
  rank_bundle _ _ := by rfl

namespace Point

/-- The generic point, given by rank on generic fibers. -/
def generic (R : Arith) : Point R where
  coord := R.rk
  isPoint := ⟨PointFunctor.generic R, fun _ => rfl⟩

variable {R : Arith} {x : Point R}

@[simp] theorem generic_apply (X : R.C) : generic R X = R.rk X := rfl

@[simp] theorem point_generic : (PointFunctor.generic R).point = generic R := rfl

theorem isGeneric_iff : x.IsGeneric ↔ x = generic R :=
  ⟨fun h => ext h, by rintro rfl; exact fun _ => rfl⟩

@[simp] theorem isGeneric_generic : (generic R).IsGeneric := isGeneric_iff.mpr rfl

end Point

end OAI.NumberTheory.Langlands.FundamentalCurve
