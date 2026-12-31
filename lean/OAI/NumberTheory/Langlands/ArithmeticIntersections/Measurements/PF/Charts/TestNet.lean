module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts.Net
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test

/-!
# Measurability API for general depth tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts

open Filter Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac PrimeCentral Topology ENNReal

class TestNet [VerticalSystem] : Prop where
  test {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
      {N L : Type} [Finite L] [Nontrivial N] {X : Roster B N} {p : Nat.Primes}
      (S : Station X) (a : Apt N) (t : ℝ)
      {r : Reading p L} {f : Plane → ℝ} (hr : r.Valid) (hf : IsDepth f) :
    Net (X := X) (p := p) (L := L) (fun i => ((S.samples.loc p i).test a t r f).val)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Charts
