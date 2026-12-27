module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.GL2
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Certificate for a generator of the nonsplit torus over Fq
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Auto

variable {q : Nat.Primes}

/-- Singer cycle via a spectral certificate. -/
def Singer (g : GL2 (ZMod q)) : Prop :=
  ∃ ζ : AlgebraicClosure (ZMod q), IsPrimitiveRoot ζ (q.val ^ 2 - 1) ∧
    algebraMap (ZMod q) _ g.mat.trace = ζ + ζ ^ q.val ∧
    algebraMap (ZMod q) _ g.mat.det = ζ ^ (q.val + 1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
