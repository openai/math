module

public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.Matches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

/-!
# Matching the path of a prime-place evaluation along passage
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith Filter

def Relay.Paths {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    (r : Relay U A B) (T : I → PlaceTower) (T' : PlaceTower) : Prop :=
  ∀ ⦃p : Nat.Primes⦄ ⦃F : GField⦄ ⦃e : (B.prime p).Eval⦄ ⦃ι : F →+* Cp p⦄,
    B.Matches T' e ι → ∀ s : (r.prime p).Sample e,
      ∀ᶠ j in s.V.f, (A j.1).Matches (T j.1) j.2 ι

class ConstPathsAPI : Prop where
  paths {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R] [∀ i, (A i).Regular] [B.Regular]
    (r : Relay U A B) (T : PlaceTower) : r.Paths (fun _ => T) T

end OAI.NumberTheory.Langlands.Base
