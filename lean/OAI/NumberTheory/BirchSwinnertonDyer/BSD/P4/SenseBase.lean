module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TT

/-!
# Sensor parameters
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 P3

/-- Refined twist of a sensor (pole at p uses refined phase durations). -/
abbrev STw (p : Nat.Primes) (I : Type) := LegTwist I (RefinedPole p) Seam Leg

/-- Parameters of a word/projective-matrix sensor. The reserved axis is zero. -/
@[ext] structure Sense (R : Realization) (p : Nat.Primes) (I : Type) where
  /-- Coefficient exponent (mod p^n). -/
  n : ℕ
  /-- Axis labels and support. -/
  B : AxBlock (Refinement.Axis 0) I

namespace Sense

variable {R : Realization} {p : Nat.Primes} {I J K : Type}
variable (S : Sense R p I) (B : AxBlock (Refinement.Axis 0) J) (n : ℕ)

/-- Change block. -/
abbrev withB : Sense R p J := ⟨S.n,B⟩

/-- Change coefficient exponent. -/
abbrev withN : Sense R p I := ⟨n,S.B⟩

@[simp] theorem n_withB : (S.withB B).n = S.n := rfl
@[simp] theorem B_withB : (S.withB B).B = B := rfl
@[simp] theorem n_withN : (S.withN n).n = n := rfl
@[simp] theorem B_withN : (S.withN n).B = S.B := rfl

@[simp] theorem withB_B : S.withB S.B = S := rfl
@[simp] theorem withN_n : S.withN S.n = S := rfl

@[simp] theorem withB_withB (D : AxBlock (Refinement.Axis 0) K) :
    (S.withB B).withB D = S.withB D := rfl

@[simp] theorem withN_withN (m) : (S.withN n).withN m = S.withN m := rfl

theorem withB_withN : (S.withB B).withN n = (S.withN n).withB B := rfl

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
