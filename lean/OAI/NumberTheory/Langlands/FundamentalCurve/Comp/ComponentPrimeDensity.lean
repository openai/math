module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.Valid

/-!
# Splitting law for finite levels

`fc:component:frame:split`, including conjugacy independence for every
retained prime. Densities use relative-prime normalization.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Filter Topology _root_.MeasureTheory

structure Densities (A : Set Nat.Primes) (d : ℝ) : Prop where
  natural : Tendsto (fun x : ℝ =>
    (((A ∩ {p | p.val ≤ x}).ncard : ℝ) / {p : Nat.Primes | p.val ≤ x}.ncard))
    atTop (𝓝 d)
  dirichlet : Tendsto (fun s : ℝ =>
    (∑' p : A, ((p.val.val : ℝ) ^ (-s))) /
      (∑' p : Nat.Primes, ((p.val : ℝ) ^ (-s)))) (𝓝[>] 1) (𝓝 d)

variable {B : Base} {T : Tower B}

structure SplitLaw (q : LieQuotient T.K) : Prop where
  conjugacy (p) : p ∈ (T.motion q).retained →
    ∀ e e', IsConj ((T.motion q).h p e) ((T.motion q).h p e')
  weighted (C : Set q.G) (P : Set Nat.Primes) (hP : P ∈ cofinite)
    (J : Set ℝ) (hJ : J.OrdConnected) (lo : BddBelow J) (hi : BddAbove J) :
    Tendsto (fun H =>
      ∑' p : {p | p ∈ P ∧ logPrime p - H ∈ J},
        deltaPrime p * (B.P.law p).real ((T.motion q).h p ⁻¹' C))
      atTop (𝓝 (volume.real J * ((C.ncard : ℝ) / Nat.card q.G)))
  classes (C : Set q.G) (hc : ∀ a ∈ C, ∀ b, IsConj a b → b ∈ C) (P : Set Nat.Primes)
    (hP : P ∈ cofinite) :
    Densities {p | p ∈ P ∧ ∀ e, (T.motion q).h p e ∈ C} ((C.ncard : ℝ) / Nat.card q.G)

def PrimeDensity : Prop :=
  ∀ {B : Base} [B.Valid] (T : Tower B) [T.Valid] (q : LieQuotient T.K) [Finite q.G], SplitLaw q

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
