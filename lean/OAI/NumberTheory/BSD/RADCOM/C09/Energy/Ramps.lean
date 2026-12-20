module

public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation

/-!
# Analytic interface to the packet energy proof

Ramps here are centered, reflected at zero. The even ramps have no
shift at zero; their second derivatives are symmetric pairs of point
masses away from zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

/-- Ramp sum on first and second prime powers over the prime set `S`.

The sums are locally finite.
-/
def ramps (S : Set Nat.Primes) (b : Nat.Primes → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' p : S, ∑ j ∈ Finset.Icc 1 2,
    let y := (j : ℕ) * logPrime p
    logPrime p * Real.exp (-y/2) * b p j * max (|x| - y) 0

/-- Difference bound up to bounded oscillations. -/
def Coarse (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * (1 + |x-y|)

/-- Normalized power traces in the cases `j=1` and `j=2` we use. -/
def pairTrace (tr : Nat.Primes → ℤ) (p : Nat.Primes) (j : ℕ) : ℝ :=
  let t : ℝ := tr p / Real.sqrt p.val
  if j = 1 then t else t^2 - 2

/-- Leading ramps up to bounded oscillations + Lipschitz errors.
Analytic input on zeta and on the elliptic L-function respectively. -/
structure RampLaw (tr : Nat.Primes → ℤ) (a : ℕ) : Prop where
  scalar (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (fun _ _ => 1) x -
      4 * (Real.exp (x/2) + Real.exp (-x/2)))
  elliptic (S : Set Nat.Primes) (h : Sᶜ.Finite) :
    Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2)

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
