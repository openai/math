module

public import OAI.NumberTheory.Langlands.Donor.Cyclo

/-!
# Absorbing cyclotomic action in the inertia
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

class Absorption : Prop where
  /-- A Frobenius with trivial cyclotomic action always exists. -/
  frobenius {p : Nat.Primes} (ω : MotionEval K p) :
    ∃ z : TimeGroup K, z.1.toAdd = Real.log (p : ℕ) ∧ z ∈ ω.stab ∧
      ∀ (x : AlgClosure ℚ) (k : ℕ), x ^ ((p : ℕ)^k) = 1 → TimeGroup.gal K z x = x
  /-- Arbitrary unit action in the inertia. -/
  inertia (d : Donor K) (a : ℤ_[d.p]ˣ) :
    ∃ g : K, (1, g) ∈ d.ω.stab ∧ d.chi g = a

variable {K} [Absorption K]

noncomputable def MotionEval.donor {p} (ω : MotionEval K p) : Donor K :=
  let z := (Absorption.frobenius ω).choose
  let h := (Absorption.frobenius ω).choose_spec
  ⟨p, ω, z, h.1, h.2.1, h.2.2⟩

end OAI.NumberTheory.Langlands
