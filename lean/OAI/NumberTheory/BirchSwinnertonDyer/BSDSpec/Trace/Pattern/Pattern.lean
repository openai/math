module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.Basic


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

open Abelian Filter MeasureTheory

/-- Log product of primes. -/
def cost (R : Finset Nat.Primes) : ℝ := ∑ p ∈ R, Real.log p.val

section Estimates

variable {H : Type} [CommGroup H] [Fintype H]

def Fits (τ target actual : ℝ) : Prop := |actual - target| ≤ τ * target

def generated {r : ℕ} (u : Fin r → H) : Subgroup H :=
  Subgroup.closure (Set.range u)

open scoped Classical in
/-- After discarding the places with exceptional patterns, every coset
count is within relative error τ of N|J|/|H|. -/
def QuotientOK (W : H → ℝ) (N τ : ℝ) (A : Finset H) (J : Subgroup H) : Prop :=
  ∀ x : H, Fits τ (N * Nat.card J / Nat.card H)
    (∑ j : J, if x * j.val ∈ A then 0 else W (x * j.val))

def Estimates (W : H → ℝ) (N X : ℝ) (m : ℕ) (δ τ : ℝ) : Prop :=
  ∃ A : Finset H,
    (A.card : ℝ) ≤ X ^ (-δ / 2) * Nat.card H ∧
    ∑ a ∈ A, W a ≤ X ^ (-δ / 2) * N ∧
    ((Nat.card H : ℝ) ≤ X ^ (1/2 - δ) → A = ∅) ∧
    (∀ a ∉ A, Fits τ (N / Nat.card H) (W a)) ∧
    -- For r large enough, failure fraction ≤ X^{-1/2}
    ∀ r : ℕ, 4 ≤ (r : ℝ) * τ * δ →
      ({u : Fin r → H |
        ¬ (Nat.card (generated u) ≤ m^r ∧ QuotientOK W N τ A (generated u))}.ncard : ℝ)
        ≤ X ^ (-(1/2) : ℝ) * (Nat.card H : ℝ)^r

end Estimates

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]

section General

variable {K : Type} [Field K] [NumberField K] (F : Frame K)
  (kc : IntermediateField K (AlgebraicClosure K))
  (x : F.V → S) (μ : Measure S)

/-- Sample of retained places. No need to specify fixed omissions: the
window avoids any such places for all large X. -/
def sample (Ω : Set S) (X : ℝ) (R : Finset Nat.Primes) : Set F.V :=
  {v | (F.q v : ℝ) ∈ Set.Icc X (2*X) ∧ F.p v ∉ R ∧ x v ∈ Ω}

/-- Count N_a. -/
def count (Ω : Set S) (X : ℝ) (R : Finset Nat.Primes)
    {H : Type} [CommGroup H] (π : Galois K →* H) (a : H) : ℝ :=
  {v ∈ sample F x Ω X R | π (F.frob v) = a}.ncard

/-- Expected total count N. -/
def mainTerm (Ω : Set S) (X : ℝ) : ℝ := μ.real Ω * X / Real.log X

/-- Uniform estimates for simultaneous prescription: β and the threshold do
not depend on the extension or omitted primes. We allow δ up to 1 for the
second range. -/
def Simultaneous : Prop :=
  ∀ Ω : Set S, 0 < μ Ω → μ (frontier Ω) = 0 →
  ∀ m : ℕ, 0 < m → ∀ δ ∈ Set.Ioo (0:ℝ) 1, ∀ τ ∈ Set.Ioo (0:ℝ) 1,
  ∃ β > (0:ℝ), ∀ᶠ X in atTop,
    ∀ R, cost R ≤ X^β →
    ∀ (H : Type) [CommGroup H] [Fintype H],
    (Nat.card H : ℝ) ≤ X ^ (1-δ) → (∀ a : H, a^m = 1) →
    ∀ π : Galois K →* H,
    Function.Surjective π → IsOpen (π.ker : Set (Galois K)) →
    kc ⊓ IntermediateField.fixedField π.ker = ⊥ →
    (∀ v, F.p v ∉ R → F.inertia v ≤ π.ker) →
      Estimates (count F x Ω X R π) (mainTerm μ Ω X) X m δ τ

end General

variable (F : Frame ℚ) (kc : IntermediateField ℚ (AlgebraicClosure ℚ))
  (x : F.V → S) (μ : Measure S) {k : ℕ}

abbrev Signs (k : ℕ) := Fin k → ℤˣ

/-- No squareclass relation over kc. -/
def Independent (d : Fin k → ℤ) : Prop :=
  ∀ s : Finset (Fin k), s.Nonempty → ¬ IsSquare (∏ i ∈ s, (d i : kc))

def Excludes (R : Finset Nat.Primes) (d : Fin k → ℤ) : Prop :=
  ∀ p : Nat.Primes, p ∉ R → p.val ≠ 2 ∧ ∀ i, ¬ (p.val : ℤ) ∣ d i

/-- There is a sample prime with this symbol pattern. -/
def Occurs (Ω : Set S) (X : ℝ) (R : Finset Nat.Primes)
    (d : Fin k → ℤ) (a : Signs k) : Prop :=
  ∃ v ∈ sample F x Ω X R, ∀ i, legendreSym (F.p v) (d i) = a i

/-- Over ℚ, uniform symbol-prescription for open sets of positive probability. -/
def Quadratic : Prop :=
  ∀ Ω : Set S, IsOpen Ω → 0 < μ Ω →
  ∀ δ ∈ Set.Ioo (0:ℝ) 1,
  ∃ β > (0:ℝ), ∀ᶠ X in atTop,
    ∀ k : ℕ, (k : ℝ) ≤ (1-δ) * Real.logb 2 X →
    ∀ R, cost R ≤ X^β →
    ∀ d : Fin k → ℤ, Independent kc d → Excludes R d →
      ({a | ¬ Occurs F x Ω X R d a}.ncard : ℝ) ≤ X ^ (-δ/2) * 2^k ∧
      ∃ l ≤ k, k ≤ l + ⌈8/δ⌉₊ ∧
        ∃ s : Fin l → Finset (Fin k),
          Function.Surjective (fun a : Signs k => fun j => ∏ i ∈ s j, a i) ∧
          ∀ b : Signs l, Occurs F x Ω X R (fun j => ∏ i ∈ s j, d i) b

/-- Prime 1 mod 4 and unramified in kc. For the applications kc is Galois,
so this inertia condition gives unramifiedness independently of prolongation. -/
def Eligible (p : Nat.Primes) : Prop :=
  p.val % 4 = 1 ∧ ∀ v, F.p v = p → F.inertia v ≤ kc.fixingSubgroup

/-- First k eligible primes work: log product of exclusions is O(k log(2k))
and in particular at most X^β in the range of interest. -/
def FirstFamily : Prop :=
  ∃ (u : ℕ → Nat.Primes) (R : ℕ → Finset Nat.Primes),
    StrictMono (fun i => (u i).val) ∧
    (∀ p, Eligible F kc p ↔ p ∈ Set.range u) ∧
    (∀ k,
      let d (i : Fin k) : ℤ := (u i).val
      Independent kc d ∧ Excludes (R k) d) ∧
    (∀ᶠ k in atTop, cost (R k) ≤ 4 * (k : ℝ) * Real.log (2*k)) ∧
    ∀ β > (0:ℝ), ∀ᶠ X in atTop,
      ∀ k : ℕ, (k : ℝ) ≤ Real.logb 2 X → cost (R k) ≤ X^β

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
