module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Dagger
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate
open Abelian

section

variable {K : Type} [Field K] [NumberField K] (A : Points K)

def product (y : ℝ) : ℝ :=
  ∏ᶠ v : FinitePrime K, if (q v : ℝ) ≤ Real.exp y then A.normalized v 1 else 1

def scale : ℝ :=
  Real.exp (A.rank * Real.eulerMascheroniConstant) * 2 ^ ((A.tau : ℝ) / 2) / A.B

def ratio (y : ℝ) : ℝ := product A y / (scale A * y ^ A.rank)

def error (y : ℝ) : ℝ := y * Real.log (ratio A y)

end

structure Sharp : Prop where
  probability : IsProbabilityMeasure μ
  setup {K : Type} [Field K] [NumberField K] {A : Points K} (hA : A.IsAV) :
    (∀ y : ℝ, {v : FinitePrime K | (q v : ℝ) ≤ Real.exp y}.Finite) ∧
    0 < scale A ∧ (∀ y : ℝ, 0 < product A y) ∧ ∃! m, Marks A.euler m
  tail {K : Type} [Field K] [NumberField K] {A : Points K} (hA : A.IsAV) :
    (∃ c C : ℝ, 0 < c ∧ ∀ Y V : ℝ, 1 ≤ Y → 0 ≤ V →
      volume {y | y ∈ Set.Icc Y (Y+1) ∧ V < |error A y|}
        ≤ .ofReal (C * Real.exp (-c * Real.sqrt V))) ∧
    ∃ s : Set ℝ, volume s ≠ ⊤ ∧
      (fun y => ratio A y - 1) =O[atTop ⊓ 𝓟 sᶜ] fun y => (Real.log y)^2 / y
  one {K : Type} [Field K] [NumberField K] {A : Points K} (hA : A.IsAV) {m : ℂ → ℝ} (hm : Marks A.euler m) :
    Phases m ∧ Samples (error A) (Z m)
  joint {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
      {A : ∀ i, Points (K i)} (hA : ∀ i, (A i).IsAV) {m : ι → ℂ → ℝ} (hm : ∀ i, Marks (A i).euler (m i))
      (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    Samples (fun y i => error (A i) (y + s i)) (fun ω i => Z (m i) (ω * phase (s i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar
