module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Region
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.Path


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5

open Abelian InnerProductSpace Set Filter Metric MeasureTheory
open scoped Topology unitInterval

def right : Set ℂ := {z | 0 < z.re}

def initial : Set ℂ := {z | 1/2 < z.re}


/-- Analytic continuation along a path via coherent germs.
Locally in path time the germs are given by a common
holomorphic function (namely a representative at that time). -/
def Branch (L : ℂ → ℂ) {a b : ℂ} (γ : Path a b) (F : I → ℂ → ℂ) : Prop :=
  F 0 =ᶠ[𝓝 a] L ∧
  (∀ t, AnalyticAt ℂ (F t) (γ t)) ∧
  ∀ t, ∀ᶠ t' in 𝓝 t, F t =ᶠ[𝓝 (γ t')] F t'

structure Arrives (L : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop where
  continues : ∃ E : Set ℂ, E.Finite ∧ 0 ∉ E ∧
    ∀ {a b} (γ : Path a b), a ∈ initial →
      (∀ t, γ t ∈ rightChart \ E) → ∃ F, Branch L γ F
  reaches : ∃ a ∈ initial, ∃ γ : Path a 0,
    (∀ t, γ t ∈ rightChart) ∧ ∃ F, Branch L γ F
  leading : ∃ ε > (0:ℝ), ∀ {a b} (γ : Path a b) (F),
    a ∈ initial → b ∈ ball 0 ε → Branch L γ F →
      ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball 0 ε) ∧ (∀ z ∈ ball 0 ε, u z ≠ 0) ∧
        ‖u 0‖ = B ∧ F 1 =ᶠ[𝓝 b] (fun z => z^r * u z)

/-- If there is zero-free continuation to Re z > 0, its actual
leading coefficient is B. -/
def Positive (L : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f right →
    (∀ z ∈ right, f z ≠ 0) → EqOn f L initial →
      ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (insert 0 right) ∧ u 0 = B ∧
        ∀ z ∈ right, f z = z^r * u z

def poles (Q : ℂ → ℂ) : Set ℂ := {z | meromorphicOrderAt Q z < 0}

def Extends (F G : ℂ → ℂ) : Prop := Meromorphic G ∧ EqOn G F initial

def IsQuotient (G : ℂ → ℂ) : Prop :=
  ∃ (f g : ℂ → ℂ) (C : ℝ),
    AnalyticOnNhd ℂ f univ ∧ AnalyticOnNhd ℂ g univ ∧ (∃ z, g z ≠ 0) ∧
    (∀ z, G =ᶠ[𝓝[≠] z] f/g) ∧
    0 < C ∧ ∀ z, max ‖f z‖ ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖^2))

/-- Global continuation theorem. v is log modulus (regularized at
log singularities), Q is logarithmic derivative, m is residue
(0 off the poles). -/
structure Spectrum (L : ℂ → ℂ) (r : ℕ) (B : ℝ)
    (v m : ℂ → ℝ) (Q : ℂ → ℂ) : Prop where
  -- Modulus
  singularities (z) : Ports.Central v z (m z) (v z)
  harmonic : HarmonicOnNhd v (poles Q)ᶜ
  matches_log : EqOn v (fun z => Real.log ‖L z‖) initial
  center : m 0 = r ∧ v 0 = Real.log B
  unique (P m' : ℂ → ℝ) : Ports.Sparks P m' →
    P =ᵐ[volume.restrict initial] (fun z => Real.log ‖L z‖) →
      P =ᵐ[volume] v ∧ m' = m
  -- Logarithmic derivative
  extends_derivative : Extends (logDeriv L) Q
  wirtinger (z) : z ∉ poles Q →
    Q z = fderiv ℝ v z 1 - Complex.I * fderiv ℝ v z Complex.I
  support : poles Q = Function.support m
  simple : ∀ z ∈ poles Q, meromorphicOrderAt Q z = ((-1 : ℤ) : WithTop ℤ)
  residue (z) : Tendsto (fun w => (w-z) * Q w) (𝓝[≠] z) (𝓝 (m z : ℂ))
  analytic : AnalyticOnNhd ℂ Q (poles Q)ᶜ
  avoids : Disjoint (poles Q) initial
  sparse (t : ℂ) : (poles Q ∩ {z | z-t ∈ rightChart}).Finite
  -- Growth
  characteristic : ValueDistribution.characteristic Q ⊤ =O[atTop] fun R => R^3
  finite (R) : (closedBall 0 R ∩ poles Q).Finite
  count : (fun R => ((closedBall 0 R ∩ poles Q).ncard : ℝ)) =O[atTop] fun R => R^3
  mass : (fun R => ∑ᶠ z ∈ closedBall 0 R, |m z|) =O[atTop] fun R => R^2
  integrable : LocallyIntegrable Q
  mean : (fun R => (∫ z in closedBall 0 R, ‖Q z‖) / (Real.pi * R^2)) =O[atTop] fun R => R
  -- Continuation
  continues {a b} (γ : Path a b) : a ∈ initial →
    (∀ t, γ t ∉ poles Q) → ∃ F, Branch L γ F
  modulus {a b} (γ : Path a b) (F) : a ∈ initial → Branch L γ F →
    ∀ t, γ t ∉ poles Q → ∀ᶠ w in 𝓝 (γ t), ‖F t w‖ = Real.exp (v w)
  criterion (n : ℕ) : 0 < n →
    ((∃ G, Extends (L ^ n) G) ↔ ∀ z, ∃ k : ℤ, n * m z = k)
  quotient (n : ℕ) (G) : 0 < n → Extends (L ^ n) G → IsQuotient G

structure Outcome (L : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ L initial
  nonvanishing : ∀ z ∈ initial, L z ≠ 0
  arrives : Arrives L r B
  positive : Positive L r B
  spectrum : ∃ v m Q, Spectrum L r B v m Q

def centered {K : Type} [Field K] [NumberField K] (D : EulerProduct K) (z : ℂ) :=
  D.L (1+z)

abbrev Geometric :=
  {A : Points (AlgebraicClosure ℚ) // A.IsAV}

/-- Discrepancy rule for arrival branches. Starts on the
absolute-convergence half-plane; even allowing exclusion of
a finite set, and imposing the rule only on paths in
the chart ending off center. We do not include existence
of continuations here; see 'Arrives'. -/
def Rule (L : ℂ → ℂ) (r : ℕ) (B d : ℝ) : Prop :=
  ∃ (E : Set ℂ) (ε : ℝ), E.Finite ∧ 0 < ε ∧
    ∀ {a b} (γ : Path a b) (F), a ∈ initial →
      (∀ t, γ t ∈ rightChart \ E) → b ∈ ball 0 ε → b ≠ 0 → Branch L γ F →
        ∃ (R : ℝ) (u : ℂ → ℂ), b ∈ ball 0 R ∧ AnalyticOnNhd ℂ u (ball 0 R) ∧ u 0 ≠ 0 ∧
          F 1 =ᶠ[𝓝 b] (fun z => z^r * u z) ∧ Real.log (‖u 0‖/B) = d

def Discrepancy (δ : Geometric → ℝ) : Prop :=
  ∀ (G : Geometric) {K : Type} [Field K] [NumberField K]
    (i : K →+* AlgebraicClosure ℚ) (A : Points K), A.IsAV →
    ∀ e : (A.bc i).Hom G.val,
      (∀ {S} [CommRing S] (f), Function.Bijective (e.app (S:=S) f)) →
      ∀ (X : Arithmetic A) D, IsEuler A D →
        Rule (centered D) A.rank X.B (Module.finrank ℚ K * δ G)

/-- Absolute comparison. Also: precisely the zero function
satisfies the discrepancy equation (we do not even need to impose
isogeny invariance, Galois invariance or additivity). -/
def Absolute : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (A : Points K), A.IsAV →
    Footing A ∧ ∀ (X : Arithmetic A) D, IsEuler A D →
      Outcome (centered D) A.rank X.B) ∧
  (∀ δ, Discrepancy δ ↔ δ = 0)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P5
