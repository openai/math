module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

/-- To present a signed Radon measure: an ordered pair μ⁺, μ⁻ of
positive measures, interpreted as their difference. For this interpretation
use in regions where both are locally finite. They needn't be mutually singular
(or globally finite). In particular equality of presentations is usually
not what is wanted; use `Mass.eval` on compact sets for comparison. -/
@[ext] structure Mass where
  pos : Measure ℂ
  neg : Measure ℂ

namespace Mass

/-- Signed value (use on Borel sets where both measures are finite). -/
def eval (ν : Mass) (K : Set ℂ) : ℝ := ν.pos.real K - ν.neg.real K

/-- Integrate against a signed measure. Only intended for functions integrable
against both measures. -/
def integral (ν : Mass) (f : ℂ → ℝ) : ℝ := (∫ z, f z ∂ν.pos) - ∫ z, f z ∂ν.neg

structure FiniteOn (ν : Mass) (s : Set ℂ) : Prop where
  pos : ∀ ⦃K⦄, IsCompact K → K ⊆ s → ν.pos K < ⊤
  neg : ∀ ⦃K⦄, IsCompact K → K ⊆ s → ν.neg K < ⊤

/-- Include a positive measure. -/
def ofMeasure (μ : Measure ℂ) : Mass := ⟨μ, 0⟩

instance : Zero Mass := ⟨ofMeasure 0⟩

instance : Add Mass := ⟨fun μ ν => ⟨μ.pos + ν.pos, μ.neg + ν.neg⟩⟩

instance : Neg Mass := ⟨fun μ => ⟨μ.neg, μ.pos⟩⟩

instance : Sub Mass := ⟨fun μ ν => μ + -ν⟩

instance : SMul ℕ Mass := ⟨fun n μ => ⟨n • μ.pos, n • μ.neg⟩⟩

instance : AddCommMonoid Mass :=
  Function.Injective.addCommMonoid (fun μ => (μ.pos, μ.neg))
    (fun _ _ h => Mass.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Scaling by a negative number reverses the roles of the two measures. -/
instance : SMul ℝ Mass := ⟨fun r μ => if 0 ≤ r then
  ⟨ENNReal.ofReal r • μ.pos, ENNReal.ofReal r • μ.neg⟩ else
  ⟨ENNReal.ofReal (-r) • μ.neg, ENNReal.ofReal (-r) • μ.pos⟩⟩

def restrict (μ : Mass) (s : Set ℂ) : Mass := ⟨μ.pos.restrict s, μ.neg.restrict s⟩

/-- Pushforward of a component of a mass. It is zero if f is not
a.e. measurable for this component, regardless of measurability for the other. -/
def mapMeasure (σ : Measure ℂ) (f : ℂ → ℂ) : Measure ℂ :=
  open scoped Classical in
  if h : AEMeasurable f σ then Measure.mapₗ (h.mk f) σ else 0

def map (μ : Mass) (f : ℂ → ℂ) : Mass :=
  ⟨mapMeasure μ.pos f, mapMeasure μ.neg f⟩

end Mass

structure HasCurvature (f : ℂ → ℝ) (ν : Mass) (s : Set ℂ := univ) : Prop where
  isOpen : IsOpen s
  locallyIntegrable : LocallyIntegrableOn f s
  finite : ν.FiniteOn s
  test : ∀ (φ : ℂ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
    (∫ z, f z * Δ φ z) = 2 * π * ν.integral φ

structure Normalized (f : ℂ → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrable f
  growth : ∃ n : ℕ, (fun R => ∫ z in closedBall 0 R, |f z|) =O[atTop] fun R => R ^ n
  decay : ∃ θ : ℝ, 0 < θ ∧
    (fun R : ℝ => ∫ z in closedBall (R:ℂ) (θ * R), |f z|) =o[atTop] fun R => R ^ 2

abbrev AEOn (f g : ℂ → ℝ) (s : Set ℂ) : Prop := f =ᵐ[volume.restrict s] g

/-- Has a harmonic representative. Primarily intended on open `s`. -/
def HasHarmonicRep (f : ℂ → ℝ) (s : Set ℂ) : Prop := ∃ g, HarmonicOnNhd g s ∧ AEOn f g s

def AtomicAt (f : ℂ → ℝ) (z : ℂ) : Prop := ∃ a : ℝ, ∃ g : ℂ → ℝ, HarmonicAt g z ∧
  f =ᶠ[𝓝 z ⊓ ae volume] fun w => a * log ‖w - z‖ + g w

def AtomicOn (f : ℂ → ℝ) (s : Set ℂ) : Prop := ∀ z ∈ s, AtomicAt f z

abbrev Atomic (f : ℂ → ℝ) : Prop := AtomicOn f univ

open Classical in
/-- Curvature atom, defined by the local decomposition (use when `AtomicAt f z`). -/
def residue (f : ℂ → ℝ) (z : ℂ) : ℝ := if h : AtomicAt f z then h.choose else 0

open Classical in
/-- Value of the regular part after subtracting `residue f z * log ‖· - z‖`
(use when `AtomicAt f z`). -/
def regular (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  if h : AtomicAt f z then h.choose_spec.choose z else 0

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
