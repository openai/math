module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.SolveRadiationAPI
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Solving at the inner face — interface

Terms for ingredients of V K3.3, used in Hl4:

1. Longitudinal Fourier support. We only constrain frequency along a single
   distinguished direction; this suffices as we work with arbitrarily small
   caps and use a width tradeoff.
2. Inner-column correction. Its nonzero time harmonics have the angular
   localization needed to be written with a **single** (blended) phase times
   a smooth polylog amplitude right through the compactified boundary.
   This uses (1) and an eligibility hypothesis on the defect (`HelmReady`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory Ultra
open scoped ContDiff Topology FourierTransform FastInstances FastInstances.Normed

/-! ## Bandwidth in one variable -/

structure LowPass (δ : ℝ) (m : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ m
  compact : HasCompactSupport m
  one : ∃ ε : ℝ, δ < ε ∧ ∀ x : ℝ, |x| < ε → m x = 1

/-- Polynomial growth, frequencies in `[-δ,δ]` (cycles), tested by low-pass
convolution. -/
structure Band1 (δ : ℝ) (f : ℝ → ℂ) : Prop where
  nonneg : 0 ≤ δ
  continuous : Continuous f
  growth : ∃ n : ℕ, ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C * (1 + |s|) ^ n
  fixed {m : ℝ → ℂ} (hm : LowPass δ m) (t : ℝ) :
    ∫ s, 𝓕 m s * f (t + s) = f t

theorem Band1.mono {δ ε : ℝ} {f : ℝ → ℂ} (hf : Band1 δ f) (h : δ ≤ ε) : Band1 ε f where
  nonneg := hf.nonneg.trans h
  continuous := hf.continuous
  growth := hf.growth
  fixed hm t := hf.fixed { hm with
    one := hm.one.imp (fun _ he => ⟨h.trans_lt he.1, he.2⟩) } t

class BandTheory : Prop where
  const (c : ℂ) : Band1 0 (fun _ ↦ c)
  id : Band1 0 (fun s ↦ s)
  add {δ : ℝ} {f g : ℝ → ℂ} (hf : Band1 δ f) (hg : Band1 δ g) :
    Band1 δ (fun s ↦ f s + g s)
  mul {δ ε : ℝ} {f g : ℝ → ℂ} (hf : Band1 δ f) (hg : Band1 ε g) :
    Band1 (δ + ε) (fun s ↦ f s * g s)
  star {δ : ℝ} {f : ℝ → ℂ} (hf : Band1 δ f) : Band1 δ (fun s ↦ Star.star (f s))
  derivative {δ : ℝ} {f g : ℝ → ℝ → ℂ} {n : ℕ} {C : ℝ}
    (hf : ∀ᶠ h in 𝓝 0, Band1 δ (f h))
    (hg : ∀ᶠ h in 𝓝 0, ∀ s, HasDerivAt (fun t ↦ f t s) (g h s) h)
    (hc : Continuous (g 0))
    (hb : ∀ᶠ h in 𝓝 0, ∀ s, ‖g h s‖ ≤ C * (1 + |s|) ^ n) :
    Band1 δ (g 0)

namespace Band1

export BandTheory (const id add mul star derivative)

theorem const_mul [BandTheory] {δ : ℝ} {f : ℝ → ℂ} (hf : Band1 δ f) (c : ℂ) :
    Band1 δ (fun s ↦ c * f s) := ((const c).mul hf).mono (zero_add _).le

end Band1

/-! ## Longitudinal bandwidth -/

/-- Bandwidth in the null direction `(1,0,0,1)` of `exp(ikT) * f(x)`. -/
def ModeBand (δ : ℝ) (k : ℤ) (f : V 3 → ℂ) : Prop :=
  ∀ x, Band1 δ fun s ↦ oscK k s * f (x + s • Pi.single 2 1)

theorem ModeBand.mono {δ ε : ℝ} {k : ℤ} {f : V 3 → ℂ} (hf : ModeBand δ k f)
    (h : δ ≤ ε) : ModeBand ε k f :=
  fun x ↦ (hf x).mono h

def ph (φ : V 3 → ℝ) (k : ℤ) (f : V 3 → ℂ) (x : V 3) := oscK k (φ x) * f x

/-- Single blended phase, equal to the appropriate signed radius on each cap at
large distance, homogeneous there and in between. -/
structure BlendPhase (φ : V 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  far : ∃ R : ℝ, 0 < R ∧
    (∀ d, rad d = 1 → ∀ r ≥ R, φ (r • d) = (r / R) * φ (R • d)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ d, rad d = 1 →
      (1 - δ < d 2 → φ (R • d) = -R) ∧ (d 2 < -1 + δ → φ (R • d) = R)

def RapidOff (δ : ℝ) (f : V 3 → ℂ) : Prop :=
  ∀ d, rad d = 1 → |d 2| < 1 - δ → RightFlat fun p ↦ f (p⁻¹ • d)

theorem RapidOff.mono {δ ε : ℝ} {f : V 3 → ℂ} (hf : RapidOff δ f) (h : δ ≤ ε) :
    RapidOff ε f :=
  fun d hd hd' ↦ hf d hd (hd'.trans_le (sub_le_sub_left h 1))

/-- Smooth polylog expansion at infinity with arbitrary pole order. -/
structure Laurent (f : V 3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  far : ∃ n m : ℕ, ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ g : (ℝ × V 3) × ℝ → ℂ,
    ∀ p : ℝ, 0 ≤ p → p < p₀ → ∀ x, 1/2 < rad x → rad x < 2 →
      P1 m (fun L ↦ g ((p, x), L)) ∧
      (∀ L, ContDiffAt ℝ ∞ g ((p, x), L)) ∧
      (0 < p → p ^ n • f (p⁻¹ • x) = g ((p, x), Real.log p))

/-- Pure outgoing smooth tail (smooth after factoring out the known spherical
wave), as obtained by the Helmholtz kernel. -/
structure Outgoing (k : ℤ) (l : V 3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ l
  far : ∃ B : ℝ × V 3 → ℂ, ContDiff ℝ ∞ B ∧
    ∀ r : ℝ, 0 < r → ∀ d, rad d = 1 →
      l (r • d) = r⁻¹ • (oscK (-k) r * B (r⁻¹, d))

/-! ## Solver -/

/-- Eligibility for solving with right-hand side `ph φ k f`. The condition refers
to an existing provisional part `ph φ k c` of the mode. When we solve for a
correction `u`, the corrected `ph φ k (c + u)` solves a Helmholtz equation with
band-limited right-hand side. This is how we will get angular localization. -/
def HelmReady (φ : V 3 → ℝ) (k : ℤ) (δ : ℝ) (f : V 3 → ℂ) : Prop :=
  RapidOff δ f ∧ ∃ c : V 3 → ℂ, Laurent c ∧ RapidOff δ c ∧
    ModeBand δ k (helm k (ph φ k c) + ph φ k f)

theorem HelmReady.mono {φ : V 3 → ℝ} {k : ℤ} {δ ε : ℝ} {f : V 3 → ℂ}
    (hf : HelmReady φ k δ f) (h : δ ≤ ε) : HelmReady φ k ε f :=
  ⟨hf.1.mono h, hf.2.imp (fun _ hc => ⟨hc.1, hc.2.1.mono h, hc.2.2.mono h⟩)⟩

abbrev vSec {E : Type*} (f : V 4 → E) (t : ℝ) := fun x : V 3 ↦ f (tx t x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
