module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI

/-!
# Smooth spectral multipliers and helicity symbols

Contract `SpectralAPI`:

* the spherical analogue of spacetime Fourier multipliers (`principal_lapOp`);
* the tensor version using `csp`, for profiles supported away from the temporal
  axis and the origin (the `waveCal_` lemmas). The principal-symbol conclusions
  include also the operators multiplied by TT or helicity projectors;
* change of lane at conic spectral supports;
* properties of the helicity matrices.

See ADS XLocal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- The three symbolic properties for a multiplier (here `f` is a function of
the temporal frequency and wave frequency) and its symbol profile `g`
(evaluated in continuous covector variables). -/
structure WaveCal [HPeriod] (b : Budget) (A : Hy ℝ) (m : ℝ)
    (f : Hy (Sense → ℝ → ℕ → ℂ)) (g : Hy (Sense → ℝ → ℝ → ℂ)) : Prop where
  main : Principal b A m
    (csp (fun s k => f s (tau k))) (fun _ => waveMat g)
  tt : Principal b A m
    (projectTT ⊚ csp (fun s k => f s (tau k)))
    (fun _ p => ttMat (space p) * waveMat g p)
  hel (h : Sense) : Principal b A m
    (helOp h ⊚ csp (fun s k => f s (tau k)))
    (fun _ p => helMat h (space p) * waveMat g p)

/-- Homogeneous profile, set to zero for nonpositive second frequency. -/
def waveHom (m : ℝ) (g : Sense → ℝ → ℂ) (s : Sense) (t r : ℝ) : ℂ :=
  if 0 < r then (r ^ m) • g s (t / r) else 0

class SpectralAPI : Prop where
  principal_lapOp [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {f : Hy (ℝ → ℝ → ℂ)}
    (hf : LapSymbol b A m f) :
    Principal b A m (lapOp (I := I) f)
      (fun _ p => f (-p 0) (space p ⬝ᵥ space p) • 1)

  -- One-variable radial profiles: includes high-pass or low-pass cutoffs and Sobolev weights.
  principal_lam [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hconst : ∃ y, ∃ R : ℝ, ∀ x : ℝ, R < x → f x = y)
    (m : ℝ) {d : Hy ℝ} (hd : Ev (0 < d)) :
    Principal .base 1 m
      (MatOp.diag (fun q : CIdx × I => lam q.1 ^ m • f (lam q.1 / d)))
      (fun _ p => let r := Real.sqrt (p ⬝ᵥ p); (r ^ m • f (r / d)) • 1)

  coherent_lapOp {I : Type} [Fintype I] (f : ℝ → ℝ → ℂ)
    (hf : ∀ z, Continuous (fun t => f t z)) : Coherent (lapOp (I := I) f)

  waveCal_of_symbol [HPeriod] {b : Budget} {A : Hy ℝ} {m : ℝ}
    {f : Hy (Sense → ℝ → ℝ → ℂ)}
    (hf : ∀ s, WaveSymbol b A m (f s)) :
    WaveCal b A m (fun s t n => f s t n) f

  -- Allows variable parameters.
  waveCal_of_hom [HPeriod] {b : Budget} {A : Hy ℝ} (m : ℝ)
    {g : Hy (Sense → ℝ → ℂ)}
    (h : ∀ s (x : Hy ℝ), AllJetAt b A (g s) x)
    (hs : ∃ C : ℝ, Ev (∀ s x, C < |x| → g s x = 0)) :
    WaveCal b A m (fun s t n => (n : ℝ) ^ m • g s (t / n)) (waveHom m g)

  -- Fixed profile with a possibly non-homogeneous low order correction.
  waveCal_fixed [HPeriod] (m : ℝ) {g : Sense → ℝ → ℝ → ℂ}
    (h : ∀ s, ContDiff ℝ ∞ (fun z : ℝ × ℝ => g s z.1 z.2))
    (hs : ∃ C : ℝ, ∀ s x y, C < |x| → g s x y = 0) :
    WaveCal .base 1 m (fun s t n => (n : ℝ) ^ m • g s (t / n) (n : ℝ)⁻¹)
      (waveHom m (fun s x => g s x 0))

  coherent_cjoint (f : Sense → ℝ → ℕ → ℕ → ℂ)
    (h : ∀ s m k, Continuous (fun t => f s t m k)) :
    Coherent (cjoint (fun s l => f s (tau l)))

  -- Lane switches: exact conic spectral support at the switching end only.
  of_full_source [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {j : Lane} {X : Hy (COp I J)}
    (h : Rough b A m .F j X)
    (hs : ∃ C : ℝ, Ev (∀ q p, X.get q p ≠ 0 → lam p.1 ≤ C * tlam p.1.1)) :
    Rough b A m .T j X
  of_full_target [HPeriod] {I J : Type} [Fintype I] [Fintype J]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {i : Lane} {X : Hy (COp I J)}
    (h : Rough b A m i .F X)
    (hs : ∃ C : ℝ, Ev (∀ q p, X.get q p ≠ 0 → lam q.1 ≤ C * tlam q.1.1)) :
    Rough b A m i .T X

  helMat_mul (s t) {ξ : V 3} (h : ξ ≠ 0) :
    helMat s ξ * helMat t ξ = if s = t then helMat s ξ else 0
  helMat_herm (s ξ) : (helMat s ξ)ᴴ = helMat s ξ
  helMat_comm (s ξ f) : helMat s ξ * senseDiag f = senseDiag f * helMat s ξ
  helMat_trace (s t) {ξ : V 3} (h : ξ ≠ 0) :
    (helMat s ξ * senseMat t).trace = 1
  helMat_smul (s ξ) {r : ℝ} (h : 0 < r) : helMat s (r • ξ) = helMat s ξ
  contDiffAt_helMat (s) {ξ : V 3} (h : ξ ≠ 0) : ContDiffAt ℝ ∞ (helMat s) ξ

  ttMat_mul {ξ : V 3} (h : ξ ≠ 0) : ttMat ξ * ttMat ξ = ttMat ξ
  ttMat_herm (ξ) : (ttMat ξ)ᴴ = ttMat ξ
  ttMat_comm (ξ f) : ttMat ξ * senseDiag f = senseDiag f * ttMat ξ
  ttMat_trace (s) {ξ : V 3} (h : ξ ≠ 0) :
    (ttMat ξ * senseMat s).trace = 2
  ttMat_smul (ξ) {r : ℝ} (h : 0 < r) : ttMat (r • ξ) = ttMat ξ
  contDiffAt_ttMat {ξ : V 3} (h : ξ ≠ 0) : ContDiffAt ℝ ∞ ttMat ξ

export SpectralAPI (principal_lapOp principal_lam coherent_lapOp
  waveCal_of_symbol waveCal_of_hom waveCal_fixed coherent_cjoint
  helMat_mul helMat_herm helMat_comm helMat_trace helMat_smul contDiffAt_helMat
  ttMat_mul ttMat_herm ttMat_comm ttMat_trace ttMat_smul contDiffAt_ttMat)

namespace Rough
export SpectralAPI (of_full_source of_full_target)
end Rough

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
