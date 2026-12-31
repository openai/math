module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI

/-!
# Radial spectral multipliers

In addition to the scalar Laplacian multiplier theorem of `SpectralAPI`,
`RadialAPI` supplies templates with an adjustable scale. Useful for
instance with low-, high- and band-pass filters (`principal_lam_scale`).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped ContDiff

/-- Frequency profile with `λ` the full spacetime weight, `t` the time
frequency, and scale parameter `d`. -/
def lamProfile (m : ℝ) (f : ℝ × ℝ × ℝ → ℂ) (d t l : ℝ) : ℂ :=
  l ^ m • f (l / d, t / l, l⁻¹)

class RadialAPI : Prop where
  principal_lapOp [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    {b : Budget} {A : Hy ℝ} {m : ℝ} {f : Hy (ℝ → ℝ → ℂ)}
    (hf : LapSymbol b A m f) :
    Principal b A m (lapOp (I := I) f)
      (fun _ p => f (-p 0) (space p ⬝ᵥ space p) • 1)

  coherent_lapOp {I : Type} [Fintype I] (f : ℝ → ℝ → ℂ)
    (hf : ∀ z, Continuous (fun t => f t z)) : Coherent (lapOp (I := I) f)

  principal_lam_profile [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    (m n : ℝ) {f : ℝ × ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : ∃ R : ℝ, ∀ x y : ℝ, R < x → R < y → ∀ z, f (x, z) = f (y, z))
    (hl : 0 < n → ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 < x → x < r → ∀ z, f (x, z) = 0)
    (hh : n < 0 → ∃ R : ℝ, ∀ x : ℝ, R < x → ∀ z, f (x, z) = 0)
    {d : Hy ℝ} (hd : Ev (0 < d)) :
    Principal .base (d ^ (-n)) (m + n)
      (MatOp.diag (fun q : CIdx × I => lamProfile m f d (tau q.1.1) (lam q.1)))
      (fun _ p => lamProfile m f d (-p 0) (Real.sqrt (p ⬝ᵥ p)) • 1)

export RadialAPI (principal_lam_profile)

variable [RadialAPI] [HPeriod] {I : Type} [Fintype I] [DecidableEq I]

theorem principal_lam_scale (m : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : ∃ z : ℂ, ∃ R : ℝ, ∀ x : ℝ, R < x → f x = z)
    (hl : 0 < m → ∃ r : ℝ, 0 < r ∧ ∀ x, 0 < x → x < r → f x = 0)
    (hh : m < 0 → ∃ R : ℝ, ∀ x, R < x → f x = 0)
    {d : Hy ℝ} (hd : Ev (0 < d)) :
    Principal .base (d ^ (-m)) m
      (MatOp.diag (fun q : CIdx × I => f (lam q.1 / d)))
      (fun _ p => f (Real.sqrt (p ⬝ᵥ p) / d) • 1) := by
  have main := principal_lam_profile (I := I) 0 m (f := fun z => f z.1)
    (hf.comp contDiff_fst)
    (by
      obtain ⟨z, R, h⟩ := hc
      exact ⟨R, fun x y hx hy _ => (h x hx).trans (h y hy).symm⟩)
    (fun hn => by
      obtain ⟨r, hr, h⟩ := hl hn
      exact ⟨r, hr, fun x hx hr _ => h x hx hr⟩)
    (fun hn => by
      obtain ⟨R, h⟩ := hh hn
      exact ⟨R, fun x hx _ => h x hx⟩)
    hd
  simpa only [lamProfile, Real.rpow_zero, one_smul, zero_add] using main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
