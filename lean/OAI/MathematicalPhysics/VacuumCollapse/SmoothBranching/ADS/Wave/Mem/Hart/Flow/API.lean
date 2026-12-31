module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.StaticAPI

/-!
# Transverse continuation, linear inverse, satellite

Reflecting proof (ADS §hmem), after the unmodulated construction.
Interface for further tuning and harmonic detuning.

* Chamber solvers: notably the nonlinear modulated branch and
  inversion at a harmonic given quantitative exclusion data.
* Also some more conclusions about the stress scalar (liftability,
  asymptotic value and secant), proximity to templates, and a
  perturbation estimate in passing to modulated chambers.

All normalizations as in `Hart.API`; see also `Hart.Static.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow

set_option autoImplicit false

@[expose] public section
noncomputable section

open Pack ZoomCalc
open scoped ComplexConjugate

section
variable [Zoom]

/-- Frequency separation and elevated projected gaps. -/
structure Guard (c : Parameters) (s : Crew) : Prop where
  freq {primary p n} : Allowed c primary p → Small c primary n → ∀ ψ,
    slipRoot * ∑ i, |n i * p.f i ψ| ≤ |p.freq n ψ|
  elevated {primary p b n ψ v} : Allowed c primary p → Test c primary p b n ψ →
    Gal ceiling v → ∀ j, sob j v ≲ₖ[haze] p.harmonicFee n ψ *
      sob j (kProj ceiling (p.harmonic primary (s.branch primary p) b n ψ v))

/-- Estimate passing from nearby uniform chamber `q` to modulated
chamber `p`. The unbounded part of the potential cancels in this change. -/
structure Perturb (s : Crew) (p q : Pairing) : Prop where
  mass {i} : i ∈ active false → ∀ ψ, p.m i ψ - q.m i 0 ≲ₖ tol
  shape {i} : i ∈ active false → ∀ ψ,
    SchwartzCap haze tol (s.branch false p i ψ - s.branch false q i 0)
  potential (b) {t} (ψ) {v} : 0 < t → t ≐ₖ[haze] 1 → SoftZ v →
    let u := s.branch false p
    let w := s.branch false q
    ∀ j, sob j (p.potential false u u b t ψ v - q.potential false w w b t 0 v)
      ≲ₖ[haze] tol * sob j v

structure Ready (c : Parameters) (s : Crew) : Prop where
  laws : CrewLaws c s
  good {primary p i} : Allowed c primary p → i ∈ present primary →
    ∀ ψ, GoodShape i (s.branch primary p i ψ)
  unmod {primary p} : Allowed c primary p → p.Uniform primary →
    Unmod primary p (s.branch primary p)
  perturb {p} : c.Distant p → ∃ f z, c.kit.Tuned f ∧ |z| ≤ c.margin ∧
    Perturb s p (c.kit.uniform f z)
  liftStress : LiftsOn (Function.uncurry (s.stress c.kit))
    ({f | c.kit.Tuned f} ×ˢ {z | |z| ≤ c.margin})
  stress {f z} : c.kit.Tuned f → |z| ≤ c.margin →
    mu * s.stress c.kit f z - Static.pressure c.kit ≺ₖ 1
  secant {f z z'} : c.kit.Tuned f → |z| ≤ c.margin → |z'| ≤ c.margin → z ≠ z' →
    mu * (s.stress c.kit f z - s.stress c.kit f z') -
      Static.pressureSlope c.kit * (z - z') ≺ₖ z - z'
  dye : Guard c s → ∃ d, DyeLaws c s d

end

class API : Prop where
  build : ∀ [Zoom], ∃ s, ∀ {c : Parameters}, c.Fits → Ready c s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Flow
