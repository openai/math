module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI

/-!
Emitter station tests for chamber I, measured on its long-period seams.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open SmoothBranching.Emitter Filter
open scoped Matrix.Norms.Elementwise

/-- Emitter tests, with `p.d` the affine decay exponent and `ρ` the
contraction exponent of physical units, both per unit of cylinder time.
Period `p.P` refers to the *asymptotic* geometry: actual metrics in
normalized windows on seams converge exponentially fast to the
reference station. -/
structure Refined (ρ : ℝ) (p : Profile) (s : Station p) (gi : MatField) : Prop
    extends GoodBasic p s gi (Real.exp (-ρ * p.P)) where
  strong : s.θ < Real.exp (-ρ * p.P)
  curvature : s.Curvature true
  scale_exact : ∃ C > (0 : ℝ), ∀ n, s.L n = C * Real.exp (-ρ * p.a n)
  periodic (x : V 4) :
    s.g (tx p.P 0 + x) = Real.exp (-ρ * p.P) ^ 2 • s.g x
  sliced (x : V 4) : sp x ∈ p.D → Sliced (s.g x)
  high (x : V 4) : sp x ∈ p.D →
    Coord.TendsMetricAt 3 atTop (s.window gi) s.g x
  fast : ∃ r > (0 : ℝ), ∀ x : V 4, sp x ∈ p.D →
    TendsCAt 3 atTop (fun n : ℕ => Real.exp (r * n) • (s.window gi n - s.g)) 0 x

lemma Refined.tends {ρ : ℝ} {p : Profile} {s : Station p} {gi : MatField}
    (h : Refined ρ p s gi) (x : V 4) (hx : sp x ∈ p.D) :
    Coord.TendsMetricAt 2 atTop (s.window gi) s.g x :=
  (h.high x hx).of_le (by decide)

def Spec (ρ : ℝ) (p : Profile) (gi : MatField) : Prop :=
  ∃ s, Refined ρ p s gi

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit
