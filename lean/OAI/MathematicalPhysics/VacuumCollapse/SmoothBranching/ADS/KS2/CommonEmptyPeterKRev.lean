module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterKAPI

/-!
# Elliptic interface on S² in zoom calculus

Inverse to lap+l(l+1) modulo resonance for a standard-finite spectral
label l. Exact price estimate. Also Poincaré on high modes.

Use `[KS2.SphereTheory]` for this contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set

structure RevOn [Zoom] (l : ℕ) (B : Type) [AddCommGroup B] [Module K B]
    [Prices B] [Arcs B] [Cart B] {R : Type} [Reps B R] : Prop where
  -- Differential equations
  lap_rev {f : KS2 → B} : SmoothZ f univ →
    lap (rev l f) + (l*(l+1):K) • rev l f = f - project l f
  rev_lap {f : KS2 → B} : SmoothZ f univ →
    rev l (lap f + (l*(l+1):K) • f) = f - project l f
  normal {f : KS2 → B} : SmoothZ f univ → project l (rev l f) = 0
  -- Estimates
  regular {f : KS2 → B} {r} : 0 ≤ r → RegularZ r f univ →
    RegularZ r (rev l f) univ
  smooth {f : KS2 → B} : SmoothZ f univ → SmoothZ (rev l f) univ
  price {f : KS2 → B} {q} : SmoothZ f univ → Price q f → Price q (rev l f)
  -- Linearity
  zero : rev l (0 : KS2 → B) = 0
  add {f g : KS2 → B} : SmoothZ f univ → SmoothZ g univ →
    rev l (f+g) = rev l f + rev l g
  sub {f g : KS2 → B} : SmoothZ f univ → SmoothZ g univ →
    rev l (f-g) = rev l f - rev l g
  smul {f : KS2 → B} : SmoothZ f univ →
    ∀ z : K, rev l (z • f) = z • rev l f
  -- Dependence
  liftsOn {α β : Type} [Reps α β] {f : α → KS2 → B} {s : Set α} {r} :
    LiftsOn (Function.uncurry f) (s ×ˢ univ) →
    (∀ t ∈ s, RegularZ r (f t) univ) →
    LiftsOn (fun z : α × KS2 => rev l (f z.1) z.2) (s ×ˢ univ)
  arc {f : K → KS2 → B} {r} : Arc f → (∀ t ∈ delta, RegularZ r (f t) univ) →
    Arc (fun t => rev l (f t))
  regular_param {α β : Type} [Arcs α] [KClose α] [Reps α β] {s : Set α}
      {f : α → KS2 → B} {r} :
    0 ≤ r → RegularZ r (Function.uncurry f) (s ×ˢ univ) →
    RegularZ r (fun z : α × KS2 => rev l (f z.1) z.2) (s ×ˢ univ)

class SphereTheory : Prop where
  revOn [Zoom] (l : ℕ) (B : Type) [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {R : Type} [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R] : RevOn l B
  poincare [Zoom] {f : KS2 → K} {N : K} :
    SmoothZ f univ → 0 ≤ N →
    (∀ n ∈ labels, n < N → project n f = 0) →
    N*(N+1)*(∫ᶻ x, (f x)^2 ∂kProb2) ≤ ∑ i, (∫ᶻ x, (kRderiv i f x)^2 ∂kProb2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2
