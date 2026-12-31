module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Lens

/-! # Fine families for generic lenses -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

open SmoothBranching

def JetsAgree (k : ℕ) (f g : V 2 → ℝ) (x : V 2) : Prop :=
  ∀ j ≤ k, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x

/-- Variation spanning edge jets: order four at one point, and order three at
two distinct points simultaneously. Chart tests, with `R s v` the scalar radial
variation in direction `v`, in source stereo chart `s`. -/
structure Rich {E : Type} (R : Bool → E → V 2 → ℝ) : Prop where
  reg (s v x) : ContDiffAt ℝ 4 (R s v) x
  one (s x f) : ContDiffAt ℝ 4 f x → ∃ v, JetsAgree 4 (R s v) f x
  pair (s r : Bool) (x y : V 2) :
    (sph.stereo s).symm x ≠ (sph.stereo r).symm y →
    ∀ f g, ContDiffAt ℝ 3 f x → ContDiffAt ℝ 3 g y →
      ∃ v, JetsAgree 3 (R s v) f x ∧ JetsAgree 3 (R r v) g y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conditions at a chart winner of one Lens in a parameter family.
For all source variations and all parameter variations in the E coordinates,
the time variation minus slope paired with angle variation is a nonzero
multiple of edge variation. For a source variation (moving on one edge),
the latter is zero.
-/
structure WaveAt (F : ℝ × E → Lens) (p : ℝ × E) (R : E → V 2 → ℝ)
    (s t : Bool) (x : V 2) : Prop where
  angle : ContDiffAt ℝ 5 (fun z => (F z.1).X s t z.2) (p,x)
  time : ContDiffAt ℝ 5 (fun z => (F z.1).T s z.2) (p,x)
  slope : ContDiffAt ℝ 5 (fun z => (F z.1).P s t z.2) (p,x)
  immersion : ∀ v,
    fderiv ℝ ((F p).X s t) x v = 0 → fderiv ℝ ((F p).P s t) x v = 0 → v = 0
  legendre : ∀ᶠ z in 𝓝 (p,x), ∀ u,
    fderiv ℝ ((F z.1).T s) z.2 u = (F z.1).P s t z.2 ⬝ᵥ fderiv ℝ ((F z.1).X s t) z.2 u
  variation : ∃ m : V 2 → ℝ, ContDiffAt ℝ 4 m x ∧ m x ≠ 0 ∧
    ∀ v : E, ∀ᶠ y in 𝓝 x,
      fderiv ℝ (fun q => (F q).T s y) p (0,v) -
      (F p).P s t y ⬝ᵥ fderiv ℝ (fun q => (F q).X s t y) p (0,v)
      = m y * R v y

/-- A template for the genericity argument, on an open set of parameters
`(b, p)`. For each lens we have the rich variations of the edge, and for
each winner we have the associated first variation formula and local
regularity.

In the construction, y (two boost parameters) need only be fixed at the
center of their disk here; we use stability for moving a little in y later. -/
structure Fine (F : ℝ × E → Lens) (region : Set (ℝ × E)) : Prop where
  isOpen : IsOpen region
  sound (p) : p ∈ region → (F p).Sound
  near (p) : p ∈ region → Near (𝓝 p) F (F p)
  wave (p) : p ∈ region → ∃ R : Bool → E → V 2 → ℝ, Rich R ∧
    ∀ s t x, (F p).Winner s t x → WaveAt F p (R s) s t x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens
