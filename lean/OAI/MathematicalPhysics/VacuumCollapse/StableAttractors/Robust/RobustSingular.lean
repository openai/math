module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Ray and wave stability under node perturbations

Hypotheses for robust propagation ([V], L2) and higher-level estimates.
We formulate the axis singularity locally at any spacetime point `p`.
Assume power convergence of principal coefficients. For their derivatives
and all lower coefficients we accept an inverse-distance loss toward one
timelike axis (`Spine`). This condition need only hold in the monad of
`p`; different axes can be used at different points. In the regular regions
(with power convergence even of these quantities) one may use a straight
line with matching tangent at `p`.

Here `¬ K.Lo 0` means power small, i.e. dominated by a strictly negative
power of the large scale. We test at varying points converging to `p`,
subtracting the reference value at **the same point** as the perturbed
one, not its limit. For the surgery application the perturbation of the
potential needn't obey these bounds; we use a comparison system with
reference potential restored.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Wave

/-- Asymptotically a path normal to the slice at `p`. Specify the velocity (negative shift). -/
structure Spine (p : X 4) (v : X 3) (z : ℋ (ℝ → X 3)) : Prop where
  has (t : ℋ ℝ) : Cv t (p 0) → Cv (z t) (X.tail p)
  vel (t : ℋ ℝ) : Cv t (p 0) → Cv (deriv z t) v
  reg (t : ℋ ℝ) : Cv t (p 0) → Ev (CAt 2 z t)
  acc (t : ℋ ℝ) : Cv t (p 0) → ordinary.Dom (deriv (deriv z) t) 1

/-- Soft distance. -/
def wrad (k : ℝ) (z : ℝ → X 3) (x : X 4) : ℝ :=
  k⁻¹ + ‖X.tail x - z (x 0)‖

/-- Local error bound with a spine loss. -/
def NodeBound (K : Scale) (D : ℋ (Set (X 4))) (v : X 4 → X 3)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℋ (X 4 → E)) : Prop :=
  ∀ p, ∃ z : ℋ (ℝ → X 3), Spine p (v p) z ∧
    ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x p → ¬ K.Lo 0 (wrad K.val z x • f x)

/-- Germwise power convergence. -/
def PowerOn (K : Scale) (D : ℋ (Set (X 4)))
    {E : Type} [NormedAddCommGroup E] (f : ℋ (X 4 → E)) (F : X 4 → E) : Prop :=
  ∀ p, ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x p → ¬ K.Lo 0 (f x - F x)

/-- Similar condition through first derivatives with a spine loss.
When comparing metrics, the velocity field `v` is minus shift of
the reference. -/
structure FieldContrast (K : Scale) (D : ℋ (Set (X 4))) (v : X 4 → X 3)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (F : X 4 → E) : Prop where
  power : PowerOn K D f F
  node : NodeBound K D v (fun x => fderiv ℝ f x - fderiv ℝ F x)

variable {ι : Type} [Fintype ι]

/-- Compare `a` to a fixed equation `L` on a domain. No regularity implied. -/
structure Contrast (K : Scale) (D : ℋ (Set (X 4)))
    (a : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop where
  wp (p : X 4) (x : ℋ (X 4)) : Ev (x ∈ D) → Cv x p →
    ¬ K.Lo 0 ((a x).p - (L x).p)
  node : NodeBound K D (fun p => -(L p).p.d)
    (fun x => (fderiv ℝ a.wp x - fderiv ℝ L.wp x, (a x).low - (L x).low))

/-- Fixed reference equation, extended to the whole cylinder. -/
structure Reference (k : ℕ) (L : LinearEq ι) : Prop where
  smooth : COn k L Set.univ
  per : ∀ t, Torus.Per (slice L t)
  good : ∀ x, (L x).p.Good

/-- Varying compact interval in a fixed bounded set. -/
structure Window (I : ℋ (Set ℝ)) : Prop where
  compact : Ev (IsCompact I)
  interval : Ev (Set.OrdConnected I)
  bd : ∃ C : ℝ, Ev (∀ t ∈ I, |t| ≤ C)

/-- Quantitative admissibility conditions. -/
structure Cost (K : Scale) (k : ℕ) (I : ℋ (Set ℝ))
    (a : ℋ (LinearEq ι)) : Prop where
  smooth : Ev (COn k a {x | x 0 ∈ I})
  per : Ev (∀ t ∈ I, Torus.Per (slice a t))
  symm : Ev (∀ x, x 0 ∈ I → ∀ i j, (a x).p.c i j = (a x).p.c j i)
  poly (x : ℋ (X 4)) : Ev (x 0 ∈ I) → ∀ w : List (Fin 4), w.length ≤ k →
    K.Modt (pds w a x)

/-- Main hypotheses for robust convergence. -/
structure Singular (K : Scale) (I : ℋ (Set ℝ))
    (a : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop where
  window : Window I
  ref : Reference 101 L
  cost : Cost K 5 I a
  contrast : Contrast K {x | x 0 ∈ I} a L

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
