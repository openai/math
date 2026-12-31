module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Moving boxes along trajectories

Hypotheses for the symbol estimates of `Sym`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

open scoped Accelerate FastAdditive

@[expose] public noncomputable section

set_option autoImplicit false

open Function Set MeasureTheory

/-- L¹ mass bounded on the interval up to the allowed loss. -/
def Mass (G : Gauge) (b : ℋ (ℝ → ℝ)) (s t : ℋ ℝ) : Prop :=
  Ev (IntervalIntegrable b volume s t) ∧ G.Dom (∫ r in uIcc s t, |b r|) 1

/-- Infinitesimal (strictly smaller than 1) in gauge `G`. -/
abbrev OdeTiny {F : Type*} [Norm F] (G : Gauge) (x : ℋ F) : Prop :=
  ¬ G.Dom (1 : ℋ ℝ) ‖x‖

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward propagator bounded up to allowed losses. -/
def PropSmall (G : Gauge) (A : ℋ (ℝ → E →L[ℝ] E)) (s t : ℋ ℝ) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
    G.Dom (prop A u r) 1

/-- Linearized coefficient along trajectory from `(s,x)`. -/
abbrev jacPath (v : ℝ → E → E) (s : ℝ) (x : E) :=
  fun r => fderiv ℝ (v r) (flow v s r x)

end

variable {P E ι J : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E J]

/-- A forward propagator bound in moving boxes of widths |w|:
for every intermediate interval oriented like s→t, `prop` sends the
initial box to the final one up to allowed losses (entrywise statement). -/
def BoxProp (G : Gauge) (A : ℋ (ℝ → E →L[ℝ] E))
    (w : ℋ (ℝ → J → ℝ)) (s t : ℋ ℝ) : Prop :=
  ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∀ u : ℋ ℝ, Ev (u ∈ uIcc s r) →
    ∀ i j, G.Dom (Axes.coord i (prop A u r (axis E j)) * w u j) (w r i)

/--
Moving-box hypotheses for nonlinear transport by velocity v(p,r,x),
along reference trajectories z.

* Parameter costs c; variable state costs d (reciprocal box widths);
  variable time cost τ.
* Joint symbol bound on velocity in state widths, at rate τ.
* Drift bound (first and higher derivatives) in parameters and state
  with rate b of bounded L¹ mass (instead of τ), modulo a pure state-linear
  part.
* Propagator bound between moving boxes (no monotonicity of d needed).
-/
structure BoxField (G : Gauge) (k : ℕ∞)
    (v : ℋ (P → ℝ → E → E)) (p : ℋ P) (z : ℋ (ℝ → E)) (s t : ℋ ℝ)
    (c : ℋ (ι → ℝ)) (d : ℋ (ℝ → J → ℝ)) (τ : ℋ (ℝ → ℝ))
    (m : Mask ι := ⊤) : Prop where
  joint (r : ℋ ℝ) (_ : Ev (r ∈ uIcc s t)) (i : J) :
    G.Sym k (fun q : P × ℝ × E => Axes.coord i (v q.1 q.2.1 q.2.2))
      (p, r, z r) (Sum.elim c (Sum.elim (fun _ => τ r) (d r))) (τ r / d r i) m.left
  space : ∃ b : ℋ (ℝ → ℝ), Mass G b s t ∧
    ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → ∃ L : ℋ (E →L[ℝ] E), ∀ i : J,
      G.Drift k (fun q : P × E => Axes.coord i (v q.1 r q.2 - L q.2))
        (p, z r) (Sum.elim c (d r)) (b r / d r i) m.left
  prop : BoxProp G (fun r => fderiv ℝ (v p r) (z r)) (fun r i => (d r i)⁻¹) s t

/-! ### Utilities for passing to subintervals -/

variable {s t r u x : ℋ ℝ}

theorem mem_of_subinterval (hr : Ev (r ∈ uIcc s t)) (hu : Ev (u ∈ uIcc s t))
    (hx : Ev (x ∈ uIcc r u)) : Ev (x ∈ uIcc s t) := /-impl-/ by
  evt [hr, hu, hx]
  exact uIcc_subset_uIcc hr hu hx

theorem mem_of_prefix (hr : Ev (r ∈ uIcc s t)) (hu : Ev (u ∈ uIcc s r)) :
    Ev (u ∈ uIcc s t) :=
  mem_of_subinterval (.all left_mem_uIcc) hr hu

theorem mem_between_left (hr : Ev (r ∈ uIcc s t)) (hu : Ev (u ∈ uIcc r t)) :
    Ev (r ∈ uIcc s u) := /-impl-/ by
  evt [hr, hu]
  rw [mem_uIcc] at *
  grind

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
