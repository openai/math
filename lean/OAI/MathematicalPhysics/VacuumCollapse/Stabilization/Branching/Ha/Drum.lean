module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopMachine
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Reset operator and renewal rate predicate

See He (renewal), Hg (restoration; high level inverse by removing
finite-frequency effects in the wave IVP).

* `Drum.low`: inward low-pass (uses averaged smoothers); also cut to
  chamber. `high`: subtract this.
* `Drum.step`:  high-pass then homogeneous wave cycle. We work with this
  order everywhere (sometimes one may need to peel off one period).
* `Drum.Decay`: bound on powers. The rate is per unit time (exponential).
* `Drum.reset`: modified wave operator with seam smoothing term, so that
  we can control the evolution by powers of `step`. Defined on global
  fields. On each slab the modification uses the phase sampled at the
  initial endpoint, and is called `B`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Ha

open Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro

structure Drum where
  period : ℝ
  stencil : Stencil 3
  n : ℕ
  len : ℕ

namespace Drum

variable (D : Drum)

def slab : Set ℝ := Set.Icc 0 D.period

/-- Left edge of the period containing t (taking the one on the right at a seam). -/
def seam (t : ℝ) : ℝ := slabNo D.period t * D.period

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

irreducible_def lowAux (c : Shop) : Phase E →ₗ[ℝ] Phase E :=
  let S : (V 3 → E) →ₗ[ℝ] (V 3 → E) := D.stencil.avgSmoothPhys D.n D.len
  c.cutPair ∘ₗ S.prodMap S

def low (c : Shop) : Phase E →ₗ[ℝ] Phase E :=
  D.lowAux c.erase

def high (c : Shop) : Phase E →ₗ[ℝ] Phase E :=
  LinearMap.id - D.low c

end

structure Good (c : Shop) : Prop where
  period : 0 < D.period
  out : D.stencil.Inward c.out
  inner : D.stencil.Inward (c.inner 0)

def χ (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 3 * t / D.period)

def gate {E : Type} [AddCommGroup E] [Module ℝ E] :
    Ground E →ₗ[ℝ] Ground E :=
  LinearMap.pi fun t => D.χ t • LinearMap.proj t

variable {I : Type} [Fintype I] (l : Machine I) (c : Shop)

def step : Module.End ℝ (Phase (I → ℝ)) :=
  l.cycle c 0 D.period ∘ₗ D.high c

/-- Bound powers, from level s to level t. For s < 20 only test on
level 20 states (where the operator is well-defined as monodromy
with high-pass-insert), measured in level s. -/
def Decay (s t rate C : ℝ) : Prop :=
  ∀ (n : ℕ) ⦃x : Phase (I → ℝ)⦄ ⦃A : ℝ⦄,
    (c.state 20 0).mem x → Phase.gauge s x A →
    Phase.gauge t ((D.step l c ^ n) x) ((C * Real.exp (rate * (n * D.period))) * A)

def echo : Phase (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  l.solve c 0 D.period ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ D.low c

/-- The slab smoothing term. -/
def B : Phase (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  (l.op ∘ₗ D.gate - D.gate ∘ₗ l.op) ∘ₗ D.echo l c

/-- Its all-time counterpart, using the phase encountered at each seam. -/
def portrait : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  LinearMap.pi fun t =>
    LinearMap.proj (t - D.seam t) ∘ₗ D.B l c ∘ₗ Ground.trace (D.seam t)

/-- The reset-modified wave operator on all-time fields. -/
def reset : Ground (I → ℝ) →ₗ[ℝ] Ground (I → ℝ) :=
  l.op - D.portrait l c

/-- All-time solution. -/
structure Response (s : ℝ) (f u : Ground (I → ℝ)) : Prop where
  wave : (Wave s Set.univ).mem u
  fits : c.FitsOn Set.univ u
  smooth : u.Class 2 Set.univ
  eqn : ∀ t, Set.EqOn (D.reset l c u t) (f t) c.out

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
