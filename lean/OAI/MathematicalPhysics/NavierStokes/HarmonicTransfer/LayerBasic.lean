module

public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Physical vortex layers

This interface for Paper II (cf. A1.4 and A19) is in physical space.
We will use it to assemble the motion on a whole slot across its
different geometric regimes. Compare the chart conventions in Sew
and the snapshot conventions in Stress.

* `Vortex` is the physical data incl. an external parameter, typically
  the tension strength.
* `Vortex.Historic` is a solution with the given incident field.
  This gives a Biot–Savart velocity and an exact stress force; at
  strength zero we require material circles.
* `Vortex.FirstVariation` asks *only* for a slot motion and a variation,
  with the force acting via the inhomogeneous term of the linearized
  equation. See “Linearized equation” below.
* Combined readings evaluate their first jet at `Slot.tau`.

Here "exact" is of course in the Col algebra; cf. "to precision"
in Paper II.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped Matrix

variable [Scale]

namespace Asymptotic.Raw

/-- Wherever used, W is tangent to parameterized circles (period
`2π`; injectivity/minimal period not needed). Materiality is described
separately by the equations for W and the weight. -/
def Rings (f : Raw) : Prop :=
  ∀ x, f.a x ≠ 0 →
    ∃ p : 𝓡 → AsymptoticVector3, Regular p ∧ p 0 = x ∧ Function.Periodic p (2 * cpi) ∧
      ∀ s, dirDerivWithin univ 1 p s = f.W (p s)

structure Frame (f : Raw) : Prop where
  rings : (Rings f)
  div (x : AsymptoticVector3) : cdiv univ f.W x = 0
  along (x : AsymptoticVector3) : dirDerivWithin univ (f.W x) f.a x = 0

end Asymptotic.Raw

section

/-- A two-parameter history (time and stress parameter) of vorticity,
tangent and root weight. -/
abbrev Vortex := (𝓡 × 𝓡) → Raw

namespace Vortex

variable (B : Set (𝓡 × 𝓡)) (H : (𝓡 × 𝓡) → AsymptoticVector3 → AsymptoticVector3)
  (τ : 𝓡 × 𝓡 → 𝓡) (L : Vortex)

/-- The equation for a piece. The forcing is τ times the string
force (Raw.force), which already includes the square of the root weight.
The incident velocity H is both divergence-free and irrotational on
the layer; we keep an extension as a globally regular field (e.g.,
by cutting off near any exterior singularity). -/
structure Evolving : Prop where
  isOpen : IsOpen B
  reg : RegularOn (Function.uncurry L) (B ×ˢ univ)
  limited : ∃ R : ℝ, ∀ p ∈ B, Function.support (L p) ⊆ Metric.closedBall 0 R
  safe : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ B, ∀ x, (L p).a x ≠ 0 → r ≤ ‖(L p).W x‖
  div : ∀ p ∈ B, ∀ x, cdiv univ (L p).ω x = 0
  ambient : RegularOn (Function.uncurry H) (B ×ˢ univ)
  harmonic : ∀ p ∈ B, ∀ x, L p x ≠ 0 →
    cdiv univ (H p) x = 0 ∧ ccurl univ (H p) x = 0
  shader : ∀ p ∈ B, Raw.Shader (H p) 1 (τ p) p.1 (fun t => L (t, p.2))

/-- Exact nonlinear stress history on an open set of times and parameters. -/
structure Historic : Prop extends Evolving B H τ L where
  frame : ∀ p ∈ B, p.2 = 0 → (Asymptotic.Raw.Frame (L p))

/-- Velocity induced by the layer. -/
def b (p : 𝓡 × 𝓡) : AsymptoticVector3 → AsymptoticVector3 := (L p).b

/-- Base data. -/
def base (s : 𝓡) : Raw := L (s, 0)

/-- First variation of vorticity. -/
def omega1 (s : 𝓡) (x : AsymptoticVector3) :
    AsymptoticVector3 := dirDerivWithin univ 1 (fun σ => (L (s, σ)).ω x) 0

/-- First variation of induced velocity. -/
def b1 (s : 𝓡) (x : AsymptoticVector3) :
    AsymptoticVector3 := dirDerivWithin univ 1 (fun σ => L.b (s, σ) x) 0

/-!
### Linearized equation

We state the two systems separately in strength zero and at first order.
Here I is a time set only. γ can depend on time and multiplies the string
force. The only variation fields required are second vorticity and velocity.
In the equation for second vorticity we use the curl formulation (so even
where we do not impose harmonicity of the velocity, we mean transport of
a *two-form*). Incident field is held fixed in the variation.
-/

structure FirstVariation (I : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (γ : 𝓡 → 𝓡) (f : 𝓡 → Raw) (δω δb : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  isOpen : IsOpen I
  reg : RegularOn (Function.uncurry f) (I ×ˢ univ)
  regB : RegularOn (fun p => (f p.1).b p.2) (I ×ˢ univ)
  regForce : RegularOn (fun p => (f p.1).force p.2) (I ×ˢ univ)
  ambient : RegularOn (Function.uncurry v) (I ×ˢ univ)
  regδω : RegularOn (Function.uncurry δω) (I ×ˢ univ)
  regδb : RegularOn (Function.uncurry δb) (I ×ˢ univ)
  limited : ∃ R : ℝ, ∀ s ∈ I,
    Function.support (f s) ∪ Function.support (δω s) ⊆ Metric.closedBall 0 R
  harmonic : ∀ s ∈ I, ∀ x, f s x ≠ 0 ∨ δω s x ≠ 0 →
    cdiv univ (v s) x = 0 ∧ ccurl univ (v s) x = 0
  div : ∀ s ∈ I, ∀ x, cdiv univ (f s).ω x = 0
  frame : ∀ s ∈ I, Asymptotic.Raw.Frame (f s)
  safe : ∃ r : ℝ, 0 < r ∧ ∀ s ∈ I, ∀ x, (f s).a x ≠ 0 → r ≤ ‖(f s).W x‖
  base : ∀ s ∈ I, Raw.Shader (v s) 1 0 s f
  divδ : ∀ s ∈ I, ∀ x, cdiv univ (δω s) x = 0
  induced : ∀ s ∈ I, δb s = NearlyInternal.cBs (δω s)
  var : ∀ s ∈ I, ∀ x, dirDerivWithin univ 1 (fun t => δω t x) s =
    ccurl univ (fun y =>
      ((f s).vel (v s) 1 y ⨯₃ δω s y) +
      (δb s y ⨯₃ (f s).ω y) + γ s • (f s).force y) x

end Vortex

/-!
## Combined readings

See Paper II A17–A19. Evaluate the first jet at a fixed stress.
Readouts can be built from solutions in which the stress is varied;
this operation combines them at the end. It will be useful that
the analytic dependence on outer trial parameters of such readouts
survives this combination.

Physical (slot) units throughout. `Vortex.combined` does not include
startup cutoff.
-/

variable [Params] [Slot.Stress]

/-- Combine value and first variation for a reading. -/
def Slot.mix {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X] (f : 𝓡 → X) :=
  f 0 + Slot.tau • dirDerivWithin Set.univ 1 f 0

/-- Combined layer velocity: `Slot.mix (fun σ => L.b (s, σ) x)`. -/
def Vortex.combined (L : Vortex) (s : 𝓡) (x : AsymptoticVector3) :=
  (L.base s).b x + Slot.tau • L.b1 s x

/-! ### Consequences of seam or part agreements -/

open scoped Topology
open Filter

section
omit [Params] [Slot.Stress]

/-- Even a germ agreement at a single time preserves readouts there. -/
def LocalAgreement (L M : Vortex) (s : 𝓡) : Prop :=
  ∀ᶠ σ in 𝓝 0, L (s, σ) = M (s, σ)

namespace LocalAgreement
variable {L M : Vortex} {s : 𝓡}

theorem base (h : LocalAgreement L M s) : L.base s = M.base s := h.self_of_nhds

theorem omega1 (h : LocalAgreement L M s) : L.omega1 s = M.omega1 s := by
  funext x
  apply dirDerivWithin_congr_near
  exact h.mono fun _ he => congrArg (fun f => f.ω x) he

theorem b1 (h : LocalAgreement L M s) : L.b1 s = M.b1 s := by
  funext x
  apply dirDerivWithin_congr_near
  exact h.mono fun _ he => congrArg (fun f => f.b x) he

end LocalAgreement
end

theorem LocalAgreement.combined {L M : Vortex} {s : 𝓡} (h : LocalAgreement L M s) :
    L.combined s = M.combined s := by
  funext x
  rw [Vortex.combined, Vortex.combined, h.base, h.b1]

end
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
