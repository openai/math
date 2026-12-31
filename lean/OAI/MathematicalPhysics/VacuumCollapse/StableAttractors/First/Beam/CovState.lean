module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfBeam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfPrice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovEvolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

/-!
# State for the beam evolution

Interface to [V] D1. A field of slot coefficients (finite) depending on
time. We treat this as a spacetime packet by spatial Fourier synthesis.
Thus white and deterministic estimates work unchanged. The Duhamel map
`march` solves for the state, in a central time interval, returning a
periodic solution frame. Integrals use total linear extensions.

See `StateAPI`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

open Torus Stat
open scoped ComplexConjugate

@[expose] section

abbrev Track (M : ℕ) := ℝ → Slot M → ℂ
abbrev Audio := Polar → ℂ

variable {M : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

/-- Beam synthesis. -/
def castRow (b : Slot M → X 4 → E) : Track M →ₗ[ℝ] (X 4 → E) where
  toFun f z := ∑ i, f (z 0) i • b i z
  map_add' f g := by
    ext
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r f := by
    ext
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

-- Keep defeq checks from unfolding into the Slot enumeration.

attribute [local irreducible] Finset.sum in
lemma castRow_run (b : Slot M → X 4 → E) (f : Track M) :
    castRow b f = fun z => ∑ i, f (z 0) i • b i z := rfl

/-- Basic spatial Fourier synthesis. -/
def chorus : Track M →ₗ[ℝ] (X 4 → Audio) :=
  castRow fun i z j => if i.2 = j then phase i z else 0

end

variable {M : ℕ}

/-- Spatial Fourier analysis. -/
def listen (M : ℕ) : (X 4 → Audio) →ₗ[ℝ] Track M :=
  Hamel.extend (fun u t i => fc (fun y => u (X.cons t y) i.2) (k i)) CPer

open Real in
/-- Time fold (periodic, identity on [-2.8, 2.8]). In the tangent half-angle
formula `tan(t/2) = sin t / (cos t + 1)`, regularize the denominator near
the pole. -/
def reel : ℝ → ℝ :=
  fun t => 2 * arctan (sin t / (cos t + 1 + expNegInvGlue (cos 2.8 - cos t)))

/-- Folded Duhamel propagator. -/
def march (g : Gen M) (s : ℝ) : Track M →ₗ[ℝ] Track M :=
  Hamel.extend (fun f t => Propagator.duh g s f (reel t)) Continuous

@[expose] section

variable {M : ℋ ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]

/-- Regular after demodulation. -/
structure Voiced (K : Scale) (b : ℋ (Slot M → X 4 → E)) (e : ℝ) : Prop where
  per : Ev (∀ i, Per (b i))
  sym (i : ℋ (Slot M)) (z : ℋ (X 4)) :
    K.g.Sym ⊤ (fun x => conj (phase i x) • b i x) z (fun _ => 1) (K.val ^ e)

/-- Synthesis row small for the low-frequency slots. -/
def High (K : Scale) (d : ℝ) (b : ℋ (Slot M → X 4 → E)) : Prop :=
  ∀ (i : ℋ (Slot M)), ¬K.Lo d (wt (k i)) →
    ∀ z : ℋ (X 4), K.Negl (b i z)

/-- Regular skew-adjoint generator, up to the allowed frequency. -/
structure Powered (K : Scale) (d : ℝ) (g : ℋ (Gen M)) : Prop where
  skew : Ev (∀ t i j, conj (g t i j) = -g t j i)
  uc (n : ℕ) : Ev (ContDiff ℝ n g)
  bd (w : List Unit) (t : ℋ ℝ) : K.Bd ((1 + w.length) * d) (op (pds w g t))

/-- Pricing the state via spacetime packet. -/
abbrev SPrice (K : Scale) (d : ℝ) (m : Mode) (e : ℝ) (f : ℋ (P → A → B → Track M)) :=
  PriceT K 0 d m e (fun p i j => chorus (f p i j))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
