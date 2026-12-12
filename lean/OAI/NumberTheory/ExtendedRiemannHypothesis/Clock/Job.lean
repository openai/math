module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Pitch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs

/-!
# Inputs to a clock job

A job corresponds to a single packet, lane and bit. It includes multiple pad signals,
one for each chunk of the possible scale range. There is only one finite window in this version
of the construction; there is no need for a separate pad per window.

This file sets up common inputs (with separate predicates for the different assumptions) for
the integral construction, tag test and peel test.
-/

@[expose] public section
noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {K : Type} [Field K]

/-- Input to a clock job with parameters `p`, over center labels `E`, with multiplier `γ`.
Ultimately `γ` will generate a power of the special prime over q. -/
structure Job (p : Params) (γ : 𝓞 K) (E : Type) extends Pitch p where
  /-- Anchor. -/
  y : E → 𝓞 K
  /-- Bit. -/
  bit : E → 𝓞 K
  /-- Pad for each chunk. -/
  pad : Fin p.B → E → 𝓞 K
  bit_idem : ∀ e, bit e * bit e = bit e

namespace Job

variable {p : Params} {γ : 𝓞 K} {E E' : Type} (j : Job p γ E)

/-- Low signal `γb + A`. -/
def low (i : Fin p.B) (e : E) : 𝓞 K := γ * j.bit e + j.pad i e

/-- Integer signal for each letter. -/
def letter : Letter p.B → (E → 𝓞 K)
  | .bit => j.bit
  | .low i => j.low i
  | .pad i => j.pad i

/-- Holdings supplied in the input. -/
def Held (T : View Plane E) : Prop :=
  T.center.HoldsOn j.Uy j.y ∧ ∀ l, T.center.HoldsOn j.Ux (j.letter l)

/-- Input log widths. Here `η` is an allowance per Low letter (log scale of `γ`). -/
def Small (η : ℝ) : Prop :=
  (∀ e, WidthLE (j.y e) p.B) ∧
    ∀ (l : Letter p.B) e, WidthLE (j.letter l e) ((p.B : ℝ) ^ 3 + l.cost * η)

/-- Output width target; only low signals charge `η`, and a correction with
many pads uses few of those. -/
def widthGoal (p : Params) (η : ℝ) : ℝ :=
  ((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200

/-- Pull back inputs along a map of labels. -/
def comap (f : E' → E) : Job p γ E' where
  toPitch := j.toPitch
  y := j.y ∘ f
  bit := j.bit ∘ f
  pad i := j.pad i ∘ f
  bit_idem _ := j.bit_idem _

@[simp]
theorem comap_letter (f : E' → E) (l : Letter p.B) :
    (j.comap f).letter l = j.letter l ∘ f := by
  cases l <;> rfl

variable {j} {η : ℝ} {T : View Plane E} {T' : View Plane E'}

theorem Small.comap (hj : j.Small η) (f : E' → E) : (j.comap f).Small η := by
  refine ⟨fun e => hj.1 _, fun l e => ?_⟩
  rw [comap_letter]
  exact hj.2 _ _

theorem Held.comap (hj : j.Held T) (f : E' → E) (hf : T.center.comap f ≤ T'.center) :
    (j.comap f).Held T' := by
  refine ⟨hj.1.pull hf, fun l => ?_⟩
  rw [comap_letter]
  exact (hj.2 l).pull hf

end Job

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
