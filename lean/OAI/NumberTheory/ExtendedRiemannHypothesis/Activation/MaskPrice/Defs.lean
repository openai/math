module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs

/-!
# Normalized pressure over centered labels

For applications of the mask bounds to classical data (sensors, probes).
The input of each mask is a genuine signal on labels; all rows are those
introduced by the masks themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L α : Type} [CommRing R] [Field K] [Finite α]

/-- Bose system applying a family of masks to genuine signals.
The base classical data is `V` (always with implicit centering). -/
abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))

/-- Pressure less dummy costs (including base). A real number when labels
are nonempty, scale positive, and all masks have profile negative at zero;
otherwise may use the dummy value `0` from `EReal.toReal`. -/
def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal

end OAI.NumberTheory.ExtendedRiemannHypothesis
