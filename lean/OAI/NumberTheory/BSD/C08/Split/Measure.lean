module

public import OAI.NumberTheory.BSD.C08.Slot.JointDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split
open HeckeWeil.AR ShaFiniteness Stage Stage.Obj

variable {C : ShaFiniteness.Stage}

/-- A finite measurement, with values. -/
structure Measurement (X : C.Obj) (L : ℕ) (K : Type) where
  /-- Outcome projectors. -/
  p : Fin L → (X ⟶ₒ X)
  /-- Pairwise orthogonal idempotents. -/
  ortho : Ortho p
  /-- Completing the identity. -/
  total : ∑ i, p i = 1
  /-- Displayed values. -/
  val : Fin L → K

/-- Ordered pairs among seven vertices. -/
abbrev E7 := {e : Fin 7 × Fin 7 // e.1 ≠ e.2}

variable [C.Tensor] [C.Full] {T : C.Obj} {K : Type} [Group K] [MetricSpace K] {L : ℕ}

/-- Compatibility with a vertex colouring, up to error δ. -/
def Compatible (val : Fin L → K) (δ : ℝ) (y : E7 → Fin L) : Prop :=
  ∃ u : Fin 7 → K, ∀ e : E7, dist (val (y e)) ((u e.1.1)⁻¹ * u e.1.2) ≤ δ

/-- Span of simultaneous outcome cells with compatible values has small codimension. -/
def Good7 (M : Measurement (T ⊗ₒ T) L K) (δ α : ℝ) : Prop :=
  ∀ (X : C.Obj), X.vol = 1 → ∀ (s : Fin 7 → Slot T X) (hs : Slot.Joint s),
    1 - α ≤ len (⨆ y, ⨆ (_ : Compatible M.val δ y), ⨅ e : E7,
      (hs.pair e.1.1 e.1.2 e.2).cut (M.p (y e)).range)

end OAI.NumberTheory.BSD.C08.Split
