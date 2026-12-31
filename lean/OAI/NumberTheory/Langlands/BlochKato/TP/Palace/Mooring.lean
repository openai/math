module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ob

/-!
# Mooring

Last-mile language for comparison.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Function

/-- Local data. The X space in the application is the temperature of Arch solutions.
`tag` reveals local data of the solution; `tie` is a predicate on a pair of local data.
Label type is independent of the vertex pair; the eligibility of a label isn't needed
here (we will use a finite edge set with labels fixed). -/
structure Mooring (E : Point) (L X : Type) [AddCommGroup X] [Module E.R X] where
  cabin : ℕ → Ob E.R
  tag (i) : X →ₗ[E.R] cabin i
  tie (i j : ℕ) (l : L) : cabin i → cabin j → Prop
  /-- At sufficiently deep parameters: prefix data. -/
  box : ℕ → NNReal → Ob E.R
  through (i d) : cabin i →ₗ[E.R] box i d

variable {R : Type} [Ring R] {Δ : Type}

/-- The peeling quotient, amplified and doubled. -/
abbrev rind {Y Z : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (Δ : Type) (q : Y →ₗ[R] Z) :
    (Δ → Bool → Y) →ₗ[R] Δ → Bool → q.range :=
  LinearMap.piMap fun _ ↦ LinearMap.piMap fun _ ↦ q.rangeRestrict

/-- Comparison on powers is an iso to peeled and gives an iso onto full with
the split kernel added. -/
def Cleaves {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (q : Y →ₗ[R] Z) (α : (Δ → X) →ₗ[R] Δ → Bool → Y) : Prop :=
  Bijective ((rind Δ q) ∘ₗ α) ∧ Bijective (α.coprod (rind Δ q).ker.subtype)

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
