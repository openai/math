module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette

/-!
# Recovery estimate

Supplying: issue can be billed, recover intake from bill
up to a small ambiguity measured in length. The estimate
holds for every family of valid issues.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter
open TP Studio Scale

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open scoped ENNReal

def Offers (E : Point) {Y Z V : Type} [AddCommGroup Y] [Module E.R Y]
    [AddCommGroup Z] [Module E.R Z] [AddCommGroup V] [Module E.R V]
    (valid : Y → Prop) (read : Y →ₗ[E.R] Z)
    (bill : Y →ₗ[E.R] V) (ε : ℝ≥0∞) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module E.R W] (s : W →ₗ[E.R] Y),
    (∀ w, valid (s w)) →
    (∀ w, bill (s w) = 0) →
    bitRate E (read.comp s) ≤ ε

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ}
  (g : Gazette K E p) (T : Zoom E)
  {I : Type} [Fintype I]

def Supplies (J : Finset ℕ) (x z : ℕ) (v : g.Medium I) (t : g.Medium MonoT)
    {V : NNReal → Type} [∀ D, AddCommGroup (V D)] [∀ D, Module T.target.R (V D)]
    (bill : ∀ D, g.Issue T I →ₗ[T.target.R] V D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : ℝ, 0 < e ∧ ∀ᶠ d in atTop, ∀ᶠ D in atTop,
    Offers T.target (g.Valid T J z v t) (g.intake T x d e) (bill D) (ENNReal.ofReal ε)

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
