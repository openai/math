module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Vacuum

/-!
# Scalar lamp input
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Aura

variable (A : Aura K)

/-- Scalar test module of unit length and its window realization. -/
structure Lamp where
  thin : ∀ (m : ℕ) [NeZero m], ℝ → Set (A.D.scalar m)
  good : A.D.Oiled thin
  X : Type
  [add : AddCommGroup X]
  [modu : Module A.Z.R X]
  scope : Window (good.gauge.ball A.T) X
  one : A.Z.length X = 1

attribute [instance] Lamp.add Lamp.modu

def lampOf
    (hv : A.D.Vertical)
    (hz : ∀ (m : ℕ) [NeZero m], A.E.length (A.D.scalar m) = ENNReal.ofReal (Real.log m))
    {P : ∀ (m : ℕ) [NeZero m], ℝ → Set (A.D.scalar m)}
    (h : A.D.Oiled P) : A.Lamp where
  thin := P
  good := h
  X := (h.gauge.ball A.T).Quotient
  scope := (h.gauge.ball A.T).quotientWindow
  one := A.D.vacuum A.T hv hz _ (h.gauge.ball A.T).quotientWindow

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
