module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Tie
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tuned
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar

/-!
# The IPC criterion for the catalyst
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Filter


variable {E : Point} {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Same expression as `Studio.Raw.vol`; avoid importing raw transfer here. -/
def tray (P : Packets K) (b : ℕ → ℝ) (d : Paint K) : ℝ :=
  ∏ᶠ j, max ((P.bed b).w d j) 0 / b j

/-- Rank & compactness on rectangles of finite singleton volume. -/
def Sticker (P : Packets K) (b : ℕ → ℝ) (X : Hull E I K) : Prop :=
  ∀ d : HD I K, d.2 = 0 → (∀ j, 0 ≤ (P.hbed I b).w d j) →
  ∀ f, Draw d f → ∀ v : ℝ,
    Tendsto (fun n => tray P b (f n (I.first n))) uf.f (nhds v) →
      E.Stone (X.dot ∅ d 0) ∧ E.length (X.dot ∅ d 0) = 2 * ENNReal.ofReal v

namespace Dock

variable {U P X : Hull E I K}

/-- Spanning, clearance, rank and singleton hypotheses. -/
structure Berth (m : Dock U P X) (Q : Packets K) (b : ℕ → ℝ)
    (Use : Fabric E.R (HD I K) → Prop) : Prop extends m.Rocks Use where
  pWin : Sticker Q b P
  xWin : Sticker Q b X
  uTuned : U.spin.Tuned
  pTuned : P.spin.Tuned
  xTuned : X.spin.Tuned

end Dock
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
