module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Balanced
import Mathlib.Tactic.Linarith

/-! # Sharper expense for the globe action -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {G : ℕ → Globe}

/-- Expense bound for lever with respect to the rectangular gauges. -/
structure Early (g : D.Gnomon G) (P : D.Pigment) : Prop where
  rates (i j) : (G i).rate = (G j).rate
  lever (i m : ℕ) [NeZero m] (a : ℝ) (L : ℕ) (d : ℕ →₀ Pole K)
    (H r : ℝ) (hH : 2 ≤ H) (hr : H^200 ≤ r) :
    let e := d + Finsupp.single i (Pole.pin K ((G i).leverFee a L • Pin.H))
    Scale.Expense D.E (P.low m d) (P.low m e)
      (g.run i (Coef.pair m) ((G i).lever a L)) r (boxVol D.b e / H)

theorem Early.balanced {g : D.Gnomon G} {P : D.Pigment} (h : g.Early P) : g.Balanced P :=
  ⟨h.rates, fun i m _ a L d H hH =>
    h.lever i m a L d H _ hH (pow_le_pow_right₀ (by linarith) (by decide))⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon
