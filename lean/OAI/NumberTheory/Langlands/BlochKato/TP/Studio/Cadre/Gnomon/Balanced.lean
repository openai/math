module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Globe.Radio
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Swatch

/-! # Balance requirement for the globe action -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} {G : ℕ → Globe}

/-- Expense bound for lever with respect to the rectangular gauges. -/
structure Balanced (g : D.Gnomon G) (P : D.Pigment) : Prop where
  rates (i j) : (G i).rate = (G j).rate
  lever (i m : ℕ) [NeZero m] (a : ℝ) (L : ℕ) (d : ℕ →₀ Pole K) (H : ℝ) (hH : 2 ≤ H) :
    let e := d + Finsupp.single i (Pole.pin K ((G i).leverFee a L • Pin.H))
    Scale.Expense D.E (P.low m d) (P.low m e)
      (g.run i (Coef.pair m) ((G i).lever a L)) (H^1000) (boxVol D.b e / H)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon
