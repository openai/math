module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Scene
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime

/-!
# Calibrated marker data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight
open Real (exp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
  {F : Fabric E.R (Paint K)} (s : Scene p F)

/-- Marker actions on the scene. -/
structure Music where
  G : ℕ → Globe
  A (i) : Act (G i) F (tack K i)
  clear (i) : Clear F (tack K i)
  taylor (i) : (A i).Taylor (clear i)
  jump (i) : (A i).Jump (clear i) (s.clock.lit i)
  bright (i j) : (A j).Bright (s.clock.lit i)
  comm {i j : ℕ} : i ≠ j → ∀ a b, Commute ((A i).run a) ((A j).run b)

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
