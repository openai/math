module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Stage
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.RevStage
public import OAI.NumberTheory.HeckeWeil.G.ScaleStage
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Power
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

/-!
# Casting books
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.G

/-- Pages survive stage changes, and become books on casting. -/
class Casting : Prop where
  rev {P : Type} {ν : P → ℝ} {T : Stage ν} (h : T.Paged)
    (w : T.Windows) : (T.rev w).Paged
  scaled [RescaleAPI.{1}] {P : Type} {ν : P → ℝ} {T : Stage ν} (h : T.Paged)
    (c : ℝ) : (T.scaled c).Paged
  cast {P : Type} {ν : P → ℝ} {T : Stage ν} (h : T.Paged)
    {W : Coh} [W.Core] [W.G.Linear ℚ]
    {shift : P → ℝ → W.C.Ob → W.C.Ob}
    (supply : C03.Casting.Supply (W := W) T shift) : W.Bookable

end OAI.NumberTheory.BSD.RADCOM.BookData
