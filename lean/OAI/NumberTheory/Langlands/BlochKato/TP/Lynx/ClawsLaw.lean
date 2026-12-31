module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Arithmetic
public import OAI.NumberTheory.Langlands.BlochKato.Price.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Paw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.WhiskersAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Full

/-!
# Arithmetic pricing room
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price

/-- There is a price room realizing both the scalar price and the coupling to
the arithmetic category, with exact (width-scaled) rank prices. -/
def Claws : Prop :=
  ∀ {X : Type} {p : Tensor.Price X ℚ}, p.Law .trivial →
    ∀ {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C] [TensorMeasured C]
      {x y : X} {w : ℝ}, x ≠ y → 0 < w → Peak.Full C p x y w →
      ∃ D, Quote p D ∧ Nonempty (Marked C w D x y) ∧
        Rank.Occurs (C := arithmetic C) (arithmeticRank C) y x w D.profile

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
