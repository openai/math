module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Space
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler
public import OAI.NumberTheory.Langlands.BlochKato.Price.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Arithmetic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Full
public import OAI.NumberTheory.Langlands.Tensor.Law

/-!
# A scalar price and nearby pair occurrences
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price

/-- Compatibility with pair occurrence in a single phase space. -/
def Chime : Prop :=
  ∀ {X : Type} {p : Tensor.Price X ℚ}, p.Law .trivial →
    ∀ {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [QLinear C] [TensorMeasured C]
      {x y : X} {w : ℝ}, x ≠ y → 0 < w → Peak.Full C p x y w →
      ∃ φ : Profile k X, φ.Space Set.univ ∧
        (∀ P : Finset X, P.Nonempty → φ.width P = p.width .trivial P) ∧
        Rank.Occurs (C := arithmetic C) (arithmeticRank C) y x w φ ∧
        ∀ {u v d}, u ≠ v → 0 < d →
          Rank.Occurs (C := arithmetic C) (arithmeticRank C) v u d φ →
            Peak.Full C p u v d

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
