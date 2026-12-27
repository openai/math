module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.LineExpr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Transfer

/-! # Approximation at a complex place -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision

public lemma approx_pin {a : ℚ} {W ε : ℝ} (ha : 0 < a)
    (F : Level) (v : IPlace F) (hε : 0 < ε) :
    let P : Expr := .atom (.pin (Cell.place F (.infinite v)).pole)
    ∃ e : Expr, (∀ m ∈ e.vars, JetOnly m) ∧
      ∀ (u : Factorial) (w), 0 < w → w ≤ W → ∀ t,
        LevelLe u a w P (t + ε) e t ∧ LevelLe u a w e t P (t - ε) := by
  obtain ⟨_,s,hm,h⟩ := (approximate v ha hε W).exists
  exact ⟨_,jets_proxy _ hm.nonempty,fun u w _ => h u w⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision
