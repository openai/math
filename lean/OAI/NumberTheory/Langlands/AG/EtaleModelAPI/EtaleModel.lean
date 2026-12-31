module

public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-! # Ordinary models of étale maps between perfect-QP schemes -/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory

public class EtaleModelAPI (k : Type) [Field k] : Prop where
  model {X Y : Space k} (hx : PerfectQP X) (hy : PerfectQP Y) {f : X ⟶ Y} (hf : Etale f) :
    ∃ (A B : Space k) (a : X ⟶ A) (b : Y ⟶ B) (g : A ⟶ B),
      IsPullback a f g b ∧ QP A ∧ QP B ∧ Etale g

end OAI.NumberTheory.Langlands.AG
