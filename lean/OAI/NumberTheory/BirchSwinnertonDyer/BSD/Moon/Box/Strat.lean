module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred

/-!
# Stratified lisse objects
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Moon.Box

variable {X Y : Land} {A B C : Box X}

/-- On every integral test, lisse over some dense open. -/
def StratLisse (A : Box X) : Prop :=
  ∀ ⦃Y : Land⦄ (f : Y ⟶ X), AlgebraicGeometry.IsIntegral Y.scm →
    ∃ (Z : Land) (i : Z ⟶ Y), Op i ∧ AlgebraicGeometry.IsIntegral Z.scm ∧
      (pull (i ≫ f) A).Lisse

theorem Lisse.strat (h : A.Lisse) : A.StratLisse :=
  fun Y f hf => ⟨Y, 𝟙 _, Op.id Y, hf, h.pull (𝟙 _ ≫ f)⟩

theorem StratLisse.pull (h : A.StratLisse) (f : Y ⟶ X) : (pull f A).StratLisse :=
  fun _ g => h (g ≫ f)

theorem StratLisse.imp (a : A.StratLisse)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X), (Box.pull f A).Lisse → (Box.pull f B).Lisse) :
    B.StratLisse := by
  intro Y f hf
  obtain ⟨Z, i, hi, hz, ha⟩ := a f hf
  exact ⟨Z, i, hi, hz, h _ ha⟩

theorem StratLisse.imp₂ (a : A.StratLisse) (b : B.StratLisse)
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X),
      (Box.pull f A).Lisse → (Box.pull f B).Lisse → (Box.pull f C).Lisse) :
    C.StratLisse := by
  intro Y f hf
  obtain ⟨Z, i, hi, hz, ha⟩ := a f hf
  obtain ⟨W, j, hj, hw, hb⟩ := b (i ≫ f) hz
  exact ⟨W, j ≫ i, hj.comp hi, hw, h (j ≫ i ≫ f) (ha.pull j) hb⟩

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
