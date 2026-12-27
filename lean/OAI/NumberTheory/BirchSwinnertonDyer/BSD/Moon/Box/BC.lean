module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

/-- Base change on all primary objects; the proper-base-change condition. -/
def PBC (p : Nat.Primes) {X Y : Land} (f : X ⟶ Y) : Prop :=
  ∀ ⦃A : Box X⦄, Primary p A → ∀ ⦃Z W : Land⦄
    ⦃a : W ⟶ X⦄ ⦃b : W ⟶ Z⦄ ⦃g : Z ⟶ Y⦄ (sq : PB a b f g), BC sq.w A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
