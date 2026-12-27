module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ambi.Iterate

/-!
# Adjunction unit over charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

variable {f : X ⟶ Y} {d : ℕ} (v : Y.Inv p) (h : Chart d f)

include h in
theorem bieye_exists :
    ∃ η : (A : Box X) → Primary p A → (A ⟶ pull f (twist v d (K! f A))),
      (∀ A a, Cocart f (η A a) (2 * d)) ∧
      (∀ A B a b (g : A ⟶ B),
        η A a ≫ pb f (Tate v d ◁[p] km f g) = g ≫ η B b) := by
  exact Ambi.Witness.chart v h

variable {A B : Box X}

/-- A choice of unit of adjunction from compact pushforward
to twisted pullback (shift by `2 * d` understood via degrees).
No coherence in `f` is required. -/
def bieye (v : Y.Inv p) (h : Chart d f) (a : Primary p A) :
    A ⟶ pull f (twist v d (K! f A)) :=
  (bieye_exists v h).choose A a

theorem bieye_cocart (a : Primary p A) :
    Cocart f (bieye v h a) (2 * d) :=
  (bieye_exists v h).choose_spec.1 A a

@[reassoc] theorem bieye_natural (a : Primary p A) (b : Primary p B)
    (g : A ⟶ B) :
    bieye v h a ≫ pb f (Tate v d ◁[p] km f g) = g ≫ bieye v h b :=
  (bieye_exists v h).choose_spec.2 A B a b g

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
