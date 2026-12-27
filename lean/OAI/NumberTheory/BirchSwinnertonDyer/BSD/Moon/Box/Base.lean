module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FiberProper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDNoeth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ambi.Diagonal

/-!
# Smooth base change; finiteness for projective lines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

variable {f : X ⟶ Y} {A : Box X}

/-- Pushforward along the projective line preserves derived noetherian
for primary complexes. -/
theorem dNoeth_R_ruler (v : Y.Inv p) (hf : IsP f) (a : Primary p A)
    (n : DNoeth A) : DNoeth (R f A) := by
  exact Ambi.finite_push v hf a n

variable {V W : Land} {i : W ⟶ X} {g : W ⟶ V} {j : V ⟶ Y}

/-- Smooth base change: for an arbitrary morphism `f` and primary
complex on its domain, formation of derived direct image
commutes with pullback along smooth `j`. -/
theorem bc_smooth (v : Y.Inv p) (hj : SM j) (sq : PB i g f j)
    (a : Primary p A) : BC sq.w A := by
  exact Ambi.smooth v hj sq a

/-- Over smooth `f`, any cocartesian arrow between primaries
remains cocartesian after arbitrary base change. -/
theorem Cocart.shift_sm {B : Box Y} {u : A ⟶ pull f B} {k : ℤ}
    (h : Cocart f u k)
    (v : Y.Inv p) (hf : SM f) (sq : PB i g f j)
    (a : Primary p A) (b : Primary p B) :
    Cocart g (shiftCocart sq.w u) k := by
  exact Ambi.cocart_smooth h v hf sq a b

end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
