module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.PBC

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {p : Nat.Primes} {X Y Z W : Land} {f : X ⟶ Y}

/-- Proper base change. `pbc v hf hA sq : BC sq.w A`. -/
theorem pbc (v : Y.Inv p) (hf : Proper f) : PBC p f := by
  exact pbc_impl v hf

variable {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}

/-- Proper base change, cartesian formulation. -/
theorem Cart.pbc {A : Box X} {B : Box Y} {e : pull f B ⟶ A} {i}
    (he : Cart f e i) (v : Y.Inv p) (hf : Proper f)
    (hA : Primary p A) (sq : PB a b f g) :
    Cart b (shiftCart sq.w e) i :=
  (Box.pbc v hf hA sq).cart he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
