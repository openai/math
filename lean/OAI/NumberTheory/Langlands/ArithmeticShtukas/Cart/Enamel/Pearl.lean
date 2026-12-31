module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wreath

/-! # Matching movers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

namespace Enamel

open Supply

variable (E : Enamel R R') {A : Tokens}

abbrev moverCar (v : R.Mover A) : Car R B.A (deg A) v.carrier v.carrier :=
  Car.mk (B.F.map (v.val ≫ₐ (tBraid ..).hom))

structure MoverMate (v : R.Mover A) (v' : ∀ i, (R' i).Mover A) : Prop where
  cross : E.Cross v.carrier (fun i => (v' i).carrier)
  mate : E.Mate cross cross (moverCar v) (fun i => moverCar (v' i))

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
