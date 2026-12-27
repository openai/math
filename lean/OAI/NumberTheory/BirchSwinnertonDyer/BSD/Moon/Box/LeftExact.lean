module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftDerived
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism

/-!
# Exactness of étale left on derived categories

Via cocartesian prism, as for right adjoint in `Prism.lean`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

open CategoryTheory.Limits

variable {X Y : Land} {p : Y ⟶ X} {i j k : ℤ}
variable {A B C : Box Y} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

theorem Exact.lm (s : Exact f g) (df : Deg i f) (hp : Et p) :
    Exact (lm hp f) (lm hp g) :=
  s.cocart df (cocartLeft ..) (cocartLeft ..) (cocartLeft ..)
    (lunit_nat ..).symm (lunit_nat ..).symm

theorem LES.lm (s : LES f g h) (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (hp : Et p) :
    LES (lm hp f) (lm hp g) (lm hp h) :=
  ⟨s.left.lm dh hp, s.middle.lm df hp, s.right.lm dg hp⟩

theorem Triangle.lm (s : Triangle f g h) (hp : Et p) :
    Triangle (lm hp f) (lm hp g) (lm hp h) :=
  s.desc (cocartLeft hp A) (cocartLeft hp B) (cocartLeft hp C)

theorem isZero_left (z : IsZero A) (hp : Et p) : IsZero (left hp A) :=
  (cocartLeft hp A).isZero z

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
