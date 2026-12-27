module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.ChartCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Bound

/-!
Cohomological dimension estimates on a line.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

public section

namespace BSD.Moon.Box

open Land

variable {p : Nat.Primes} {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {X Y : Land} {f : Y ⟶ spec k} {j : X ⟶ Y} {n : ℤ}

theorem R_le_open_ruler (v : (spec k).Inv p) (hf : IsP f) (hj : Op j)
    (miss : ¬ Function.Surjective j)
    {A : Box X} (hp : Primary p A) (ha : A.LE n) :
    (R (j ≫ f) A).LE (n + 1) := by
  exact (R_le_ac_iff _).mpr (cd_open_ruler v hf hj miss hp ha)

theorem R_le_axis (v : (spec k).Inv p)
    {A : Box (affine Unit (spec k))} (hp : Primary p A) (ha : A.LE n) :
    (R (axis Unit (spec k)) A).LE (n + 1) := by
  exact (R_le_ac_iff _).mpr (cd_axis v hp ha)

theorem R_le_isP_ac (v : (spec k).Inv p) (hf : IsP f)
    {A : Box Y} (hp : Primary p A) (ha : A.LE n) :
    (R f A).LE (n + 2) := by
  exact (R_le_ac_iff _).mpr (cd_ruler v hf hp ha)

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
