module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Plate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Trial.Kit

/-!
# Trial model
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory P4 P3 P3.Odd P5 Trial Log Real

variable (R : Realization) [R.World]

abbrev trialObs : Obs (Raw R.A) where
  Sensor := Nat.Primes × ℕ
  D _ := R.sat.RAb
  see s := R.eye s.1 s.2
  unit s := eyeUnit s.1 s.2
  unit_pos _ := eyeUnit_pos _ _
  Test := ℝ
  tests v := {s | s.1.val ≤ v + 2 ∧ s.2 ≤ ⌈exp v⌉₊}
  testSize := exp

/-- Kit on test-axis names. Backgrounds are uniform at every place;
an external increase in the iteration conventionally goes at 2. -/
abbrev kit (P : Primary) : Kit (Raw R.A) where
  toObs := R.trialObs
  Axis := ℝ
  Pair x y := x ≠ y
  Supp x y _ _ f := f.over (R.live {x,y})
  Bg := Backdrop
  mass := Backdrop.mass
  size := Backdrop.size
  bump := Backdrop.bump
  r := Fintype.card P.obj.ι / R.b
  band x := R.archBands x P.obj.ι
  V x b a s t z := R.sheet x P b a s t z.1 z.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
