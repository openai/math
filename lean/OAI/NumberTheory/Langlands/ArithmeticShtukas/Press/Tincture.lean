module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Time
public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.TriAc

/-!
# Coefficients for footprints

The principal case: paint into a stable diagram category by including
wires, with probe over that category. The footprint value at a cell is
the positive evaluation of the realized probe diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

open _root_.CategoryTheory DG

abbrev Level (ι : Type) := ι → ℚ
abbrev Tick {ι} (d : ι → ℕ) (i j : Level ι) :=
  Probe.bundle d i ⟶ Probe.bundle d j

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

/-- Interpreting wire coefficients. -/
structure Tincture (T : DGCat.{0}) [Stable T] where
  enter : AF W.wired T.triCat.ac

namespace Tincture

variable {W} {T : DGCat.{0}} [Stable T] (R : Tincture W T)

abbrev coat (X : K) : T.Obj := T.triCat.unpack (R.enter (W.on X))

def dye {X Y} (f : W.arr X Y) : R.coat X ⟶ R.coat Y :=
  (R.enter.map (show Mor (W.on X) (W.on Y) from f)).untri

@[instance_reducible]
def paint : Paint W where
  room := T.Obj
  coat := R.coat
  dye := R.dye
  dye_aid X := congrArg Mor.untri (R.enter.map_aid (W.on X))
  dye_seq {X Y Z} f g := congrArg Mor.untri
    (R.enter.map_seq (f : Mor (W.on X) (W.on Y)) (g : Mor _ (W.on Z)))
  dye_add {X Y} f g := congrArg Mor.untri
    (R.enter.map_add (f : Mor (W.on X) (W.on Y)) g)

theorem injects (h : R.enter.Faithful) : R.paint.Injects :=
  fun X Y _ _ e => h (X := W.on X) (Y := W.on Y) (Mor.untri_inj e)

variable {ι : Type} (d : ι → ℕ)

/-- The main canvas: positive footprints. -/
@[instance_reducible]
def probed : Canvas W (Level ι) (Probe.cat ℚ d T).Obj where
  toPaint := R.paint
  see := Probe.eval ℚ d T
  add i := (Probe.eval_exact ℚ d T i).additive

@[instance_reducible]
def time : (R.probed d).Time (Tick d) where
  line r := (Probe.panel ℚ d T).map r

end Tincture

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
