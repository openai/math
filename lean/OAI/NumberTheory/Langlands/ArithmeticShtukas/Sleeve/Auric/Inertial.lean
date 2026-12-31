module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Davit

/-!
# Effective width stations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric

open LatticeModifications Supply Emission Reservoir UpperHalfPlane
open scoped Water CloudYears

variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C]
variable {x : Auric K S A U}

/-- Specify discrepancies over the raw dial and install
the effective sleeve. -/
structure Inertial (x : Auric K S A U) extends x.Bright where
  fee (w : Width) : (x.port w).C.triCat → ℝ
  charge (w) : IsCharge (fee w)

namespace Inertial

variable (y : x.Inertial)

/-- Effective station over raw dial; homes are (widened)
exact posts. -/
def davit (w : Width) : Davit :=
  let b := (y.ship.flotilla w).bay
  { Act := b.veneer.C.triCat
    P := (x.b.dial b.veneer).price
    Coef := (Eff U (fun i => (A i).center) w).triCat
    Q := effPrice U _ w
    dial := x.dial w
    home := x.home w
    enter := b.skin.inc
    view z := b.skin.display (y.pos.slice z)
    loom := b.loom (y.pos.slice I)
    fee := y.fee w
    charge := y.charge w }

/-- Monetary control over the raw dials, coherent across widths. -/
structure Balanced : Prop where
  widens {d w : Width} : d ≤ w → ∀ v,
    y.fee w ((x.tack d w).obj v) = d.val / w.val * y.fee d v
  bounded : ∃ C : ℝ, ∀ w v, |y.fee w v| ≤ C * ((x.dial w).price I).mass v

end Inertial
