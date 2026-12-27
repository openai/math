module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Terms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.FundLimit

/-!
# Funding sharp insertion

`fund` uses subquadratic prices and, if `cash`, denominator control.
`drain` brings in operators already tame at the efficient ordinary plot rate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open Log P2

variable (R : Realization) (cash : Bool)

theorem trust_nonempty : Nonempty (Trust R cash) := by
  exact trust_provision R cash

def fund : Plot (Metal R) := (trust_nonempty R cash).some.L

theorem fund_tame {α : Type} {b : Budget α} {x} :
    (fund R cash).Tame b x ↔ Terms R cash b x := (trust_nonempty R cash).some.tame

instance : (fund R cash).HasPoints := (trust_nonempty R cash).some.points

theorem fund_complete : Complete (fund R true) (tested R) :=
  (trust_nonempty R true).some.complete rfl

@[instance_reducible] def drain : PlotHom R.plot (fund R cash) :=
  .of (vein R) (trust_nonempty R cash).some.accepts

@[instance_reducible] def refund : PlotHom (fund R true) (fund R cash) :=
  .relax fun h =>
    have k := (fund_tame R true).mp h
    (fund_tame R cash).mpr ⟨k.ordinary, k.highlight, fun _ => k.denom rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
