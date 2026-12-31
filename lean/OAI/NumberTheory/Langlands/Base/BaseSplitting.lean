module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Splitting
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.TransverseWire

/-! # Splitting at every valid base -/

public section

namespace OAI.NumberTheory.Langlands.Base
open ArithmeticIntersections.Arith Cardinal Filter

theorem splitting [Transverse.BaseStrongAPI] [LargeBatteryAPI] (B : Base) [B.Valid] :
    B.R.Splitting := by
  obtain ⟨_,h⟩ := B.exists_ec
  have := LargeBatteryAPI.cardinal h
  have : CountableInterFilter (batteryFilter (len B.R.N)) :=
    CardinalInterFilter.toCountableInterFilter _ (aleph0_lt_continuum.trans h.large.cof_gt)
  exact splitting_of_transverse B.R (Transverse.BaseStrongAPI.strong B).universal

end OAI.NumberTheory.Langlands.Base
