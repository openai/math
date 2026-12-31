module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Relative
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Tight
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ModelScale
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.TransverseWire

/-! Compression in any dense measured slot over the base. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections Arith FundamentalCurve Transverse

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {T : Tower B}

theorem inter_base [LargeBatteryAPI] :
    CountableInterFilter (batteryFilter (len B.R.N)) := by
  obtain ⟨Λ,h⟩ := B.exists_ec
  have := LargeBatteryAPI.cardinal h
  exact CardinalInterFilter.toCountableInterFilter _
    (Cardinal.aleph0_lt_continuum.trans h.large.cof_gt)

variable [BaseStrongAPI]

theorem slot_base {j : TFun B.R.N C}
    (hd : j.SubquotDense) (hs : j.Scales 1) : Slot j :=
  ⟨hd, hs, (BaseStrongAPI.strong B).universal.compresses (hs.len_eq)⟩

theorem slot_id (B : Base) [B.Valid] [B.R.NeutralTensor] : Slot (.id B.R.N) := by
  refine slot_base ?_ (AF.scales_id _)
  intro X
  exact ⟨X,X,aid _,aid _,(IsoA.refl _).hom_monic, (IsoA.refl _).hom_epic⟩

variable [HasWireExtensions.{0}]

theorem slot_unary (m : T.unary.Model) : Slot m.wire :=
  slot_base m.dense (Tower.scales_unary m)

theorem seats [HasWireRealizations.{0}] [LargeBatteryAPI] [T.ProductLaws] : Seats T where
  inter := inter_base
  slot k := slot_base k.dense (Tower.scales_prod k)
  tight k := tight k

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
