module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.WireOp
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.OpWire
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.ScalarRing
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Rank categories at both ends of a lock wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] {L : T.Lock}

omit [B.R.NeutralTensor] in
private theorem lengths [HaveAtlas] (T : Tower B) [T.Valid] : AllLengths B.R.N where
  exists_len r hr := by
    obtain ⟨A,_,_⟩ := HaveAtlas.valid T
    refine ⟨(A.tapeValid.neutral hr).inN, ?_⟩
    change (A.tape.T r).rank = _
    rw [A.tapeValid.rank hr, A.mult, one_mul]

section
variable {C D : Ac.{0}} [Tensor C] [Tensor D]

private theorem linear [QLinear C] (F : TFun C D) : QLinear D where
  isIso_nsmul_aid X n hn := by
    have hu : IsUnit (n • (1 : Mor (tUnit C) (tUnit C))) :=
      (Mor.isUnit_iff _).mpr (QLinear.isIso_nsmul_aid _ n hn)
    have hx := hu.map ((tScalarHom X).comp F.mapUnitHom)
    rw [map_nsmul, map_one] at hx
    exact (Mor.isUnit_iff _).mp hx

private theorem send [Abel C] [Abel D] [Measured C] [Measured D]
    [AllLengths C] [QLinear C] {F : TFun C D} (h : F.Scales 1) :
    QLinear C ∧ AllLengths C ∧ QLinear D ∧ AllLengths D ∧ F.Scales 1 := by
  refine ⟨inferInstance, inferInstance, linear F, ⟨fun r hr => ?_⟩, h⟩
  obtain ⟨X,hX⟩ := AllLengths.exists_len (C := C) r hr
  exact ⟨F X, (h.len_eq X).trans hX⟩
end

variable [HaveAtlas] [HasWireExtensions.{0}]

theorem rank (m : L.unary.Model) :
    QLinear B.R.N ∧ AllLengths B.R.N ∧ QLinear m.cat ∧ AllLengths m.cat ∧
      m.wire.Scales 1 := by
  have := lengths T
  obtain ⟨s⟩ := Seat.nonempty m
  exact send s.wire_scales

theorem rank_op (m : L.unary.op.Model) :
    QLinear B.R.N.op ∧ AllLengths B.R.N.op ∧ QLinear m.cat ∧ AllLengths m.cat ∧
      m.wire.Scales 1 := by
  have := lengths T
  have : AllLengths B.R.N.op := by
    constructor; intro r hr
    obtain ⟨X,hX⟩ := AllLengths.exists_len (C := B.R.N) r hr
    exact ⟨X.op,hX⟩
  -- Compare `Retrolaw.unary`.
  have s := (rank m.retro).2.2.2.2
  exact send ⟨fun _ _ _ _ _ h =>
    ShortExactA.op_iff.mp (s.exact (ShortExactA.unop_iff.mpr h)),
    fun X => s.len_mul X.unop, zero_le_one⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut
