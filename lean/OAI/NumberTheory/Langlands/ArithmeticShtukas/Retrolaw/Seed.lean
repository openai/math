module

public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.ReversalNeutral
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.FlagSeparation
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.CategoryTheory.Langlands.ContraOp
import OAI.NumberTheory.Langlands.SeedTransport
import OAI.NumberTheory.Langlands.EquivExact

/-! # Supply on the opposite neutral category -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw

open ArithmeticIntersections

class SeedLaw : Prop where
  lengths (B : Base) [B.Valid] [B.R.NeutralTensor] : AllLengths B.R.N.op
  seed (B : Base) [B.Valid] [B.R.NeutralTensor] : HasSeed B.R.N.op

variable (seed : ∀ B : Base, ∀ [B.Valid] [B.R.NeutralTensor], HasSeed B.R.N)
include seed in
theorem seed_op [Base.HaveDual] (B : Base) [B.Valid] [B.R.NeutralTensor] :
    HasSeed B.R.N.op := by
  obtain ⟨E,he,r,_⟩ := B.exists_dual
  have := r.neutralTensor
  refine (seed E).transport (A := r.symm.nAnti.toOp.functor) ?_ zero_lt_one
  exact AF.scales_one_iff.mpr ⟨r.symm.nAnti.toOp.exact, r.symm.len_nAnti⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw
