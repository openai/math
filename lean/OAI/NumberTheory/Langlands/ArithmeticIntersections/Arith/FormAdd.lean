module

public import OAI.NumberTheory.Langlands.ProtoAdd.ProtoDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormProto
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormStructure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-!
# Arithmetic forms as additive input for the envelope
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {X Y : R.G} (L : Form X) (M : Form Y)

theorem Form.d_prod (U : Sb X) (V : Sb Y) :
    (L.bip M).d (U.prod V) = L.d U + M.d V := by
  unfold bip
  rw [Bundle.d_form, Bundle.d_prod]
  rfl

theorem Form.d_add_d_le (U V : Sb X) :
    L.d U + L.d V ≤ L.d (U ⊔ V) + L.d (U ⊓ V) :=
  L.rep.d_add_d_le _ _

/-- The proto-additive system of all forms. -/
@[instance_reducible]
def protoAdd (R : Arith) : ProtoAdd R.G where
  Sym := Form
  nil := (0 : R.Bundle).form
  plus := Form.bip
  d := Form.d
  d_ne_top := Form.d_ne_top
  d_bot := Form.d_bot
  d_top_ne_bot L := by simp
  d_super := Form.d_add_d_le
  d_plus := Form.d_prod
  d_swap L M U := by rw [← Form.reframe_swap L M, Form.d_reframe_push]
  d_assoc L M N U := by rw [← Form.reframe_assoc L M N, Form.d_reframe_push]
  d_diag L := by rw [Form.d_top, ← Form.integral_iff_le_d_graph]; exact L.integral_aid

theorem Form.intg (f : Mor X Y) :
    R.protoAdd.Intg L M f ↔ L.Integral M f := by
  change L.d ⊤ ≤ (L.bip M).d _ ↔ _
  rw [Form.d_top, Form.integral_iff_le_d_graph]

theorem Form.respects (e : IsoA X Y) :
    R.protoAdd.Respects L M e ↔ L.reframe e = M := by
  rw [ProtoAdd.Respects, Form.intg, Form.intg, reframe_eq_iff]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
