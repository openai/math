module

public import OAI.NumberTheory.Langlands.ResolutionMinus
public import OAI.NumberTheory.Langlands.LineExpr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
import OAI.NumberTheory.Langlands.LineNear

/-! Shadow of a sum -/

namespace OAI.NumberTheory.Langlands.AF

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac.{0}} {R : Arith} (F : AF C R.B)

private theorem integral {T P Q : R.G} (L : Form T) (M : Form P)
    (i : IsoA Q P) (f : Mor T Q) :
    L.Integral (M.reframe i.symm) f ↔ L.Integral M (f ≫ₐ i.hom) := by
  constructor
  · exact fun h => h.seq (M.integral_reframe_inv i.symm)
  · intro h
    simpa using h.seq (M.integral_reframe_hom i.symm)

private theorem range_shadow (A B : R.Bundle) {L : Form B.gen}
    (h : L ≤ B.form) (f : Mor A.obj B.obj) :
    f.range ≤ B.shadow L ↔ A.form.Integral L (A.map B f) := by
  rw [B.range_le_shadow_iff h A, ← Bundle.integral_form, Form.form_rep]

public theorem shadow_bipForm {X Y : C}
    {L : Form (F.bundle X).gen} {M : Form (F.bundle Y).gen}
    (h : L ≤ (F.bundle X).form) (k : M ≤ (F.bundle Y).form) :
    (F.bundle (bip X Y)).shadow (F.bipForm L M) =
      ((F.seq R.obj).map bip.fst).pull ((F.bundle X).shadow L) ⊓
      ((F.seq R.obj).map bip.snd).pull ((F.bundle Y).shadow M) := by
  let W := F.bundle (bip X Y)
  have hs : F.bipForm L M ≤ W.form :=
    le_trans (Form.reframe_mono (Form.bip_mono h k) _) (F.bipForm_wire ..).le
  apply eq_of_forall_le_iff
  intro V
  let A : R.Bundle := .of V.obj
  rw [← V.range_incl, range_shadow A W hs, le_inf_iff, ← Mor.push_le_iff, ← Mor.push_le_iff,
    ← Mor.range_seq, ← Mor.range_seq, range_shadow A _ h, range_shadow A _ k,
    A.map_seq W, A.map_seq W, bipForm, integral, Form.integral_to_bip_iff,
    Mor.seq_assoc, Mor.seq_assoc, bipIso_hom_fst, bipIso_hom_snd]
  rfl

end OAI.NumberTheory.Langlands.AF
