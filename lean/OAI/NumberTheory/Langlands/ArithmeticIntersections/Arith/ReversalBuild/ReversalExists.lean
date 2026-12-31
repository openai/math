module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild.ReversalMirror
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
import OAI.NumberTheory.Langlands.BundleSize
import OAI.NumberTheory.Langlands.SegmentSat

/-!
# The reversal exists by the envelope theorem applied on opposites
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild

open scoped Ac

variable {R : Arith}

open Cardinal

private theorem segments (R : Arith) : Segments R where
  unique _ _ _ _ h k := h.unique k
  realizes := Form.exists_segment

private theorem intg {g : Gen} {P : ProtoTensor g} (E : Envelope P)
    {X Y : g.G} (x : P.Sym X) (y : P.Sym Y) (f : Mor X Y) :
    (E.form x).Integral (E.form y) f ↔ P.Intg x y f := by
  rw [Form.integral_iff_le_d_graph, ← Form.d_top, ← E.form_plus, E.d_eq, E.d_eq]
  rfl

private theorem signed (R : Arith) : Signed R.protoAdd := by
  intro X Y L M f
  rw [Form.intg, Form.intg]
  exact ⟨fun h => neg_neg f ▸ h.neg, Form.Integral.neg⟩

@[instance_reducible]
private def reflected (R : Arith) : ProtoTensor (opGen R.toGen) :=
  oppositeTensor R.protoTensor (signed R)

private def mirror (E : Envelope (reflected R)) : Mirror E.over where
  flip _ := E.form
  d_flip := E.d_eq
  Integral_flip L M f :=
    (intg E L M f).trans ((intg_opposite R.protoAdd (signed R) L M f).trans
      (Form.intg M L _))
  plus := E.form_plus
  tensor := E.form_tensor
  unit := E.form_unit
  interval := E.interval

private theorem small_form {κ} (hi : ℵ₀ ≤ κ) (h : R.SizeLE κ) (X : R.G) :
    #(Form X) ≤ κ := by
  refine (mk_le_of_injective (f := Form.rep) ?_).trans (h.bdl hi).obj
  intro L M he
  have e := congrArg (fun A : R.Bundle => (⟨A.gen, A.form⟩ : Sigma Form)) he
  rw [← L.form_rep, ← M.form_rep]
  exact eq_of_heq (Sigma.mk.inj e).2

theorem reversalAPI [EnvelopeAPI] : ReversalAPI where
  exists_reversal R := by
    obtain ⟨E,hE⟩ := EnvelopeAPI.exists_envelope (reflected R)
    refine ⟨E.R, (mirror E).reversal_of_segments (segments _) (segments _), ?_⟩
    intro κ hi h
    have g : R.G.op.SizeLE κ := ⟨h.g.obj, fun X Y => h.g.mor Y.unop X.unop⟩
    exact ⟨hE κ hi g (fun X => small_form hi h X.unop), g⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalBuild
