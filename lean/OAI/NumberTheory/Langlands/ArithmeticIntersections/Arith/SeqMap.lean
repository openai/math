module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormSeq.SeqDense
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.BipSeq
import OAI.NumberTheory.Langlands.AFBasic

/-! Map to completion via constant sequences -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

private theorem valid_env [LiftAPI] {R : Arith} (E : Envelope (FormSeq.proto R)) :
    ∃ Q : R.FormCompletion, Q.Valid := by
  let P : Pairing R E.R (.id R.G) := fun _ L M => E.form (FormSeq.const L) = M
  have ha : P.Additive := by
    rintro _ _ L _ M _ rfl rfl
    rw [AF.id_bipIso]
    exact (E.form_plus (FormSeq.const L) (FormSeq.const M)).trans (Form.reframe_refl _).symm
  have hd : P.SameDegree := by
    rintro _ L _ rfl U -
    rw [AF.id_sub]
    exact FormSeq.d_env_const E L U
  have hs : P.Spans := fun L => ⟨_,L,⟨_,rfl⟩,.refl _⟩
  have ht : P.Monoidal (TFun.id R.G).monoidal :=
    ⟨E.form_unit.trans (Form.reframe_refl _).symm, by
      rintro _ _ L _ M _ rfl rfl
      exact (E.form_tensor (FormSeq.const L) (FormSeq.const M)).trans (Form.reframe_refl _).symm⟩
  obtain ⟨m,h⟩ := LiftAPI.map (R := R) (S := E.R) (.id _) P
    (fun _ _ _ _ _ h => h) (fun _ => rfl) ha hd hs ht
  let Q : R.FormCompletion := ⟨E.over,m⟩
  have e {X} (L : Form X) : Q.incl.form L = E.form (FormSeq.const L) := h rfl
  refine ⟨Q,?_,?_,FormSeq.complete E⟩
  · intro A U
    have u : Q.incl.g.sub U = U := AF.id_sub _
    rw [u, ← Bundle.d_form, ← Q.incl.form_bundle, e]
    exact (FormSeq.d_env_const E A.form U).trans (A.d_form U)
  · intro X
    have f : Q.form (X := X) = fun L => E.form (FormSeq.const L) := funext e
    rw [f]
    exact FormSeq.dense_const E

public theorem haveFormCompletionProof [EnvelopeAPI] [LiftAPI] : HaveFormCompletion where
  valid R := R.valid_formCompletion_of_exists (valid_env (FormSeq.proto R).envelope)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
