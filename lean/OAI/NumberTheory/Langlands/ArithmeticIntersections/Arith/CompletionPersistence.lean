module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Persistence in form completion
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Torsion completeness (in particular on the completion). -/
class FormTorsionCompleteAPI : Prop where
  complete (R : Arith) [R.FormComplete] : R.Complete

/-- Properties inherited under form completion. -/
class CompletionPersistenceAPI : Prop where
  coherent {R : Arith} {Q : R.FormCompletion} : Q.Valid → R.Coherent → Q.S.Coherent
  trimmed {R : Arith} {Q : R.FormCompletion} : Q.Valid → R.Trimmed → Q.S.Trimmed
  isDense {R : Arith} {Q : R.FormCompletion} : Q.Valid → R.IsDense → Q.S.IsDense
  compatible {R : Arith} {Q : R.FormCompletion} : Q.Valid → R.Compatible → Q.S.Compatible
  ambient {R : Arith} {Q : R.FormCompletion} : Q.Valid → R.Ambient → Q.S.Ambient

/-- API of form completion, including persistence and torsion completeness. -/
class FormCompletionAPI : Prop extends HaveFormCompletion,
    CompletionPersistenceAPI, FormTorsionCompleteAPI

namespace FormCompletion

variable {R : Arith} {Q : R.FormCompletion}

theorem incl_g (Q : R.FormCompletion) : Q.incl.g = AF.id R.G := rfl

theorem incl_sub (Q : R.FormCompletion) {X : R.G} (p : Sb X) :
    Q.incl.g.sub p = p := by change (AF.id _).sub p = p; simp

namespace Valid

variable (h : Q.Valid)
include h

theorem d_bundle (A : R.Bundle) (p : A.Cut) :
    (Q.incl.bundle A).d p = A.d p := by
  simpa only [incl_sub] using! h.cutExact A p

theorem strong : Q.incl.Strong := by
  intro A J x
  have hJ : (J.map fun p => (p.1, Q.incl.g.sub p.2)) = J := by
    simp only [incl_sub, Prod.mk.eta, List.map_id']
  rw [hJ]
  unfold Bundle.tiltSup
  exact iSup_congr fun p => by rw [h.d_bundle]; rfl

theorem torsion_complete [FormTorsionCompleteAPI] : Q.S.Complete :=
  letI := h.complete
  FormTorsionCompleteAPI.complete _

variable [CompletionPersistenceAPI]

theorem coherent [R.Coherent] : Q.S.Coherent :=
  CompletionPersistenceAPI.coherent h inferInstance

theorem trimmed [R.Trimmed] : Q.S.Trimmed :=
  CompletionPersistenceAPI.trimmed h inferInstance

theorem isDense [R.IsDense] : Q.S.IsDense :=
  CompletionPersistenceAPI.isDense h inferInstance

theorem compatible [R.Compatible] : Q.S.Compatible :=
  CompletionPersistenceAPI.compatible h inferInstance

theorem ambient [R.Ambient] : Q.S.Ambient :=
  CompletionPersistenceAPI.ambient h inferInstance

theorem full [FormTorsionCompleteAPI] [R.Compatible] [R.IsDense] : Q.S.Full where
  toCompatible := h.compatible
  toIsDense := h.isDense
  toComplete := h.torsion_complete

end Valid
end FormCompletion
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
