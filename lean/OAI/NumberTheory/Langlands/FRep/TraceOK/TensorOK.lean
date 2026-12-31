module

public import OAI.NumberTheory.Langlands.FRep.TensorMatch
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.FRep.Uniqueness
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.Chevalley

/-!
# Closure of `TraceOK` under tensor products
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)}

theorem TraceOK.tensor (h : X.TraceOK) (h' : V.TraceOK) : (X.tensor V).TraceOK :=
  ⟨h.1.tensor h'.1, h.2.tensor h'.2, h.3.tensor h'.3⟩

theorem TraceOK.tensorGenerated (h : X.TraceOK) (hv : X.TensorGenerated V) : V.TraceOK := by
  induction hv with
  | self => exact h
  | one => exact traceOK_one
  | prod _ _ h₁ h₂ => exact h₁.prod h₂
  | tensor _ _ h₁ h₂ => exact h₁.tensor h₂
  | dual _ ih => exact ih.dual
  | sub _ e ih => exact ih.of_embeds e

theorem TraceOK.tensorOK [PNT.FrobeniusDensity] (h : X.TraceOK) : X.TensorOK where
  ok := h.tensorGenerated
  unique hv hw _ e := e.iso (h.tensorGenerated hv) (h.tensorGenerated hw)

end OAI.NumberTheory.Langlands.FRep
