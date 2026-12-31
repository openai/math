module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.CategoryTheory.Langlands.TensorResolveAPI.ResolveAPI
public import OAI.NumberTheory.Langlands.ExReg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor.Stage.Realize
import OAI.NumberTheory.Langlands.AF.Resolves.Extend
import OAI.NumberTheory.Langlands.AF.Resolves.Add
import OAI.NumberTheory.Langlands.AF.QLinear

/-!
# Envelope theorem

Putting the pieces together: resolve, extend tensors, realize.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

namespace ProtoTensor

attribute [local instance] bundleTensor

variable {g : Gen} (P : ProtoTensor g) {C : Ac.{0}} [Abel C] {i : AF P.env.B C}

private theorem left (h : P.env.Resolution i) (x : P.env.B) :
    i.RelRightExact ((tLeft x).seq i) := by
  intro _ _ _ _ _ k
  have e := h.ses.mpr (P.ses_wl x (h.ses.mp k))
  exact ⟨e.exact, e.epic⟩

private theorem right (h : P.env.Resolution i) (x : P.env.B) :
    i.RelRightExact ((tRight x).seq i) := by
  intro _ _ _ _ _ k
  have e := h.ses.mpr (P.ses_wr (h.ses.mp k) x)
  exact ⟨e.exact, e.epic⟩

end ProtoTensor

attribute [local instance] ProtoTensor.bundleTensor

public theorem proveEnvelopeAPI [ExRegAPI] [TensorResolveAPI] : EnvelopeAPI where
  exists_envelope {g} P := by
    obtain ⟨C, _, i, h, size⟩ := ProtoAdd.Saturated.resolution P.saturated_env
    let := h.resolves.qLinear
    obtain ⟨t, hr, ⟨m⟩⟩ := TensorResolveAPI.tensor h.resolves (P.left h) (P.right h)
    obtain ⟨η, hη, ⟨e⟩⟩ := h.resolves.lift_exact h.relExact
    obtain ⟨n, comp, -⟩ := TensorResolveAPI.promote (i := m.promote) (F := P.fiberT)
      h.resolves hη.rightExact e
    obtain ⟨w, hw, he⟩ := h.resolves.lift_additive h.relAdditive
    let S : P.Stage := {
      C := C
      i := m.promote
      res := h
      η := n.promote
      exact := hη
      comp := comp
      w := w
      add := hw
      w_i := he
    }
    exact ⟨S.envelope, fun κ hκ hg hs => size κ hκ hg (P.seg_size hκ hg hs)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
