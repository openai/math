module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval

/-! Tensor product bounds. -/

public section
open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle.Polarized
open ModSh

variable {X : Scheme.{0}} {L : X.Line}

lemma regular_tensor (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M N : X.Mod} {a b : ℤ}, M.VB → M.Regular L a →
      N.QC → N.Regular L b → (M.tensor N).Regular L (a+b+C) := by
  have := pol.noetherian
  obtain ⟨C,hC,res⟩ := pol.regular_resolution (QC.dimBound X)
  refine ⟨C,hC, ?_⟩
  intro M N a b h r q t
  exact ((res h.fp r).regular_tensor h (b := a+C) (fun _ hx => hx.2) q t).mono (by omega)

lemma bound_tensor (pol : L.Polarized) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ {M N : X.Mod} {a b : ℤ}, M.HasBound L a →
      N.HasBound L b → (M.tensor N).HasBound L (a+b+C) := by
  obtain ⟨C,hC,t⟩ := pol.regular_tensor
  refine ⟨C,hC, ?_⟩
  intro M N a b h k
  exact ⟨h.vb.tensor k.vb, t h.vb h.regular k.vb.fp.qc k.regular,
    (t h.vb.dual h.regular_dual k.vb.dual.fp.qc k.regular_dual).of_equiv
      (h.vb.tensorDual k.vb.fp).symm⟩

end OAI.NumberTheory.Transcendence.LineBundle.Polarized
