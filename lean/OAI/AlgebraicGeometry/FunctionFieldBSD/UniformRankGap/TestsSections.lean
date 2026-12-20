module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Eval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalComplete
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafMap

/-! # Realization supplies the section tests -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d) {n : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {E : (P.D n).TB ι}

open Scheme

public lemma testsSections_of_evalComplete (hE : E.Neutral) {T : ℕ}
    (h : E.sheaf.EvalComplete
      (P.more T (1 : (P.D n).TB Unit)).sheaf (P.baseD n)) :
    P.TestsSections T E := by
  let L := P.HD n ^ T
  let F := (1 : (P.D n).TB Unit).twist L
  let π := P.baseD n
  change E.sheaf.EvalComplete F.sheaf π at h
  have hF : F.Neutral := TB.neutral_one.twist _
  intro σ _ _ b a t
  have : F.Reg (fun _ => P.coeffR0 n T t) := TL.reg_bundle.mpr (P.reg_coeffR0 ..)
  obtain ⟨s,hs⟩ := hF.reg_iff_vec.mp this
  let := E.sheaf.sectionScalar π
  let := F.sheaf.sectionScalar π
  obtain ⟨u,hu⟩ := h.realize ((b.constr k fun c => if c = a then s else 0) ∘ₗ
    (hE.sec π).toLinearMap)
  obtain ⟨C,hC,rfl⟩ := hE.exists_hom hF u
  refine ⟨C (),?_,fun c => ?_⟩
  · have g := hC.twist L⁻¹
    rw [show F.twist L⁻¹ = 1 by simp [F]] at g
    simpa only [TB.dual_twist, inv_inv] using TB.hom_to_one_row.mp g ()
  · change (C.mulVec (b c).val) () = _
    rw [← hE.vec_sec_symm, ← hC.vec_sheaf hE hF, hu, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Module.Basis.constr_basis]
    split
    · rw [hs]
    · rw [map_zero]; rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
