module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Joist.DualStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Planes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Iso
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Gm

/-!
Hyperplane class on the projective line.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Space
open Joist BSD.Common Function

theorem cover_shut : Cover shut :=
  ⟨shut_opens, shut_meet archQ, shut_join archQ⟩

theorem shut_bijective : Bijective (send shut).BQ :=
  cover_shut.mv.send_bijective

theorem ga_single : (QP.ga ℚ).BQ.Single 0 := by
  have : ContractibleSpace ((QP.ga ℚ).pt archQ) := by
    change @ContractibleSpace ℂ ((GS.Ga ℚ).pointTopology archQ)
    rw [GS.Ga.pointTopology_eq]
    infer_instance
  exact Sing.Betti_single_contractible ((QP.ga ℚ).pt archQ) ℚ

theorem gmSq_eq : gmSq = QP.gmPow ℚ 2 := by
  ext A _ a x : 2
  change Additive Aˣ at x
  exact (two_smul ℤ (x : Additive Aˣ)).symm


open Sing

open scoped Analytic in
theorem gmSq_pull {x} (hx : (QP.gm ℚ).BQ.Deg 1 x) :
    gmSq.BQ x = (2:ℤ) • x := by
  rw [gmSq_eq]
  change (Betti ((QP.gm ℚ).space.pt archQ) ℚ).carrier at x
  change bPull ((QP.gmPow ℚ 2).hom.continuous_app archQ) ℚ x = _
  rw [← (QP.gmMark archQ).evalLoop_smul_winding hx, bPull_linear _ ℚ ℚ,
    QP.bPull_gmPow_winding, smul_comm]

  rfl

open BSD.Plate.Dia

theorem shut_sq_dia :
    send shut ≫ᵈ ofHom (sq _) = fork.dia.nat sqTwo ≫ᵈ send shut := by
  rw [send,Coda.send_post,← shut_sq,Coda.send_comp]
  rfl

theorem peek_sq_dia :
    peek two ≫ᵈ ofHom gmSq = (peek two).pre (fork.dia.nat sqTwo) :=
  peek_natural sqTwo

theorem peek_sq_bq {x : (QP.gm ℚ).BQ} (hx : (QP.gm ℚ).BQ.Deg 1 x) :
    (fork.dia.nat sqTwo).BQ ((peek two).BQ x) = (2:ℤ) • (peek two).BQ x := by
  rw [← DG.Hom.composeLeft_apply, ← Hom.BQ_pre, ← peek_sq_dia,
    Hom.BQ_post, DG.Hom.composeRight_apply]
  change (peek two).BQ (gmSq.BQ x) = _
  rw [gmSq_pull hx,map_zsmul]

theorem shut_iso : (send shut).m.IsIso := by
  apply (send shut).pure_m.iso_iff.mpr
  simpa only [show ⇑((send shut).m.pull) = _ from funext (M.pull_m (send shut))] using shut_bijective

open scoped Analytic

abbrev Normalized (y : M (of (Space 2)) M.point) : Prop :=
  (send shut).BQ y.eval = (peek two).BQ (-(QP.gmMark archQ).winding ℚ)

/-- Start the hyperplane class induction. -/
theorem base :
    ∃ y : M (of (Space 2)) M.point, y.Pure 2 1 ∧ y.eval ≠ 0 ∧
      (sq (Fin 2)).BQ y.eval = (2:ℤ) • y.eval ∧ Normalized y := by
  obtain ⟨x,hx,hx',xo⟩ :
      ∃ x : M (of (QP.gm ℚ)) M.point, x.Pure 1 1 ∧ x.eval ≠ 0 ∧
      x.eval = -(QP.gmMark archQ).winding ℚ := by
    obtain ⟨z,hz,h⟩ := M.exists_gm
    obtain ⟨a,e⟩ : ∃ a : ℚ, a • (QP.gmMark archQ).winding ℚ = z.eval :=
      ⟨_,(QP.gmMark archQ).evalLoop_smul_winding hz.eval_deg⟩
    have ha : a ≠ 0 := fun H => h (by rw [← e,H,zero_smul])
    refine ⟨(-a⁻¹) • z,hz.smul _,?_,?_⟩
    · rw [M.eval_smul]
      exact smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) h
    · rw [M.eval_smul,neg_smul,← e,inv_smul_smul₀ ha]
  let y := (send shut).m.inv ≫ᵐ (peek two).m ≫ᵐ x
  have e : (send shut).BQ y.eval = (peek two).BQ x.eval := by
    unfold y
    rw [← M.pull_m,← M.eval_comp,shut_iso.cancel_hom_inv,M.eval_comp,M.pull_m]
  refine ⟨y, (send shut).pure_m.inv.comp ((peek two).pure_m.comp hx), ?_, ?_,e.trans (congrArg _ xo)⟩
  · intro h
    have k := ga_single.vanishes (by decide : (1:ℤ) ≠ 0)
    apply peek_bq_ne (F := two) k k hx.eval_deg hx'
    rw [← e,h,map_zero]
  · apply shut_bijective.injective
    rw [QP.Hom.BQ,← DG.Hom.composeRight_apply, ← Hom.BQ_post, shut_sq_dia,
      Hom.BQ_post,DG.Hom.composeRight_apply,map_zsmul,e]
    exact peek_sq_bq hx.eval_deg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Space
