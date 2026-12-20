module

public import OAI.NumberTheory.BSD.C14.Dual.Rebate
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.ShaFiniteness.Flags.Sub

/-!
# Exactness on clear cuts
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.AC

variable {A : AC} {B D : A.Bundle}

namespace Bundle

private def clears (h : B.Neutral) : CompleteSublattice B.DCut :=
  CompleteSublattice.ofClosed {x | B.DClear x} h.dclear_bot h.dclear_top
    (fun _ _ => DClear.sup) (fun _ _ => DClear.inf) B.isClosed_dclear

lemma Neutral.dclear_iSup (h : B.Neutral) {ι : Sort*} {u : ι → B.DCut}
    (hu : ∀ i, B.DClear (u i)) : B.DClear (⨆ i, u i) :=
  (clears h).iSup_mem hu

lemma Neutral.dclear_iInf (h : B.Neutral) {ι : Sort*} {u : ι → B.DCut}
    (hu : ∀ i, B.DClear (u i)) : B.DClear (⨅ i, u i) :=
  (clears h).iInf_mem hu

end Bundle

namespace Place

variable [A.Tensor] (v : A.Place) (t : ℝ) (f : B ⟶ᵦ D)
  {X : D.DCut} {Y : B.DCut}

lemma dclear_deficit (hx : D.DClear X) (hy : B.DClear Y) :
    v.deficit t f X Y = 0 := by
  have l := v.rebate t f hx.dgood hy.dgood
  rw [(hx.inf (hy.dcomap f hx.neutral)).fee_eq_zero,
    (hy.sup (hx.dmap f hy.neutral)).fee_eq_zero,
    hx.fee_eq_zero, hy.fee_eq_zero, add_zero, zero_add] at l
  exact le_antisymm (nonpos_of_mul_nonpos_right l v.n_pos) (v.deficit_nonneg ..)

lemma dclear_dspec_dmap (hx : D.DClear X) (hb : B.Neutral) :
    v.dspec t B (f.fiber.dmap X) =
      ((v.redL t).map f.obj).dmap (v.dspec t D X) := by
  symm
  apply eq_of_len_eq (v.dmap_dspec_le t f le_rfl)
  have h := v.dclear_deficit t f hx hb.dclear_bot
  rw [deficit_image, dspec_bot, bot_sup_eq, bot_sup_eq, sub_eq_zero] at h
  exact h.symm

lemma dclear_dspec_dcomap (hy : B.DClear Y) (hd : D.Neutral) :
    v.dspec t D (f.fiber.dcomap Y) =
      ((v.redL t).map f.obj).dcomap (v.dspec t B Y) := by
  apply eq_of_len_eq (v.le_dcomap_dspec t f le_rfl)
  have h := v.dclear_deficit t f hd.dclear_top hy
  rw [deficit, dspec_top, top_inf_eq, top_inf_eq, sub_eq_zero] at h
  exact h.symm

end Place
end OAI.NumberTheory.BSD.AC
