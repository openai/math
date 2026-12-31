module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Modelling a column on arbitrary objects of bounded local depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

open scoped Ac

variable {R : Arith} {v : R.Place}

variable {C W W' : R.C} (e : v.Eval)

/-- Modelled column on W. -/
abbrev model (H : Sb C) (W : R.C) : Sb (C ⊗ₒ W) := (tRight W).sub H

theorem eq_local (hw : v.IsLocal W) {U V : Sb W} (hle : U ≤ V)
    (h : ∀ e : v.Eval, e.len U.obj = e.len V.obj) : U = V := by
  have := hw.isTorsion
  by_contra hne
  refine (R.deg_strictMono (lt_of_le_of_ne hle hne)).ne ?_
  change R.deg U.obj = R.deg V.obj
  rw [← v.weight_mul_len, ← v.weight_mul_len,
    ← v.integral_len (hw.of_monic U.incl_monic), ← v.integral_len (hw.of_monic V.incl_monic),
    funext h]

theorem gap_bot (hw : v.IsLocal W) (U : Sb W) : e.gap U ⊥ = e.len U.obj := by
  rw [← e.subrank_gap hw, Subrank.gap, inf_bot_eq, e.subrank_bot, sub_zero, e.subrank_apply]

theorem len_push (hw : v.IsLocal W) (hw' : v.IsLocal W') (g : Mor W W') (U : Sb W) :
    e.len (g.push U).obj = e.len U.obj - e.len (U ⊓ g.ker).obj := by
  rw [← gap_bot e hw', e.gap_gc hw hw', Mor.pull_bot]
  rfl

theorem tensor_q (hw : v.IsLocal W) (H : Sb C) :
    e.len (C ⊗ₒ W) = e.len (model H W).obj + e.len (H.quot ⊗ₒ W) := by
  refine e.len_exact (hw.tensor_left C)
    (i := (model H W).incl) (p := (tRight W).map H.proj)
    ⟨Sb.incl_monic _, ?_, (R.rightExact_right W).map_epic H.proj_epic⟩
  rw [model, (R.rightExact_right W).sub_eq_ker_proj]
  exact Mor.exact_ker _

theorem gap_model (hw : v.IsLocal W) (H J : Sb C) :
    e.gap (model H W) (model J W) =
      e.len (C ⊗ₒ W) - e.len (model J W).obj - e.len ((H ⊔ J).quot ⊗ₒ W) := by
  rw [e.gap_eq (hw.tensor_left _), tensor_q e hw (H ⊔ J)]
  have hm : model H W ⊔ model J W = model (H ⊔ J) W :=
    ((R.rightExact_right W).sub_sup ..).symm
  rw [hm]
  abel

theorem rect_push (H : Sb C) (g : Mor W W') (U : Sb W) :
    ((tLeft C).map g).push (H.tensor U) = H.tensor (g.push U) := by
  change (aid _ ⊗ₐ g).push _ = _
  rw [Sb.push_tensor, Mor.aid_push]

theorem via_sub (H : Sb C) (U : Sb W) :
    ((tLeft C).map U.incl).push (model H U.obj) = H.tensor U := by
  rw [model, ← Sb.tensor_top, rect_push, Mor.push_top, Sb.range_incl]

theorem via_quot (H : Sb C) (V : Sb W) :
    ((tLeft C).map V.proj).push (model H W) = model H V.quot := by
  rw [model, ← Sb.tensor_top, rect_push, Mor.push_top, V.proj_epic.range, Sb.tensor_top]

theorem ker_quot (C : R.C) (V : Sb W) :
    ((tLeft C).map V.proj).ker = (tLeft C).sub V :=
  ((R.rightExact_left C).sub_eq_ker_proj V).symm

theorem pull_quot (H : Sb C) (V : Sb W) :
    ((tLeft C).map V.proj).pull (model H V.quot) = model H W ⊔ (tLeft C).sub V := by
  rw [← via_quot, Mor.pull_push, ker_quot]

def Pure (v : Place R) (t : ℝ) (H : Sb C) (k : ℝ) : Prop :=
  ∀ (e : v.Eval) {W}, v.Killed t W → e.len (model H W).obj = k * e.len W

namespace Pure
variable [IsBundle C] {t k : ℝ} {H : Sb C} (hp : Pure v t H k)
include hp

theorem meet (hw : v.Killed t W) (U : Sb W) :
    model H W ⊓ (tLeft C).sub U = H.tensor U := by
  have hl := hw.isLocal.tensor_left C
  symm
  refine eq_local hl ?_ ?_
  · rw [model, ← Sb.tensor_top, ← Sb.top_tensor]
    exact le_inf (Sb.tensor_mono le_rfl le_top) (Sb.tensor_mono le_top le_rfl)
  intro e
  have hu := hw.of_monic U.incl_monic
  have hq := hw.of_epic U.proj_epic
  rw [← via_sub, len_push e (hu.isLocal.tensor_left C) hl,
    ((R.exact_left C).map_monic U.incl_monic).ker, inf_bot_eq,
    ← e.subrank_apply (hu.isLocal.tensor_left C) ⊥, e.subrank_bot, sub_zero, hp e hu]
  have h := len_push e hl (hq.isLocal.tensor_left C) ((tLeft C).map U.proj) (model H W)
  rw [via_quot, ker_quot, hp e hq, hp e hw, e.len_exact hw.isLocal U.short, mul_add] at h
  linarith only [h]

theorem pull_sub (hw : v.Killed t W) (U : Sb W) :
    ((tLeft C).map U.incl).pull (model H W) = model H U.obj := by
  apply ((R.exact_left C).map_monic U.incl_monic).push_injective
  rw [Mor.push_pull, via_sub, ← hp.meet hw]
  rfl

theorem natural (hw : v.Killed t W) (hw' : v.Killed t W') (g : Mor W W') (U : Sb W) :
    ((tLeft C).map g).push (model H W ⊓ (tLeft C).sub U) =
      model H W' ⊓ (tLeft C).sub (g.push U) := by
  rw [hp.meet hw, hp.meet hw', rect_push]

theorem mixed {J : Sb C} {r : ℝ} (hp' : Pure v t J r) (hw : v.Killed t W) (U V : Sb W) :
    e.gap (model H W ⊓ (tLeft C).sub U) (model J W ⊔ (tLeft C).sub V) =
      e.gap (model H (V.proj.push U).obj) (model J (V.proj.push U).obj) := by
  have hv := hw.of_epic V.proj_epic
  have hl := hv.of_monic (V.proj.push U).incl_monic
  rw [hp.meet hw, ← pull_quot,
    ← e.gap_gc (hw.isLocal.tensor_left C) (hv.isLocal.tensor_left C), rect_push,
    ← via_sub, e.gap_gc (hl.isLocal.tensor_left C) (hv.isLocal.tensor_left C), hp'.pull_sub hv]

end Pure
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix
