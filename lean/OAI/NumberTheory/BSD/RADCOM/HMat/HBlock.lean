module
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockAlgebra

/-!
# Normalizing block-matrix equalities

`hblock` uses `simp` in two passes. The first expands HMat expressions into
QMat arithmetic and splits blocks recursively. The second restores
Hermitian structure at leaves coming from projections of opaque inputs.

This tactic is a preprocessor; the resulting goals are intended for an
algebraic tactic.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
namespace HMat

attribute [hblock_expand]
  eq_iff_mat
  mat_zero mat_add mat_neg mat_sub mat_smul mat_one mat_diagId mat_scalar mat_diag
  mat_pull mat_push mat_select mat_sq mat_cov mat_herm
  mat_block mat_aug mat_ul mat_lr ur_def
  adj_mat
  restr tr quad

end HMat
namespace QMat

attribute [hblock_expand]
  star_eq_adj
  eq_iff_left_right eq_iff_top_bot
  block
  tr_split
  top_one bot_one top_diag bot_diag diag_unit
  top_select bot_select select_id select_eta_id
  select_inl select_inr select_inl_comp select_inr_comp
  unitRow_inl unitRow_inr unitCol_inl unitCol_inr unitRow_unit unitCol_unit
  scalar_real scalar_zero scalar_one
  top_zero bot_zero left_zero right_zero
  top_add bot_add left_add right_add
  top_sub bot_sub left_sub right_sub
  top_neg bot_neg left_neg right_neg
  top_smul bot_smul left_smul right_smul
  top_mul bot_mul left_mul right_mul

attribute [hblock_expand low] mul_split

attribute [hblock_proj]
  top_adj bot_adj left_adj right_adj adj_adj
  top_hcat bot_hcat left_hcat right_hcat
  top_vcat bot_vcat left_vcat right_vcat
  top_left top_right bot_left bot_right

end QMat

attribute [hblock_expand]
  QMat.zero_mul QMat.mul_zero QMat.one_mul QMat.mul_one QMat.adj_zero QMat.adj_one
  add_zero zero_add neg_zero sub_zero zero_sub smul_zero zero_smul one_smul

attribute [hblock_expand]
  Function.comp_apply Function.id_def
  Sum.elim_inl Sum.elim_inr Sum.map_inl Sum.map_inr Sum.swap_inl Sum.swap_inr
  Equiv.refl_apply Equiv.trans_apply Equiv.symm_trans_apply
  Equiv.sumAssoc_apply_inl_inl Equiv.sumAssoc_apply_inl_inr Equiv.sumAssoc_apply_inr
  Equiv.sumAssoc_symm_apply_inl Equiv.sumAssoc_symm_apply_inr_inl
  Equiv.sumAssoc_symm_apply_inr_inr
  Equiv.sumComm_apply Equiv.sumComm_symm Equiv.sumCongr_apply Equiv.sumCongr_symm

attribute [hblock_proj] true_and and_true implies_true

end OAI.NumberTheory.BSD.RADCOM

/-- Normalize a block-matrix equality (or implication of equalities),
reducing it to a conjunction of equalities of the leaves.

* Syntactic splitting on `ι ⊕ κ`; if units/selectors are used with these
  row indices, have `Finite ι`, `Finite κ` in scope.
* Handles `block`, `vcat`, `hcat`, projections, selectors for explicit
  sum maps, arithmetic with real scalars, multiplication and adjoint,
  HMat congruences, `sq`, `cov`, `tr`. Inverses are treated as atoms.
* For new operations, unfold first or tag suitable equations
  `[hblock_expand]`. This is a `simp` set used in the first pass.
-/
macro "hblock" : tactic =>
  `(tactic|
    (simp -implicitDefEqProofs -failIfUnchanged only [hblock_expand, hblock_proj] <;>
      simp -implicitDefEqProofs -failIfUnchanged only
        [hblock_proj, OAI.NumberTheory.BSD.RADCOM.HMat.top_mat, OAI.NumberTheory.BSD.RADCOM.HMat.bot_mat]))
