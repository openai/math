module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Recovery
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# A crop realizing a given cut

Identification at the generic fiber; distance optimizers in the image.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith
open scoped Ac NNReal

variable {R : Arith} {A : Row R.B}

abbrev Crop.link (c : Crop A) := c.row.bdl.map A.bdl c.i

structure Sieve (u : A.bdl.Cut) extends Crop A where
  range : toCrop.link.range = u
  neutral : tensor.bdl.Neutral

namespace Sieve

variable {u : A.bdl.Cut} (c : Sieve u)

lemma monic : c.link.Monic :=
  (c.row.bdl.monic_map_iff A.bdl _).mpr c.sat.monic

lemma push_pull (x : RankIcc (bot_le : ⊥ ≤ u)) : c.link.push (c.link.pull x.val) = x.val := by
  rw [Mor.push_pull, c.range, inf_eq_left]
  exact x.upper

def sliceIso : RankIcc (bot_le : ⊥ ≤ u) ≃o c.row.bdl.Cut where
  toFun x := c.link.pull x.val
  invFun x := ⟨c.link.push x, bot_le, (c.link.push_le_range x).trans c.range.le⟩
  left_inv x := RankIcc.ext (c.push_pull x)
  right_inv x := c.monic.pull_push x
  map_rel_iff' {x y} := ⟨fun h => by
      change c.link.pull x.val ≤ c.link.pull y.val at h
      have hh := c.link.push_mono h
      rw [c.push_pull, c.push_pull] at hh
      exact hh,
    fun h => c.link.pull_mono h⟩

variable [Ambient R]

def inside : RankHom (RankIcc (bot_le : ⊥ ≤ u)) c.row.bdl.Cut where
  toFun := c.sliceIso
  map_sup' := c.sliceIso.map_sup
  map_inf' := c.sliceIso.map_inf
  map_top' := c.sliceIso.map_top
  map_bot' := c.sliceIso.map_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    rw [one_mul, RankIcc.rk_eq, rk_bot, sub_zero]
    change rk (c.link.pull x.val) = _
    simpa only [c.push_pull] using!
      ((len _).sb_push_monic c.monic (c.link.pull x.val)).symm

lemma inside_degree (x) : c.row.bdl.d (c.inside x) = A.bdl.d x.val := by
  rw [← Bundle.d_push_sat _ A.bdl c.sat]
  exact congrArg _ (c.push_pull x)

lemma inside_cut (y : A.bdl.Cut) :
    c.inside (RankIcc.cut bot_le y) = c.link.pull y := by
  change c.link.pull (RankIcc.cut (bot_le : ⊥ ≤ u) y).val = _
  rw [RankIcc.val_cut, sup_bot_eq]
  conv_lhs => arg 2; rw [← c.range, ← Mor.push_pull]
  exact c.monic.pull_push _

def repeatHom : RankHom (RankIcc (bot_le : ⊥ ≤ u)) c.out.bdl.Cut :=
  by exact (Sb.pair c.row.bdl.gen c.tensor.bdl.gen).leftHom.comp c.inside

lemma repeatHom_apply (x) :
    c.repeatHom x = (tRight c.tensor.bdl.gen).sub (c.inside x) := rfl

lemma repeatScale : c.repeatHom.scale = c.tensor.bdl.rank := by
  rw [repeatHom, RankHom.comp_scale, IndepPair.leftHom_scale, Sb.rk_top,
    show c.inside.scale = 1 from rfl, mul_one]
  rfl

lemma repeat_cut (y : A.bdl.Cut) :
    c.repeatHom (RankIcc.cut bot_le y) = c.cut y := by
  rw [c.repeatHom_apply, c.inside_cut, Crop.cut, Sb.tensor_top]
  rfl

variable [ChargeTensorAPI]

lemma repeat_degree (x) :
    c.out.bdl.d (c.repeatHom x) = ↑c.repeatHom.scale * A.bdl.d x.val := by
  rw [c.repeatHom_apply, c.repeatScale, ← c.inside_degree]
  exact c.neutral.d_tRight ..

omit [ChargeTensorAPI] in
private lemma tilt_net {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (x z : L) (k : ℝ≥0) :
    D z + ↑(-(k * rdist x z)) =
      (D + CutTilt.degree [(2*k,x)]).net k z + ↑(-(k * rk x)) := by
  rw [Degree.net, Degree.add_apply, CutTilt.degree_apply,
    CutTilt.bonus_cons, CutTilt.bonus_nil, add_zero,
    sub_eq_add_neg, ← EReal.coe_neg, add_assoc, add_assoc,
    ← EReal.coe_add, ← EReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
    rdist, gap, gap, inf_comm x]
  congr 2
  ring

lemma repeat_opt (x) (k : ℝ≥0) : ∃ y, ∀ z,
    c.out.bdl.degree z + ↑(-(k * rdist (c.repeatHom x) z)) ≤
      c.out.bdl.degree (c.repeatHom y) + ↑(-(k * rdist (c.repeatHom x) (c.repeatHom y))) := by
  let J : CutTilt c.row.bdl.Cut := [(2*k,c.inside x)]
  refine ⟨c.sliceIso.symm ((c.row.bdl.degree + J.degree).hn.ge k), fun z => ?_⟩
  rw [tilt_net, tilt_net]
  apply add_le_add_left
  rw [c.repeatHom_apply x, c.repeatHom_apply,
    show c.inside (c.sliceIso.symm _) = _ from c.sliceIso.apply_symm_apply _,
    ← c.neutral.ge_bonus_tRight _ J k]
  exact le_trans (Degree.net_le_profit ..) (ge_of_eq (Degree.net_hn_ge ..))

end Sieve
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
