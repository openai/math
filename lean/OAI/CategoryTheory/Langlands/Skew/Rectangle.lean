module

public import OAI.CategoryTheory.Langlands.Skew.Localize
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.CategoryTheory.Langlands.Skew.Action
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.Recover

/-!
# Matching tensor rectangles

As for `GenRed.GenRedRect`, use a Lipschitz estimate to pass
from exact reduction to the calculation result.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model} {A B : Bundle M}

private theorem gap_bound {X Y : M.C} (U V : Sb X) (W : Sb Y) :
    gap (U.tensor W) (V.tensor W) ≤
      len M.C ((U.incl ≫ₐ V.proj).range.obj ⊗ₒ W.obj) := by
  rw [Sb.tensor_eq_push_right, Sb.tensor_eq_push_right]
  refine (Mor.gap_push ..).trans ?_
  let F := tRight W.obj
  rw [(tRight_rightExact _).sub_eq_ker_proj V]
  change gap (F.map U.incl).range (F.map V.proj).ker ≤ _
  rw [gap, Sb.rk_eq, Sb.rk_eq, ← Length.rk,
    ← (len M.C).rk_seq_add (F.map U.incl) (F.map V.proj), add_sub_cancel_right, ← AF.map_seq]
  conv_lhs => rw [← (U.incl ≫ₐ V.proj).factor_incl, F.map_seq]
  exact (Length.rk_seq_le_right ..).trans (Length.rk_le_src ..)

private theorem gap_passive {k} (h : ∀ e, size e B ≤ k)
    {d : ℝ≥0} (U V : Sb (win d A)) (W : Sb (win d B)) :
    gap (U.tensor W) (V.tensor W) ≤ gap U V * k := by
  refine (gap_bound ..).trans ?_
  let Z := (U.incl ≫ₐ V.proj).range.obj
  have kz : Killed d Z := ((killed A d).quot V).sub _
  rw [Sb.gap_eq_rk]
  change len M.C (Z ⊗ₒ W.obj) ≤ len M.C Z * k
  rw [← M.w.mean, ← M.w.mean, ← integral_mul_const]
  refine integral_mono (M.integrable _) ((M.integrable _).mul_const _) (fun e => ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h e) ((M.w.ev e).nonneg Z))
  rw [← eval_passive B e kz]
  refine (M.w.ev e).le_of_profile_le (killed_tensor _ ((killed B d).sub W)) (fun x _ _ => ?_)
  rw [M.w.product, M.w.product]
  exact mul_le_mul_of_nonneg_left ((M.w.ev e).profile_sub _ _) ((M.w.ev e).profile_nonneg ..)

private theorem dist_tensor {k} (h : ∀ e, size e B ≤ k)
    {d : ℝ≥0} (U V : Sb (win d A)) (W : Sb (win d B)) :
    dist (U.tensor W) (V.tensor W) ≤ dist U V * k := by
  change rdist .. ≤ rdist .. * k
  rw [rdist, rdist, add_mul]
  exact add_le_add (gap_passive h U V W) (gap_passive h V U W)

theorem StrictIn.tensor {X Y : Bundle M} {i : Mor X A} {j : Mor Y B}
    (hi : StrictIn i) (hj : StrictIn j) :
    StrictIn (i ⊗ₐ j) := by
  intro d
  rw [win_tensor_map, ← wr_seq_wl]
  exact (monic_passive Y (killed A d) (hi d)).seq
    ((monic_passive A (killed B d) (hj d)).of_iso _ _ (tBraid_nat ..))

namespace Glance

open Filter Topology

variable [LengthComplete M.C] (G : Glance M)

theorem red_tensor (U : Sb (G.F A)) (V : Sb (G.F B)) (d : ℝ≥0) :
    G.red (A := A ⊗ₒ B) (Sb.tensor (X := G.F A) (Y := G.F B) U V) d =
      (G.red U d).tensor (G.red V d) := by
  obtain ⟨_, _, hi, rfl⟩ := G.lift U
  obtain ⟨_, _, hj, rfl⟩ := G.lift V
  rw [← Mor.range_tensor, ← G.tensor_map, G.red_range (hi.tensor hj),
    G.red_range hi, G.red_range hj, win_tensor_map, Mor.range_tensor]

theorem Matches.tensor {G : Glance M} {U : Sb (G.F A)} {V : Sb (G.F B)}
    {u : ∀ d, Sb (win d A)} {v : ∀ d, Sb (win d B)}
    (h : G.Matches U u) (k : G.Matches V v) :
    G.Matches (A := A ⊗ₒ B) (Sb.tensor (X := G.F A) (Y := G.F B) U V)
      (fun d => Sb.tensor (X := win d A) (Y := win d B) (u d) (v d)) := by
  obtain ⟨a, ha⟩ := (isCompact_range (size_continuous A)).bddAbove
  obtain ⟨b, hb⟩ := (isCompact_range (size_continuous B)).bddAbove
  have t := (h.mul_const b).add (k.mul_const a)
  rw [zero_mul, zero_mul, add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun d => div_nonneg dist_nonneg d.coe_nonneg) ?_
  intro d
  dsimp only
  rw [red_tensor, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_triangle _ ((u d).tensor (G.red V d)) _).trans
    (add_le_add (dist_tensor (fun e => hb ⟨_, rfl⟩) _ _ _) ?_)) d.coe_nonneg
  rw [← Sb.braid_push_tensor (G.red V d), ← Sb.braid_push_tensor (v d)]
  exact (Mor.dist_push_le ..).trans (dist_tensor (fun e => ha ⟨_, rfl⟩) _ _ _)

end Glance
end OAI.CategoryTheory.Langlands.Skew
