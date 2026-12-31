module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Blocked
public import OAI.Optimization.Langlands.CompatCallAPI
import OAI.NumberTheory.Langlands.CompatDense
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.ScoreDegree

/-! Scalar criterion via flag jump charges. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Optimization.Langlands

noncomputable section

universe u

open Chart Join Filter Topology
open scoped NNReal


theorem AxialCriterion.proved : AxialCriterion.{u} where
  compat {L} _ _ _ {p d f D E c} hd he hD hE h := by
    refine Degree.compat_of_chain (p := fun _ => True) hD hE trivial trivial
      (fun _ _ => trivial) ?_ ?_
    · exact fun x _ ε hε => ⟨x,trivial,by simpa using hε,
        le_add_of_nonneg_right (by exact_mod_cast hε.le)⟩
    intro n C _ hc s hs hs'
    have hp k := he.ne_bot.mp (hc k)
    let u (i : Fin n) := C.cut i.succ
    let v (i : Fin n) := FlagChain.jump s i.succ
    have hv i : 0 ≤ v i := by
      by_cases hi : i.succ = Fin.last n
      · unfold v FlagChain.jump
        rw [Fin.cons_succ,hi,Fin.snoc_last,sub_zero]
        exact hs' i
      exact FlagChain.jump_nonneg hs (Fin.succ_ne_zero i) hi
    have hmodel : Models p (d + bill u v) (D + (C.point s).degree) := by
      refine hd.add fun x _ => ?_
      rw [Score.degree_apply (C.point s).l2.l1,C.pair_point_ind hs,FlagChain.bonus,
        FlagChain.readout_jump,Fin.sum_univ_succ]
      simp [bill,u,v,mul_comm]
    refine Degree.lovasz_prox_of_energy hD hE (C.point s) (fun b hb => ?_)
    have hread : C.readout E.rawD s = ∑ i, v i * f (u i) := by
      have h0 : E.rawD (C.cut 0) = 0 := by simp [Degree.rawD]
      rw [FlagChain.readout_jump,Fin.sum_univ_succ,h0,mul_zero,zero_add]
      exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (he.rawD_eq_on (hp _))
    rw [E.lovasz_point C hc hs,hread,EReal.coe_le_coe_iff] at hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < (t:ℝ) := NNReal.coe_pos.mpr ht
    rw [hmodel.energy_eq,(hmodel.combine he t).energy_eq,add_comm b]
    refine le_trans ?_ (h u v (fun i => hp _) hv _ ht')
    gcongr


theorem CompatSymmetry.proved : CompatSymmetry.{u} where
  flip h d e := h.symm d e

theorem JoinTheory.of_call [CompatCallAPI.{u}] : JoinTheory.{u} := by
  have := CompatSymmetry.proved.{u}
  have := AxialCriterion.proved.{u}
  have : CallPreservation.{u} := by
    refine ⟨?_⟩
    intro L _ _ _ D E h hs x y hxy hx hy
    exact CompatCallAPI.cell D E h.first h.second h.choose_spec.compat hs hxy hx hy
  exact .of_scalar

