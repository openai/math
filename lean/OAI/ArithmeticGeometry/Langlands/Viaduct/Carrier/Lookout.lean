module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Spectators
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut

/-!
# Spectators by strong transversality
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}

lemma spectators [R.NeutralTensor] (h : UniversalTransverse (len R.N)) :
    Spectators R where
  through {V} hv t ht htv := by
    obtain ⟨Y, hy⟩ := h.all_sizes t ht
    let X := hv.inN
    obtain ⟨W, f, hw, hf⟩ := h.projection X Y
    let T := R.ofN W
    let g : Mor (V.tensor T).gen (R.ofN (Y ⊗ₒ W)).gen := R.nGen.map f
    have im (x : V.Cut) : rk (g.push (east T x)) = min (rk x) t := by
      have him := hf R.wires (funext (fun Z => rank_top (R.ofN Z))) x (by
        intro Z q
        rw [R.wires_rect]
        exact tile_rank (V := V) (T := R.ofN Z) _ _)
      rw [hy, R.wires_cyl] at him
      exact him
    let c : (V.tensor T).Cut := g.ker
    have hd (x : V.Cut) :
        slack c - slack (c ⊔ east T x) = min (rk x) t := by
      have e := g.gap_gc (east T x) ⊥
      rw [gap, inf_bot_eq, Sb.rk_bot, sub_zero, im, Mor.pull_bot,
        gap_eq, sup_comm] at e
      rw [e, slack, slack]
      dsimp only [c]
      ring
    have sc := hd ⊤
    rw [east_top, sup_top_eq, rank_top, min_eq_right htv,
      show slack (⊤ : (V.tensor T).Cut) = 0 by rw [slack, rank_top, sub_self],
      sub_zero] at sc
    refine ⟨T, c, R.neutral_ofN _, hw, ?_, sc, fun x => by linarith [hd x]⟩
    have hc := R.clear_sub_nGen f.ker
    rw [R.exact_nGen.sub_ker] at hc
    exact hc

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
