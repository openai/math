module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer
public import OAI.NumberTheory.Langlands.BlochKato.SR.Ink.Ink
import OAI.NumberTheory.Langlands.BlochKato.SR.Graph.GraphMean
import OAI.NumberTheory.Langlands.BlochKato.SR.Yard.StrokeYard
import OAI.NumberTheory.Langlands.BlochKato.SR.Cold

/-!
# Docking

Cooling part of the normalized transfer route, P9 §42. Input:
a C¹ family Q of main covariances near a parameter x such
that Q(x) is strictly below I. We must bring it to I with
cooling steps and midpoints; have auxiliary blocks of our
choice for independent inputs.

`Dock` encodes local attainability, using the following pulses:

* First auxiliary column; time varying, smooth, strictly positive.
* Positive and negative graph; fixed nonnegative time.

We can dock, by preparing varying auxiliary covariances
(`Yard`), pulsing graphs, and two midpoints.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open scoped _root_.Matrix _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius Topology ComplexOrder
open Ink Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive Dock (x : E) (Q : E → Cov.Point (PairIx ι)) : (E → Cov.Point (FullIx ι)) → Prop
  | leaf (D) : Dock x Q (fun y => (Q y).prod D)
  | aux {f} (h : Dock x Q f) {t : E → ℝ} (ht : Cg x t) (hp : 0 < t x) :
    Dock x Q (fun y => Cov.cold (f y) (auxCol ι) (t y))
  | graph {f} (h : Dock x Q f) (m : Bool) {t : ℝ} (hp : 0 ≤ t) :
    Dock x Q (fun y => Cov.cold (f y) (graphCol ι m) t)
  | mid {f g} (h : Dock x Q f) (k : Dock x Q g) :
    Dock x Q (fun y => Cov.mid (f y) (g y))
  | congr {f g} (h : Dock x Q f) (e : f =ᶠ[𝓝 x] g) : Dock x Q g

lemma aux_rank : (auxCol ι).rank = Fintype.card ι :=
  Cold.rank_extend_bot Yard.rank_finCol _

lemma graph_rank (m) : (graphCol ι m).rank = Fintype.card (PairIx ι) :=
  Graph.rank_col m

namespace Dock

variable {x : E} {Q : E → Cov.Point (PairIx ι)}

lemma smooth (hq : InkAt x Q) {f} (h : Dock x Q f) : InkAt x f := by
  induction h with
  | leaf => exact block hq contDiffAt_const contDiffAt_const contDiffAt_const
  | aux _ ht _ i => exact Ink.cold i contDiffAt_const (fun _ => aux_rank) ht
  | graph _ _ _ i => exact Ink.cold i contDiffAt_const (fun _ => graph_rank _) contDiffAt_const
  | mid _ _ i j => exact Cov.contDiffAt_mid i j
  | congr _ e i => exact i.congr_of_eventuallyEq (e.symm.fun_comp _)

private lemma yard {g} (h : Yard x g) :
    Dock x Q (fun y => (Q y).prod (g y)) := by
  induction h with
  | const => exact leaf _
  | @pulse C t ht =>
    obtain ⟨r,hr⟩ := exists_lt (t x)
    let s y := t y - r
    have hs : Cg x s := ht.sub contDiffAt_const
    refine ((leaf (Cov.cold C (finCol ι) r)).aux hs
      (sub_pos.mpr hr)).congr (.of_forall fun y => ?_)
    dsimp only
    rw [show auxCol ι = Matrix.fromRows 0 (finCol ι) from rfl,
      Cold.right _ _ Yard.rank_finCol, ← Cov.cold_add, show r + s y = t y by unfold s; ring]
  | mid _ _ i j =>
    refine (i.mid j).congr (.of_forall fun y => ?_)
    dsimp only
    rw [Cov.mid, Cov.mid, Cov.line_prod, Cov.line_self]
  | congr _ e i => exact i.congr (e.mono fun y ey => by dsimp only; rw [ey])

lemma dock [Nonempty ι] (hq : InkAt x Q) (h : (1-(Q x).val).PosDef) :
    Dock x Q (fun _ => (1 : Cov.Point (PairIx ι)).prod 1) := by
  obtain ⟨l,hl⟩ := Graph.target hq h
  have h0 := hl.self_of_nhds
  obtain ⟨hd,hr⟩ := Graph.ink h0 hq
  let t := Real.log l / 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg h0.big.le) (by norm_num)
  have e : Real.exp (2*t) = l := by
    rw [show 2*t = Real.log l by unfold t; ring, Real.exp_log (zero_lt_one.trans h0.big)]
  have d : Dock x Q _ := yard (Yard.available hd)
  have g : Dock x Q (fun y => ((Q y)⁻¹).prod (Graph.R l (Q y))) :=
    ((d.graph false ht).mid (d.graph true ht)).congr (hl.mono fun _ hy => hy.mean _ _ e)
  refine (g.mid (yard (Yard.available (Cov.contDiffAt_inv hr)))).congr
    (.of_forall fun y => ?_)
  symm
  rw [Cov.eq_mid_iff, Cov.Point.val_prod, Cov.Point.val_one, Matrix.fromBlocks_one,
    Matrix.one_mul, Matrix.mul_one, ← Cov.Point.val_inv, Cov.inv_prod, inv_inv]

end Dock
end OAI.NumberTheory.Langlands.BlochKato.SR
