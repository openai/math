module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
import OAI.NumberTheory.Langlands.Quiet
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# Moves and horizontal arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  {G H : Stock K S} {t : Tie G H} {O : Orchestra σ G H} {s : Stage σ S}
variable [Wires.ExtensionKit.{0,0}]
variable {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
  {v : O.motif.Voice B F}

section
omit [Wires.ExtensionKit.{0,0}]

theorem trace_graph {C : Cloud} {D : AF B.N C.N} {φ : B.W.MatMap C.W D}
    (e : φ.Extension) (d : ℝ) {X Y : K} (f : B.W.Mat (F X) (F Y)) :
    e.sub ((F.toAF.seq (B.W.eval d)).graphSb (B.W.coeff f d)) =
      ((F.toAF.seq D).seq (C.W.eval d)).graphSb (C.W.coeff (φ.app f) d) := by
  rw [AF.graphSb_eq_range, AF.graphSb_eq_range, AF.seq_map, AF.seq_map,
    e.sub_range, e.arr_add, e.arr_seq, e.arr_coeff, e.arr_eval, e.arr_eval]
  rfl

end

variable (ho : O.Laws t) (sings : O.Sings w v)
include ho sings

theorem voice_move {m n} (h : w.Move m n) : v.Move m n := by
  intro X Y f
  change v.play (O.stored.move m f) = B.R.stored.move n (v.play f)
  apply B.W.coeff_ext
  intro d
  apply (F.toAF.seq (B.W.eval d)).graphSb_inj.mp
  rw [sings.graph, ho.move, ← G.ctrl.move_graph, h, ← sings.graph]
  exact trace_graph (C := B) (B.R.moveEx n) d (v.play f)

theorem voice_ho (hw : w.Laws t) {d : ℝ} (hd : 0 < d) {X Y}
    (f : H.arr X Y) :
    (w.hor hd).map f = B.W.coeff (v.play (O.ho f)) d := by
  apply (F.toAF.seq (B.W.eval d)).graphSb_inj.mp
  rw [sings.graph, ho.horizontal, ← t.inc.graph, ← hw.horizontal hd, (w.hor hd).graph]

theorem cost_ho [H.Sound] (hw : w.Laws t) {X Y} (f : H.arr X Y) (d : ℝ) :
    O.motif.cost (O.ho f) d = max d 0 * (len H.C).rk f := by
  rw [← v.cost, Wires.crk]
  by_cases hd : 0 < d
  · rw [max_eq_left hd.le, ← voice_ho ho sings hw hd]
    let e := w.hor hd
    have ht : e.sb (X := X) ⊤ = ⊤ := e.hom.wireSb_top
    have hr : e.sb f.range = (e.map f).range := by
      rw [← Mor.push_top, e.push, ht, Mor.push_top]
    have hz : (len B.C).sb (e.sb f.range) / d = (len H.C).rk f / H.port.W :=
      e.asSpec.size f.range
    rw [hr, Stock.Sound.unit, div_one] at hz
    exact ((div_eq_iff hd.ne').mp hz).trans (mul_comm _ _)
  · have dz := max_eq_right (not_lt.mp hd)
    rw [dz, zero_mul]
    refine le_antisymm ((Length.rk_le_tgt _ _).trans ?_) (Length.rk_nonneg _ _)
    rw [B.W.len_eval, dz, zero_mul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
