module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Cost
import OAI.NumberTheory.Langlands.MapWire
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Charts specialize through the performance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

section

variable {K C : Ac.{0}} [Abel C] (F : AF K C) {X Y : K}

theorem snd_graph (f : Mor (F X) (F Y)) :
    (F.map bip.snd).push (F.graphSb f) = f.range := by
  simpa using (F.push_via_graph f ⊤).symm

theorem inl_graph (f : Mor (F X) (F Y)) (p : Sb (F X)) :
    (F.map bip.inl).push p ≤ F.graphSb f ↔ p ≤ f.ker := by
  suffices (F.map bip.inl).pull (F.graphSb f) = f.ker by
    rw [Mor.push_le_iff, this]
  ext x
  rw [Mor.mem_pull, Mor.mem_ker]
  simpa only [AF.pair, Mor.map_zero, add_zero] using
    (F.pair_mem_graphSb (f := f) (x := x) (y := 0))

end

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

theorem inc_cut (w : Weather G H B F) (d : ℝ) (f : Mor X Y)
    {p : Sb (G.F X)} {q : Sb (G.F Y)} (h : (G.F.map f).push p ≤ q) :
    ((F.toAF.seq (B.W.eval d)).map f).push (w.cut d p) ≤ w.cut d q := by
  by_cases hd : 0 < d
  · rw [w.cut_eq hd, w.cut_eq hd]
    exact (w.sp hd).inc f h
  · rw [Weather.cut, dite_eq_right hd, Mor.push_bot]
    exact bot_le

namespace Performance

theorem graph_eval (d) (f : P.arr X Y) :
    (F.toAF.seq (B.W.eval d)).graphSb (π.eval d f) =
      w.cut d (G.F.graphSb (P.ink.map f)) :=
  π.graph f d

theorem range_le (d) (f : P.arr X Y) :
    (π.eval d f).range ≤ w.cut d (P.ink.map f).range := by
  rw [← snd_graph (F.toAF.seq (B.W.eval d)), graph_eval]
  exact inc_cut w d bip.snd (snd_graph ..).le

theorem le_ker (d) (f : P.arr X Y) :
    w.cut d (P.ink.map f).ker ≤ (π.eval d f).ker := by
  rw [← inl_graph (F.toAF.seq (B.W.eval d)), graph_eval]
  exact inc_cut w d bip.inl ((inl_graph ..).mpr le_rfl)

variable [G.Sound] {p : Sb (G.F X)}

theorem column (c : P.Column p) (d : ℝ) :
    (π.eval d c.e).range = w.cut d p := by
  have h := π.range_le d c.e
  rw [c.range] at h
  apply (len_faithful B.C).sb_eq h
  rw [w.size, Stock.Sound.unit, div_one, c.len_range, mul_comm, ← π.eval_len]
  exact (len B.C).rk_monic (split_monic (π.eval_split d c.split))

theorem row (r : P.Row p) (d : ℝ) :
    (π.eval d r.d).ker = w.cut d p := by
  have h := π.le_ker d r.d
  rw [r.ker] at h
  symm
  apply (len_faithful B.C).sb_eq h
  apply add_right_cancel (b := (len B.C).rk (π.eval d r.d))
  rw [Length.ker_add_rk, Length.rk_epic _ (split_epic (π.eval_split d r.split)),
    w.size, Stock.Sound.unit, div_one, mul_comm, π.eval_len, π.eval_len, ← mul_add, r.len_ker]

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
