module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Act
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.Wires.Running.RunMap

/-!
# Consequences of clear weather for a performance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)

private theorem move_graph (F : TFun K B.N) (n : B.S.Move) {d}
    (f : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))) :
    B.R.moveSb n ((F.toAF.seq (B.W.eval d)).graphSb f) =
      (F.toAF.seq (B.W.eval d)).graphSb ((B.R.storedAt d).move n f) := by
  rw [← B.R.movePP_map]
  exact (B.R.movePP d n).wireSb_graph_seq F.toAF f

theorem eval_move {m n} (h : w.Move m n) (d) (f : P.arr X Y) :
    π.eval d (P.stored.move m f) = (B.R.storedAt d).move n (π.eval d f) := by
  have g : G.F.graphSb (G.stored.move m (P.ink.map f)) =
      (G.ctrl.run m).wireSb (G.F.graphSb (P.ink.map f)) :=
    (G.ctrl.move_graph ..).symm
  apply ((F.toAF.seq (B.W.eval d)).graphSb_inj (X := X) (Y := Y)).mp
  rw [← move_graph, graph_eval, graph_eval, P.move, g, h]

theorem cost_move (hw : w.Clear t) (m) (f : P.arr X Y) (d) :
    π.cost (P.stored.move m f) d = π.cost f d := by
  obtain ⟨n, h⟩ := hw.move m
  rw [cost, eval_move _ h, Wires.Running.rk_move]
  rfl

theorem free (hw : w.Clear t) {f : P.arr X Y} (hf : P.stored.Supports ⊥ f) (d) :
    (B.R.storedAt d).Supports ⊥ (π.eval d f) := by
  intro m n h
  apply ((F.toAF.seq (B.W.eval d)).graphSb_inj (X := X) (Y := Y)).mp
  rw [← move_graph, ← move_graph, graph_eval]
  exact hw.support d ((G.ctrl.supports_graph_iff ..).mpr ((P.supports ..).mp hf)) h

variable [G.Sound] [H.Sound]

private theorem calibrated_far (hw : w.Clear t) (ch : P.Charted) (f : P.arr X Y)
    {a b ε} (ha : 0 < a) (hab : a < b) (he : 0 < ε) :
    ∃ s, π.Calibrated s a b ε ∧ P.A.Commute f s := by
  obtain ⟨s,h,_⟩ := π.calibrated_pair π ch hw.calibrated ha hab he
  obtain ⟨r,hr,hf⟩ := P.stored.exists_tiny f
  obtain ⟨m, hm⟩ := S.bank_top.sdiff hr
  refine ⟨P.stored.move m s, ?_, hf.commute (P.stored.supports_move ..)
    (disjoint_sdiff_self_right.mono_right hm)⟩
  rwa [Calibrated, cost_move _ hw, cost_move _ hw]

theorem period (hw : w.Clear t) (ch : P.Charted) (f : P.arr X Y)
    (d) (hd : 0 ≤ d) (ε) (he : 0 < ε) :
    ∃ (p : P.arr Y Y) (q : P.arr X X),
      B.W.Delay (π.play p) d ∧ G.rank Y - ε ≤ π.cost p (d+1) ∧
      B.W.Delay (π.play q) d ∧ f ≫ₐ p = q ≫ₐ f := by
  rcases hd.eq_or_lt with e|h
  · subst d
    refine ⟨aid _, aid _, Wires.delay_nonpos le_rfl, ?_, Wires.delay_nonpos le_rfl,
      by rw [Mor.seq_aid, Mor.aid_seq]⟩
    rw [cost_aid, zero_add, max_eq_left zero_le_one, one_mul]
    exact sub_le_self _ he.le
  · obtain ⟨_, hδ, ht⟩ := tune G Y he
    obtain ⟨s, hs, hc⟩ := π.calibrated_far hw ch f h (lt_add_of_pos_right _ zero_lt_one) hδ
    refine ⟨_, _, hs.delay Y, ?_, hs.delay X, Desk.act_of_commute _ _ hc⟩
    simpa only [one_mul] using hs.large ht

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
