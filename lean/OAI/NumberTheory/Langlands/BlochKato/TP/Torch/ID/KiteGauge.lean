module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.KiteAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapDepth

/-! # Kite to gauge, by overlap descent -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith FundamentalCurve

private theorem dropRank {R : Arith} {A : R.Bundle} {K : A.Cut} (h : A.Rational K) :
    (A.drop K).rank = A.rank - rk K :=
  (R.rank_iso h.quotBundle.iso).trans h.rank_quot

section Placement
variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G]
    {D : R.wires.SubRightAct (TimeGroup G)} {X : R.N} {K Y : R.wires.pred X}

private theorem eval_clear (z : TimeGroup G) (h : (R.ofN X).Clear Y) :
    D.eval z Y = Y := by
  obtain ⟨U, rfl⟩ := (R.exists_sub_nGen_iff X Y).mpr h
  have e : R.nGen.sub U = R.wires.map U.incl ⊤ := Mor.push_top _ |>.symm
  rw [e, ← D.sub.incl.app_top, ← D.sub.incl.app_map, D.eval_incl,
    (D.action.act z).app_map, (D.action.act z).app_top]

private theorem approx {g : Gauge (D.sub.horiz false).R} (y : (R.ofN X).Clear Y)
    (r : D.DRecord K Y g.U.quot)
    (m : g.B.rank = (R.ofN X).rank - rk K)
    {z i} (h : D.Placement z i) {v d ε} (hd : 0 ≤ d)
    (k : LowKite (R.ofN X) (D.eval z K) Y v d ε) : g.Approx i v d ε := by
  have rr := h.record r
  rw [eval_clear z y] at rr
  let e := rr.iso.some
  have u : ((R.ofN X).drop (D.eval z K)).rank = (R.ofN X).rank - rk (D.eval z K) :=
    dropRank k.1
  have t : rk (D.eval z K) = rk K := by
    erw [D.eval_of_mem z r.pl, D.sub.incl.rk_app, (D.action.act z).rk_app]
    rfl
  dsimp only [Gauge.Approx]
  rw [R.deg_iso e, R.deg_iso ((v.reduce 0 d).iso e), m, ← t, ← u,
    v.deg_reduce_translate _ (zero_add (-d)) (add_neg_cancel d) hd]
  exact k.2.2.2

end Placement

open Tower

theorem KiteAPI.of [HaveSpectrum] (p : ∀ {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    (L : T.Level), L.HasPlacements) : KiteAPI where
  gauge {B _ T _ L z v v' d d' ε} hd hd' k := by
    obtain ⟨A, n, K, Y, y, hK, h, h'⟩ := k
    have u : (A.drop K).rank = A.rank - rk K := dropRank h.1
    have u' := sub_pos.mp (u ▸ h.2.2.1)
    let s := L.structured.toWspLaws
    obtain ⟨g, m, r⟩ := s.descend_gauge hK (s.clear_mem y) h.1 y.asRat u' h.2.1
    exact ⟨g, approx y r m L.upright_placement hd (by rw [L.D.eval_one hK]; exact h),
      approx y r m (p L z) hd' h'⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
