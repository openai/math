module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Drum.DrumPP

import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.BareGenerates
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.SatArrow

/-! # Lifting the jet as a based map -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


namespace Drum
variable {A : T.Atlas} [A.Valid]
    {S : Scene y L .bare} {w : NNReal} {d : Date A L w}
    (r : Drum S d)

variable (H : SeriesInput A S)
include H

theorem fee :
    r.V.deg = -(T.d y (A.kernel y w.property d.lift)).toReal := by
  have eq := (H.good.wire_flat (A.tapeWire w)).deg
  rw [← r.ker, ← H.good.degree, ((S.bundle _).isSat_ker _ _).d_eq, EReal.toReal_coe]
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact (S.R.deg_exact ⟨Sb.incl_monic _, Mor.exact_ker _, r.epic⟩).symm.trans eq

private theorem core_rank [A.Unit] (x : (S.bundle X).Cut) :
    rk (r.stamp H x) = d.f.mass * rk x := by
  have n := (len S.R.G).sb_pull (r.gen X) (r.stamp H x)
  rw [(r.gen_epi X).range, inf_top_eq] at n
  change rk ((r.gen X).pull _) = rk (r.stamp H x) + rk (r.gen X).ker at n
  rw [← S.rk_seen, ← S.rk_seen (r.gen X).ker, r.den H, ← lens,
      r.stamp_spec] at n
  have eq := (H.laws.ready d.room.le).rk_wCut (S.see x)
  rw [S.rk_seen, H.laws.mult, A.mult, one_mul] at eq
  exact (add_left_inj _).mp (n.symm.trans (eq.trans (by rw [← d.mass]; rfl)))

private theorem aff :
    CutAffine _ _ (r.imagePP H) d.f.moment r.V.deg := by
  intro X x hx
  let z := r.stamp H x
  have eq : T.d y (A.jet y w d.lift (S.see x)) =
      T.d y ((A.vertical y).den w d.lift X) + (r.batchObj X).d z := by
    rw [← r.stamp_spec H, lens, ← r.den H, ← H.good.degree, ← H.good.degree]
    exact (S.bundle _).d_pull_epi _ (r.ev_epi X) z
  obtain ⟨ne,add⟩ := H.solid.degree d ((H.good.degree x).symm.trans_ne hx)
  rw [eq, Ne, EReal.add_eq_bot_iff] at ne
  have ⟨hd,hz⟩ := not_or.mp ne
  have td : T.d y ((A.vertical y).den w d.lift X) ≠ ⊤ := by
    rw [← r.den H, ← H.good.degree]; exact Bundle.d_ne_top _ _
  rw [eq, EReal.toReal_add td hd (Bundle.d_ne_top _ _) hz, add_sub_cancel_left,
    ← r.fee H, S.rk_seen, ← H.good.degree] at add
  change (r.batchObj X).d z = ↑(d.f.moment * ((S.bundle X).d x).toReal + r.V.deg * rk x)
  exact (EReal.coe_toReal (Bundle.d_ne_top _ _) hz).symm.trans
    (congrArg _ (add.trans (by ring)))

end Drum

variable {A : T.Atlas} [A.Valid] {S : Scene y L .bare} {w : NNReal}

variable (S) in
/-- Lift to a based functor. -/
structure Desk (d : Date A L w) extends Drum S d where
  J : BasedAddMap S.F.toAF (batch S V)
  read {X : _} (x : (S.bundle X).Cut) :
    toDrum.lens (J.cut x) = A.jet y w d.lift (S.see x)
  rank (E) : S.R.rk (J.c E) = d.f.mass * S.R.rk E
  degree (E) : S.R.deg (J.c E) = S.R.rk E * V.deg + d.f.moment * S.R.deg E

theorem Drum.desk [A.Unit] [BasedLiftAPI false] [BasedTestAPI]
    {d : Date A L w} (r : Drum S d) (H : SeriesInput A S) :
    Nonempty (Desk S d) := by
  have g := H.good.formGenerates
  obtain ⟨J,he,ha⟩ := BasedLiftAPI.additive _ _ _ g (by simp) (r.aff H)
  have hs : J.ScalesRank d.f.mass :=
    BasedTestAPI.scales_rank J g.generic (fun _ x => by
      rw [he]; exact r.core_rank H x)
  refine ⟨⟨r,J,?_,?_,?_⟩⟩
  · intro X x
    rw [he]
    exact r.stamp_spec H x
  · intro E
    exact (S.R.rank_iso (J.fiber.app E)).trans (hs _)
  · intro E
    exact (ha E).trans (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
