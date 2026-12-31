module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Safe
import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Reach
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps

/-!
Packet specialization facts. The actual window dominates the hint (= tangent)
on projection ranks.
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Hom

theorem fn {C : Ac} {S U : RawPP C} (f : S.Hom U) {X Y : C}
    {p : S.pred (bip X Y)} (hp : S.IsFn p) : U.IsFn (f p) := by
  constructor
  · rw [← app_dom, hp.1, app_top]
  · rw [← app_mulVal, hp.2, app_bot]

end OAI.NumberTheory.Langlands.RawPP.Hom

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

theorem Good.rotate {C : Ac.{0}} [Tensor C] {S : WireSys C} {p : WinRead S}
    {d} (h : p.Good d) (X : C) {Y} (q : S.pred Y) :
    p.sp (S.ten.lcyl X q) = p.ten.lcyl X (p.sp q) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, ← h.sp_cyl]
  exact h.obs.sp_map_iso ..

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

open Berth

variable [RankQuotients.{0}] [(roof T).CompactLaws] [(roof T).CompactReadLaws]
  (b : Boat T) {γ : Ultrafilter (Scene T)}

omit [SecondCountableTopology T.K] in section

theorem see_scale : b.see.scale = b.v := max_eq_left b.pos.le

theorem rk_hint {X} (p : b.box.pred X) : rk (b.hint.sp p) = rk p :=
  (b.hint.len p).trans (one_mul _)

theorem rk_see {X} (p : b.box.pred X) : rk (b.see.sp p) = b.v * rk p :=
  (b.see.len p).trans (by rw [see_scale]; rfl)

theorem rk_now (X) : rk (⊤ : b.now.pred X) = b.v * rk (⊤ : b.box.pred X) := by
  rw [← b.see.sp_top, rk_see]

theorem hint_still {X} (p : (roof T).unary.pred X) :
    b.hint.sp (b.still p) = b.still (b.χ.residue p) :=
  b.χ.tangent_read.cyl _ _

theorem see_still {X} (p : (roof T).unary.pred X) :
    b.see.sp (b.still p) = (b.χ.read b.v).ten.cyl b.wrap ((b.χ.read b.v).sp p) :=
  (b.χ.good_read _).sp_cyl _ _

theorem see_plaque (H X) :
    b.see.sp (b.plaque H X) = (b.χ.read b.v).ten.lcyl X ((b.χ.read b.v).sp (b.bar H)) :=
  (b.χ.good_read _).rotate _ _

end

variable [(roof T).Day]

theorem dim {X Y} (f : Mor X Y) (p : b.box.pred X) :
    b.v * rk (b.box.map f (b.hint.sp p)) ≤ rk (b.now.map f (b.see.sp p)) :=
  b.χ.dimming b.pos.le (f ▷ₐ b.wrap) p

theorem good {X Y} {R : b.box.pred (bip X Y)} (h : b.hint.GoodFn R) : b.see.GoodFn R := by
  refine ⟨h.fn, b.now.isFn_of_dom_rk _ ?_ ?_⟩
  · apply eq_of_le_of_rk_ge le_top
    rw [b.rk_now, ← h.sp_fn.1]
    exact b.dim _ _
  · rw [b.rk_now, b.rk_see, h.fn.rk_rel]

omit [T.Valid] [(roof T).CompactLaws] [(roof T).CompactReadLaws] in
theorem reads (z i) : (b.cabin z i).Reads i.pt (Payload.pulse b.P z i) :=
  (scenePt i).reads (Payload.pulse_nonneg ..)

variable {X Y : B.R.NG}

theorem stay_good {f : Mor X Y} (hf : (roof T).wires.Strict f) :
    b.hint.GoodFn (b.stay f) := by
  have pair := b.χ.gloss_good hf
  let c := (roof T).unary.ten.cylHom b.wrap
  refine ⟨c.fn pair.fn, ?_⟩
  rw [Boat.stay, hint_still]
  exact c.fn pair.sp_fn

namespace Link
variable {b} (l : b.Link γ)
include l

theorem output {H} (h : H ≤ b.P) {f : Mor X Y} (hf : (roof T).wires.Strict f) :
    gap (b.now.ran (b.see.sp (b.stay f))) (b.see.sp (b.plaque H Y)) =
      b.v * H.mass * (roof T).wires.score.q b.χ.pt b.v f := by
  let Q := b.χ.read b.v
  let c := Q.ten.cylHom b.wrap
  rw [Boat.stay, see_still, see_plaque]
  change gap (b.now.ran (c _)) _ = _
  erw [← c.app_ran]
  refine (b.χ.braces ..).trans ?_
  rw [l.codim h, b.χ.glass_rank hf b.pos.le]
  ring

variable [(roof T).CoreScores]

theorem go_good (safe : b.Safe) {f : Mor X Y} (hf : (roof T).wires.Strict f) :
    b.hint.GoodFn (b.go f) :=
  ⟨l.toChannel.isFn (l.go hf.rat) (fun z i => (b.reads z i).fn (hf.tr _)), safe.goes hf⟩

theorem leg_good (safe : b.Safe) (aim) {f : Mor X Y} (hf : (roof T).wires.Strict f) :
    b.hint.GoodFn (b.leg aim f) := by
  cases aim
  · exact b.stay_good hf
  · exact l.go_good safe hf

omit [(roof T).Day] [(roof T).CompactLaws] [(roof T).CompactReadLaws] in
theorem rel_leg (aim) {f : Mor X Y} (hf : (roof T).wires.Strict f) :
    l.rel (b.leg aim f) (fun z i =>
      (b.cabin z i).view ((roof T).wires.score.tr (cond aim (z / i.jump) 1) f)) := by
  cases aim
  · simpa only [Bool.cond_false, (roof T).wires.score.tr_one hf.rat] using l.stay f
  · exact l.go hf.rat

omit [(roof T).CompactLaws] [(roof T).CompactReadLaws] in
theorem rel_roll (t : Turn T X Y) :
    l.rel (b.roll t) (fun z i => (b.cabin z i).view (t.compare (z / i.jump) 1)) := by
  have si := t.prov.into.firm.strict
  have sp := t.prov.onto.firm.strict
  have pose (z : (roof T).Z) :
      cond t.aim 1 z = cond (!t.aim) z 1 := by cases t.aim <;> rfl
  simp only [Turn.compare, compareOp, pose]
  have law (z i) := (b.reads z i).view_seq (si.tr (cond (!t.aim) (z / i.jump) 1))
    (sp.tr (cond t.aim (z / i.jump) 1))
  simp_rw [law]
  exact l.toChannel.seq (l.rel_leg _ si) (l.rel_leg _ sp)

theorem stamp_turn (safe : b.Safe) (quote : b.Quoted)
    (t : Turn T X Y) {F} (hd : (roof T).denoms.Has F t.compare) (fit : F ≤ b.P) :
    rk (b.now.ran (b.see.sp (b.roll t))) = b.v * rk (b.box.ran (b.roll t)) := by
  apply le_antisymm
  · rw [← b.rk_see]
    exact rk_mono (b.see.inc bip.snd le_rfl)
  · refine le_trans ?_ (b.dim bip.snd _)
    apply mul_le_mul_of_nonneg_left _ b.pos.le
    have cost : gap ⊤ (b.box.ran (b.hint.sp (b.roll t))) ≤ t.quote := by
      have gi := l.leg_good safe (!t.aim) t.prov.into.firm.strict
      have gp := l.leg_good safe t.aim t.prov.onto.firm.strict
      rw [roll, gi.sp_seq gp]
      exact safe.bound t
    rw [← quote t hd fit, gap, gap, top_inf_eq, top_inf_eq] at cost
    exact (sub_le_sub_iff_left _).mp cost

omit l [(roof T).Day] [(roof T).CoreScores] [RankQuotients] [(roof T).CompactLaws]
  [(roof T).CompactReadLaws] in
theorem turn {F} {d : (roof T).Z → (roof T).Z → Mor X Y}
    (h : (roof T).denoms.Has F d) : ∃ t : Turn T X Y, d = t.compare := by
  rcases ((roof T).isDenominator h).shape with
    ⟨q, m, A, C, cost, i, p, pf, rfl⟩ | ⟨q, m, A, C, cost, i, p, pf, e⟩
  · exact ⟨⟨_, _, _, _, _, _, true, pf, cost⟩, rfl⟩
  · exact ⟨⟨_, _, _, _, _, _, false, pf, cost⟩, funext fun _ => funext fun _ => congrFun₂ e _ _⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem valid (safe : b.Safe) (quote : b.Quoted) (shelter : b.Shelters) :
    l.payload.Valid (roof T).denoms b.P b.χ b.v where
  prof := b.prof
  pos := b.pos
  scale := b.see_scale
  reads := b.reads
  tab_rel h := l.tab h.le
  fix_rel _ := l.stay _
  good hf := b.good (b.stay_good hf)
  erosion {H K} h k _ guard hv X := by
    change b.see.sp (b.plaque K X) ≤ b.see.sp (b.plaque H X)
    rw [see_plaque, see_plaque]
    exact (b.χ.read b.v).ten.lcyl_mono _ (shelter h.le k.le guard hv)
  output h := l.output h.le
  moving hf := ⟨_, l.go hf.rat, (b.good (l.go_good safe hf)).deficit_zero⟩
  stamp hd h := by
    obtain ⟨t, rfl⟩ := turn hd
    exact ⟨_, l.rel_roll t, l.stamp_turn safe quote t hd h.le⟩

end Link
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
