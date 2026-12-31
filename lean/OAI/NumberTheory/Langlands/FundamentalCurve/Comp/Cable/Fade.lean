module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert.Glow

/-! Right deletions pay a varying system of depths. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}

variable {ι : Type} [Fintype ι]
namespace Concert
variable (c : Concert F ι) {a : ℝ}

abbrev side : Span B := ⟨t.q,0,c.maxD⟩
abbrev dQ (i) (a) := (c.K i).lowerDepth t.q (c.W-a)

lemma fitsQ (i) (p : 0 ≤ a) : c.side.Fits (c.dQ i a) :=
  ⟨depth_pos ..,(depth_mono _ _ (sub_le_self _ p)).trans (c.covers i _)⟩

abbrev fade (a) :=
  mix (c.mic c.side c.W) (fun i => c.side.chunk (c.room i) (c.dQ i a) ⊤)
abbrev weightQ (a x) := rk (c.fade a ⊓ c.side.sp c.stage x)

lemma gone (a) : c.weightQ a ⊥ = 0 := by rw [weightQ,c.side.bot,inf_bot_eq,rk_bot]

lemma weight_mix (p : 0 ≤ a) (U) :
    c.weightQ a (mix (c.bus c.W) (c.inlay U)) = ∑ i, c.dQ i a * rk (U i) := by
  have f := c.split c.side t.hq c.maxD_pos c.pw
  rw [weightQ,sp_mix _ c.side (c.plumb c.pw) f,fade,f.meet,f.size]
  apply Finset.sum_congr rfl
  intro i _
  rw [c.side.strip (c.fitsQ i p),c.side.top,top_inf_eq, inf_comm,
      ← c.side.strip (c.fitsQ i p),c.side.strip_size (c.fitsQ i p),
      c.kept_i,show c.side.a=0 from rfl,sub_zero]


lemma weight_initial :
    c.weightQ 0 c.all = ∑ i, (c.K i).lowerDepth t.q c.W * rk (c.V i) := by
  rw [all,root,c.lift,c.weight_mix le_rfl]
  simp only [dQ,sub_zero]

lemma fade_pay (p : 0 ≤ a) (l : a ≤ c.W) (x) :
    (c.stand a).Charged x t.q (c.weightQ a x - c.weightQ a ((c.stand a).next x)) := by
  apply (c.stand a).charge_piece x c.side (c.fade a)
  apply mix_le
  intro i
  let s := c.side.thru (c.dQ i a)
  have off : s.red.map (t.shorten (c.K i) a c.W) = 0 := by
    have lo : 0 ≤ c.dQ i a := depth_pos ..
    exact shutoff s (t.law.damped (c.K i) t.hq p l).down lo lo (sub_zero _).le
  rw [Till.toll,←Mor.push_le_iff,←Mor.seq_push, mic, ←AF.map_seq]
  apply chunk_push _ _ (c.fitsQ i p)
  have e : s.red.map (t.res c.I (c.K i) c.W ≫ₐ (c.stand a).f) = 0 := by
    change s.red.map (_ ≫ₐ _ ≫ₐ _) = _
    rw [AF.map_seq,AF.map_seq,←Mor.seq_assoc,
      s.paste (h:=t.emit (c.K i) c.W) (t.law.res_emit (c.sub i) c.pw),
      s.fill (h:=t.shorten (c.K i) a c.W) (j:=t.emit (c.K i) a) (t.high _ p l),off,Mor.zero_seq]
  rw [e,Mor.zero_push]
  exact bot_le


lemma fade_step (p : 0 ≤ a) {u} (h : a ≤ u) : c.fade u ≤ c.fade a := by
  apply mix_mono
  intro i
  have k : c.dQ i u ≤ c.dQ i a := depth_mono _ _ (by linarith)
  rw [c.side.strip (c.fitsQ i p), c.side.strip (c.fitsQ i (p.trans h))]
  apply inf_le_inf le_rfl
  rw [Span.ender,Span.ender,
    ←c.side.place.slide_seq_slide (c.fitsQ i (p.trans h)).1 le_rfl k le_rfl, Mor.ker_seq]
  exact Mor.pull_mono _ bot_le

abbrev curve (i a) := rk (c.V i ⊓ c.loud i a)

lemma decrement (p : 0 ≤ a) {u} (e : u = a+c.d) :
    c.weightQ a (c.await a) - c.weightQ u (c.await a) ≤
      ∑ i, c.ν i * (c.d*c.curve i (a-c.m)) := by
  have h : a ≤ u := e.symm ▸ le_add_of_nonneg_right c.pos.le
  have diff (x) : c.weightQ a x - c.weightQ u x =
      gap (c.fade a ⊓ c.side.sp c.stage x) (c.fade u) := by
    rw [gap,inf_right_comm,inf_of_le_right (c.fade_step p h)]
  rw [diff]
  apply (gap_mono_left (inf_le_inf le_rfl (c.side.mono _ (c.envelope a))) _).trans
  rw [←diff,c.weight_mix p,c.weight_mix (p.trans h),←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←sub_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rk_nonneg _)
  unfold dQ ν Box.lowerDepth
  rw [mul_comm _ c.d, ←sub_mul]
  apply mul_le_mul_of_nonneg_right _ (c.K i).band.lower_pos.le

  rw [sub_le_iff_le_add]
  exact max_le
    (by linarith [le_max_left (c.W-u-(c.K i).age*logPrime t.q) 0])
    (add_nonneg c.pos.le (le_max_right ..))

end Concert

open _root_.MeasureTheory

lemma shifted {W m x : ℝ} (p : 0 ≤ m)
    {f : ℝ → ℝ} (h : Antitone f) (lo : ∀ t, t ≤ 0 → f t = x)
    (hi : ∀ t, W-m ≤ t → f t = 0) :
    (∫ a in 0..W, f (a-m)) = (∫ a in 0..W, f a) + m*x := by
  rw [intervalIntegral.integral_comp_sub_right,zero_sub]
  have i (a b) : IntervalIntegrable f volume a b := h.intervalIntegrable
  have e := intervalIntegral.integral_add_adjacent_intervals (i (-m) 0) (i 0 (W-m))
  have r := intervalIntegral.integral_add_adjacent_intervals (i 0 (W-m)) (i (W-m) W)
  rw [←e,←r]

  have lo' : Set.EqOn f (fun _ => x) (Set.uIcc (-m) 0) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun t k => lo t k.2
  have hi' : Set.EqOn f (fun _ => 0) (Set.uIcc (W-m) W) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun t k => hi t k.1
  rw [intervalIntegral.integral_congr lo',intervalIntegral.integral_congr hi']
  simp [add_comm]

namespace Concert
variable (c : Concert F ι)

abbrev loudPay (i) := ∫ a in 0..c.W, c.curve i a

lemma ladder (i) :
    ∑ j ∈ Finset.range c.n, c.d*c.curve i (j*c.d-c.m) ≤
      c.loudPay i + (c.m+c.d)*rk (c.V i) := by
  have h : Antitone (c.curve i) := fun _ _ l =>
    rk_mono (inf_le_inf le_rfl (slot_anti F _ l))
  have h' : Falling (fun a => c.curve i (a-c.m)) :=
    fun _ _ _ _ l => h (by linarith)
  have lo (a) (p : a ≤ 0) : c.curve i a = rk (c.V i) := by
    rw [curve,loud,slot_full F _ p,inf_top_eq]
  have hi (a) (p : c.W-c.m ≤ a) : c.curve i a = 0 := by
    rw [curve,loud,c.tune.slot_short _ ((lt_sub_iff_add_lt.mpr c.last).trans_le p),
      inf_bot_eq,rk_bot]
  apply (h'.integral.mesh c.pos.le c.n).2.trans
  rw [shifted c.pm h lo hi, intervalIntegral.integral_same,lo _ (sub_nonpos.mpr c.pm),
    hi _ le_rfl]
  unfold loudPay
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert
