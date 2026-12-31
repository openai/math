module
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-! ## Reduced kernels and prefixes -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace PrefixWork
open Place
open scoped Ac

attribute [local instance] TraceKit.proved
variable {R : Arith} {v : Place R} (e : v.Eval) {X Y : R.C} {a b c : ℝ}

theorem cok {Z} {i : Mor X Y} {p : Mor Y Z} (hy : v.IsLocal Y)
    (h : ExactA i p) (hp : p.Epic) :
    e.len i.range.obj = e.len Y - e.len Z := by
  rw [h.range]
  exact eq_sub_of_add_eq (e.len_exact hy ⟨Sb.incl_monic _,p.exact_ker,hp⟩).symm

theorem sub (a b) {X} (U : Sb X) :
    e.len ((v.reduce a b).sub U).obj = e.trace X (b-a) - e.trace U.quot (b-a) := by
  obtain ⟨h,p⟩ := v.reduce_rightExact a b U.short.exact U.short.epic
  simpa only [AF.sub, TraceKit.len_reduce] using cok e (v.isLocal_reduce ..) h p
theorem bot (hx : v.IsLocal X) : e.len (⊥ : Sb X).obj = 0 :=
  e.subrank_bot hx

theorem gap (hx : v.IsLocal X) (hy : v.IsLocal Y) (f : Mor X Y) (U) :
    e.gap U f.ker = e.len (f.push U).obj := by
  rw [← Mor.pull_bot, ← e.gap_gc hx hy, e.gap_eq hy, sup_bot_eq, bot e hy, sub_zero]

theorem slideBot (h : b ≤ a) (c X) : (v.slide a b a c X).range = ⊥ := by
  rw [(v.reduce_isZero h X).eq_from (v.slide ..), Mor.range_zero]

theorem slide (a b X) {s} (hs : 0 ≤ s) :
    e.len (v.slide a (b-s) a b X).range.obj = e.trace X (b-a) - e.trace X (min s (b-a)) := by
  rcases le_total s (b-a) with h|h
  · have d : a ≤ b-s := by linarith
    rw [min_eq_left h, cok e (v.isLocal_reduce ..) (v.slide_exact d (by linarith) _)
      (v.slide_suffix_epic d b X), TraceKit.len_reduce, TraceKit.len_reduce, sub_sub_cancel]
  rw [min_eq_right h, sub_self, slideBot (by linarith)]
  exact bot e (v.isLocal_reduce ..)

theorem project (h : a ≤ b) (c) (U : Sb X) :
    (v.slide a c b c X).push ((v.reduce a c).sub U) = (v.reduce b c).sub U := by
  unfold AF.sub
  rw [← Mor.range_seq, v.slide_nat, (v.slide_suffix_epic h _ _).range_seq]
theorem union (a b) {X} (U : Sb X) {s} (hs : 0 ≤ s) :
    e.len ((v.slide a (b-s) a b X).range ⊔ (v.reduce a b).sub U).obj =
      e.trace X (b-a) - e.trace U.quot (min s (b-a)) := by
  rcases le_total (b-a) s with h|h
  · rw [slideBot (by linarith), bot_sup_eq, min_eq_right h, sub]
  have d : a ≤ b-s := by linarith
  have G := gap e (v.isLocal_reduce ..) (v.isLocal_reduce ..) (v.slide a b (b-s) b X)
    ((v.reduce a b).sub U)
  rw [e.gap_eq (v.isLocal_reduce ..), ← (v.slide_exact d (by linarith) X).range, sup_comm,
    slide e _ _ _ hs, project d, sub, sub_sub_cancel, min_eq_left h] at G
  rw [min_eq_left h]
  linarith

theorem kernel {A B} [IsBundle A] [IsBundle B] (f : Mor A B)
    (h : R.rk A = R.rk B) (a b) :
    e.len ((v.reduce a b).map f).ker.obj = e.trace f.range.quot (b-a) := by
  have H := e.len_exact (v.isLocal_reduce ..) ((v.reduce a b).map f).short_factor
  obtain ⟨d,p⟩ := v.reduce_rightExact a b f.exact_range (Sb.proj_epic _)
  rw [cok e (v.isLocal_reduce ..) d p, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.len_reduce, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.len_reduce,
    TraceKit.len_reduce, h] at H
  linarith
theorem pushMono {f : Mor X Y} (hf : f.Monic) (hx : v.IsLocal X) (hy : v.IsLocal Y) (U) :
    e.len (f.push U).obj = e.len U.obj := by
  rw [← gap e hx hy, hf.ker, e.gap_eq hx, sup_bot_eq, bot e hx, sub_zero]

theorem projectKer {A B} [IsBundle A] [IsBundle B] (f : Mor A B)
    (h : R.rk A = R.rk B) {a b c} (hab : a ≤ b) (hbc : b ≤ c) :
    e.len ((v.slide a c b c A).push ((v.reduce a c).map f).ker).obj =
      e.trace f.range.quot (c-a) - e.trace f.range.quot (b-a) := by
  have hpull : (v.slide a b a c A).pull ((v.reduce a c).map f).ker =
      ((v.reduce a b).map f).ker := by
    rw [← Mor.ker_seq, ← v.slide_nat, (v.slide_prefix_monic hab hbc B).ker_seq]
  rw [← gap e (v.isLocal_reduce ..) (v.isLocal_reduce ..), Eval.gap,
    ← (v.slide_exact hab hbc A).range, ← Mor.push_pull, hpull,
    pushMono e (v.slide_prefix_monic hab hbc A) (v.isLocal_reduce ..) (v.isLocal_reduce ..),
    kernel e _ h, kernel e _ h]

theorem lower (a b) (U : Sb X) :
    e.Lower U (b-a) ↔ e.len ((v.reduce a b).sub U).obj ≤ 0 := by
  rw [sub, sub_nonpos, Eval.Lower]
  exact ⟨Eq.ge, fun h => (e.trace_le_of_epic U.proj_epic _).antisymm h⟩

theorem lowerMono {X} {U : Sb X} {t s} (hst : s ≤ t) (l : e.Lower U t) : e.Lower U s := by
  rw [show s = 0 - -s by simp, lower, ← project (neg_le_neg hst), ← gap e
    (v.isLocal_reduce ..) (v.isLocal_reduce ..), Eval.gap]
  rw [show t = 0 - -t by simp, lower] at l
  exact sub_nonpos.mpr (l.trans (e.len_nonneg _))

theorem push {A B} [IsBundle A] [IsBundle B] {f : Mor A B}
    (h : R.rk A = R.rk B) {U : Sb A} {s t} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (d : e.Done f.range.quot t) (l : e.Lower (f.push U) (s+t)) : e.Lower U s := by
  rw [← sub_zero (s+t), lower, (v.reduce_rightExact ..).sub_push,
      ← gap e (v.isLocal_reduce ..) (v.isLocal_reduce ..)] at l
  rw [show s = s+t-t by simp, lower, ← project ht, ← gap e
      (v.isLocal_reduce ..) (v.isLocal_reduce ..)]
  refine (e.gap_triangle (v.isLocal_reduce ..) _ _ _).trans (add_nonpos l ?_)
  rw [gap e (v.isLocal_reduce ..) (v.isLocal_reduce ..), projectKer e _ h ht
    (le_add_of_nonneg_left hs), sub_zero, sub_zero, sub_nonpos]
  exact (ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg ..)).mp ((e.trace_le_loss ..).trans d)
public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrefixKit.proved (R : Arith) : PrefixKit R where
  toTraceKit := TraceKit.proved R
  len_reduce_sub := sub
  len_slide_prefix := slide
  len_slide_sup := union
  len_reduce_ker := kernel
  len_push_ker := projectKer
  lower_mono := lowerMono
  lower_of_push := push

end PrefixWork
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
