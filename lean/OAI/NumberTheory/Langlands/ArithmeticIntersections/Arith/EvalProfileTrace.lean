module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import Mathlib.Tactic.LinearCombination

/-!
## TraceKit: additivity inequalities

Short exact sequences in any coherent scope (no completeness hypotheses);
loss is additive everywhere, by a stronger trace inequality.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace TraceWork

open scoped Ac ENNReal

variable {R : Arith} {v : Place R} (e : v.Eval) {X Y Z : R.C} {a b s t : ℝ}

theorem mon {f : Mor X Y} (hy : v.IsLocal Y) (hf : f.Monic) : e.len X ≤ e.len Y := by
  rw [e.len_exact hy ⟨hf, f.exact_range, Sb.proj_epic _⟩]
  exact le_add_of_nonneg_right (e.len_nonneg _)

theorem epi {f : Mor X Y} (hx : v.IsLocal X) (hf : f.Epic) : e.len Y ≤ e.len X := by
  rw [e.len_exact hx ⟨Sb.incl_monic _, f.exact_ker, hf⟩]
  exact le_add_of_nonneg_left (e.len_nonneg _)

theorem iso (hy : v.IsLocal Y) (i : IsoA X Y) : e.len X = e.len Y :=
  (mon e hy i.hom_monic).antisymm (mon e (hy.of_iso i) i.inv_monic)

theorem lenZero (hx : IsZeroA X) : e.len X = 0 := by
  rw [iso e (v.isLocal_window 0 0) (hx.iso (v.window_isZero le_rfl)), e.len_window]
  simp only [width, sub_self, max_self]

theorem seq (hx : v.IsLocal X) (hy : v.IsLocal Y) {f : Mor X Y} {g : Mor Y Z}
    (h : ExactA f g) (hg : g.Epic) :
    e.len Y = e.len X - e.len f.ker.obj + e.len Z := by
  have h' : ExactA f.range.incl g := (ExactA.epi_seq f.factor_epic).mp (f.factor_incl.symm ▸ h)
  rw [e.len_exact hy ⟨Sb.incl_monic _, h', hg⟩, e.len_exact hx f.short_factor,
    add_sub_cancel_left]

theorem shift (hx : v.IsLocal X) (a : ℝ) : e.len (v.shift a X) = e.len X := by
  calc
    _ = _ := iso e (hx.tensor_left _) (tBraid ..)
    _ = _ := e.len_tensor (v.lineBundle a) hx
    _ = _ := by rw [Bundle.rank_eq_rk, (show R.rk (v.lineBundle a).obj = 1 from v.rk_line a), one_mul]

theorem killed (hab : a ≤ b) (hx : v.Killed (width a b) X) :
    e.len (v.reduce a b X) = e.len X := by
  have p := v.proj_epic a b X
  have m := (v.proj_exact hab X).monic_iff.mpr
    ((v.killed_diff_iff hab).mp (by simpa only [width, max_eq_left (sub_nonneg.mpr hab)] using hx))
  rw [← iso e (v.isLocal_reduce ..) (m.isIso p).iso, shift e hx.isLocal]

theorem killed' (hx : v.Killed (width a b) X) : e.len (v.reduce a b X) = e.len X := by
  rcases le_total a b with h|h
  · exact killed e h hx
  · rw [lenZero e (v.reduce_isZero h X), lenZero]
    exact v.killed_zero_iff.mp (by rwa [← max_eq_right (sub_nonpos.mpr h)])

theorem commute (a b c d X) :
    e.len (v.reduce a b (v.reduce c d X)) = e.len (v.reduce c d (v.reduce a b X)) :=
  iso e (v.isLocal_reduce ..) <|
    (tAssoc ..).trans <| ((tLeft X).iso (tBraid ..)).trans (tAssoc ..).symm

theorem narrow {c d} (h : width a b ≤ width c d) (X) :
    e.len (v.reduce a b (v.reduce c d X)) = e.len (v.reduce a b X) := by
  rw [commute]; exact killed' e ((v.killed_reduce ..).mono h)

theorem equal {c d} (h : width a b = width c d) (X) :
    e.len (v.reduce a b X) = e.len (v.reduce c d X) := by
  rw [← narrow e h.le X, commute, narrow e h.ge]
theorem traceMono (X) : Monotone (e.trace X) := fun _ _ h =>
  epi e (v.isLocal_reduce ..) (v.slide_suffix_epic (neg_le_neg h) 0 X)

theorem nonpos (X) (ht : t ≤ 0) : e.trace X t = 0 :=
  lenZero e (v.reduce_isZero (neg_nonneg.mpr ht) X)

private theorem wid (t : ℝ) : width (-t) 0 = max t 0 := by rw [width, zero_sub, neg_neg]

theorem lenRed (a b X) : e.len (v.reduce a b X) = e.trace X (b - a) :=
  equal e (wid _).symm X

theorem traceRed (a b X t) :
    e.trace (v.reduce a b X) t = e.trace X (min t (b - a)) := by
  rcases le_total t (b-a) with h|h
  · rw [min_eq_left h]; exact narrow e (by rw [wid]; exact max_le_max h le_rfl) X
  · unfold Place.Eval.trace
    rw [min_eq_right h, commute, narrow e (by rw [wid]; exact max_le_max h le_rfl)]
    exact lenRed ..

theorem traceBundle (A : R.Bundle) (t) : e.trace A.obj t = A.rank * max t 0 := by
  rw [Place.Eval.trace, Place.Eval.len_reduce, wid, mul_comm, Bundle.rank_eq_rk]

theorem traceTensor (A : R.Bundle) (X t) : e.trace (A.obj ⊗ₒ X) t = A.rank * e.trace X t :=
  (iso e ((v.isLocal_reduce ..).tensor_left A.obj) (tAssoc ..)).trans
    (e.len_tensor A (v.isLocal_reduce ..))

theorem traceEpi {f : Mor X Y} (hf : f.Epic) (t) : e.trace Y t ≤ e.trace X t :=
  epi e (v.isLocal_reduce ..) ((v.reduce_rightExact _ _).map_epic hf)
theorem traceKilled (hx : v.Killed t X) : e.trace X t = e.len X :=
  killed' e (by rwa [wid, max_eq_left hx.1])

theorem short {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) (t) :
    e.trace Y t ≤ e.trace X t + e.trace Z t := by
  obtain ⟨h',p⟩ := v.reduce_rightExact (-t) 0 h.exact h.epic
  unfold Place.Eval.trace
  rw [seq e (v.isLocal_reduce ..) (v.isLocal_reduce ..) h' p]
  exact add_le_add (sub_le_self _ (e.len_nonneg _)) le_rfl

section
variable {C : Ac} [Abel C] {A B X' Y' Z' : C}

-- Over a short exact sequence and incoming monic z, take the inverse image W.
theorem preimage {i : Mor X' Y'} {p : Mor Y' Z'} (h : ShortExactA i p)
    (S : Sb Z') :
    ∃ (a : Mor X' (p.pull S).obj) (d : Mor (p.pull S).obj S.obj),
      a ≫ₐ (p.pull S).incl = i ∧ d ≫ₐ S.incl = (p.pull S).incl ≫ₐ p ∧ ShortExactA a d := by
  let T := p.pull S
  have m : i.range ≤ T := h.exact.range.trans_le (p.ker_le_pull _)
  have mp : Mor.Sends p T S := fun _ k => k
  refine ⟨T.lift i m, mp.restrict, T.lift_incl .., mp.restrict_incl, ?_, ?_, ?_⟩
  · exact Mor.Monic.of_seq (g := T.incl) (by rw [T.lift_incl]; exact h.monic)
  · intro y
    rw [← S.incl_monic.eq_zero, mp.restrict_incl_apply, h.exact]
    exact exists_congr fun _ => by rw [← T.incl_monic.eq_iff, T.lift_incl_apply]
  · intro z
    obtain ⟨y,k⟩ := h.epic (S.incl z)
    have : y ∈ T := (show p y ∈ S by rw [k]; exact Sb.mem_iff.mpr ⟨_, rfl⟩)
    obtain ⟨y,rfl⟩ := Sb.mem_iff.mp this
    exact ⟨y, S.incl_monic (by rw [mp.restrict_incl_apply,k])⟩

-- Replace first term of a short exact sequence by a quotient.
theorem replace {i : Mor X' Y'} {p : Mor Y' Z'} (h : ShortExactA i p)
    {f : Mor X' A} (hf : f.Epic) :
    ∃ (V : C) (q : Mor Y' V) (a : Mor A V) (b : Mor V Z'), q.Epic ∧ ShortExactA a b := by
  let T := i.push f.ker
  have ker : (i ≫ₐ T.proj).ker = f.ker := by
    rw [Mor.ker_seq, Sb.ker_proj]
    exact h.monic.pull_push _
  obtain ⟨a, ha⟩ := hf.exists_desc (i ≫ₐ T.proj) ker.ge
  have u : T ≤ p.ker := (i.push_le_range _).trans h.exact.range.le
  obtain ⟨b,hb⟩ := T.proj_epic.exists_desc p ((T.ker_proj.le).trans u)
  refine ⟨_, T.proj, a, b, T.proj_epic, ?_, ?_, Mor.Epic.of_seq (by rw [hb]; exact h.epic)⟩
  · rw [Mor.monic_iff_ker]
    apply hf.pull_le_pull.mp ?_ |>.antisymm bot_le
    rw [← Mor.ker_seq, ha, ker, Mor.pull_bot]
  · rw [ExactA.iff_range, ← hf.range_seq a, ha, Mor.range_seq, h.exact.range,
      ← hb, Mor.ker_seq, T.proj_epic.push_pull]

theorem snake {A' B' Z₀ : C} {i : Mor A B} {p : Mor B Z₀} (h : ShortExactA i p)
    {j : Mor A' B'} {q : Mor B' Z'} (h' : ShortExactA j q)
    {f : Mor A A'} {r : Mor A' X'} (m : ShortExactA f r)
    {g : Mor B B'} {s : Mor B' Y'} (n : ShortExactA g s)
    (l : Mor Z₀ Z') (k : Mor X' Y')
    (t : i ≫ₐ g = f ≫ₐ j) (u : p ≫ₐ l = g ≫ₐ q)
    (e : j ≫ₐ s = r ≫ₐ k) : Nonempty (IsoA l.ker.obj k.ker.obj) := by
  let W := p.pull l.ker
  have pull : W = g.pull j.range := by
    rw [h'.exact.range, ← Mor.ker_seq, ← u, Mor.ker_seq]
  obtain ⟨a,b,ha,_,w⟩ := preimage h l.ker
  change Mor A W.obj at a
  change a ≫ₐ W.incl = i at ha
  obtain ⟨d,hd⟩ := h'.monic.exists_lift (W.incl ≫ₐ g) (by
    rw [Mor.range_seq, Sb.range_incl, Mor.push_le_iff]; exact pull.le)
  have md : d.Monic := Mor.Monic.of_seq (g := j) (hd.symm ▸ W.incl_monic.seq n.monic)
  have ad : a ≫ₐ d = f := h'.monic.cancel.mp <| by
    rw [Mor.seq_assoc, hd, ← Mor.seq_assoc, ha, t]
  have rk : d.range = r.pull k.ker := by
    rw [← Mor.ker_seq, ← e, Mor.ker_seq, ← n.exact.range]
    apply h'.monic.push_injective
    rw [← Mor.range_seq, hd, Mor.range_seq, Sb.range_incl, pull, Mor.push_pull,
      Mor.push_pull, inf_comm]
  have ker : (d ≫ₐ r).ker = b.ker := by
    rw [Mor.ker_seq, ← m.exact.range, ← ad, Mor.range_seq, md.pull_push, w.exact.range]
  have ra : (d ≫ₐ r).range = k.ker := by
    rw [Mor.range_seq, rk, m.epic.push_pull]
  rw [← ra]
  exact ⟨w.epic.iso (d ≫ₐ r).factor_epic (by rw [Mor.ker_factor, ker])⟩

end
theorem ker (hab : a ≤ b) (X) :
    v.Killed (b-a) (v.trans a b X).ker.obj ∧
      e.trace X (b-a) = e.len (v.trans a b X).ker.obj + R.rk X * (b-a) := by
  obtain ⟨A,p,det,ep⟩ := R.cover' X
  have : IsBundle A := ⟨det⟩
  have h : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, ep⟩
  have := IsBundle.of_monic h.monic
  obtain ⟨i⟩ := snake (v.shift_exact a h) (v.shift_exact b h)
    (v.proj_short hab _) (v.proj_short hab _) (v.trans ..) ((v.reduce a b).map _)
    (v.trans_nat ..) (v.trans_nat ..) (v.proj_nat ..)
  have k := (v.killed_reduce ..).of_monic ((v.reduce a b).map p.ker.incl).ker.incl_monic
  refine ⟨?_,?_⟩
  · rw [width, max_eq_left (sub_nonneg.mpr hab)] at k
    exact k.of_iso i
  · rw [← lenRed, iso e k.isLocal i]
    obtain ⟨d,c⟩ := v.reduce_rightExact a b h.exact ep
    have H := seq e (v.isLocal_reduce ..) (v.isLocal_reduce ..) d c
    rw [Place.Eval.len_reduce, Place.Eval.len_reduce, R.rk_exact h, width,
      max_eq_left (sub_nonneg.mpr hab)] at H
    linear_combination -H
theorem ker' (ht : 0 ≤ t) (X) :
    v.Killed t (v.trans 0 t X).ker.obj ∧
      e.trace X t = e.len (v.trans 0 t X).ker.obj + R.rk X * t := by
  simpa only [sub_zero] using ker e ht X

theorem gain {f : Mor X Y} (hf : f.Monic) (ht : 0 ≤ t) :
    e.trace X t + (R.rk Y - R.rk X) * t ≤ e.trace Y t := by
  have m : ((v.shift 0).map f).Sends (v.trans 0 t X).ker (v.trans 0 t Y).ker := by
    rw [Mor.sends_iff_pull, ← Mor.ker_seq, v.trans_nat]
    exact Mor.ker_le_seq ..
  have mm : m.restrict.Monic := Mor.Monic.of_seq (by
    rw [m.restrict_incl]; exact (Sb.incl_monic _).seq ((v.shift_exact 0).map_monic hf))
  rw [(ker' e ht _).2, (ker' e ht Y).2]
  linear_combination mon e (ker' e ht Y).1.isLocal mm

theorem traceMon {f : Mor X Y} (hf : f.Monic) (t) : e.trace X t ≤ e.trace Y t := by
  rcases le_total 0 t with h|h
  · refine le_trans (le_add_of_nonneg_right ?_) (gain e hf h)
    rw [R.rk_exact ⟨hf, f.exact_range, Sb.proj_epic _⟩, add_sub_cancel_left]
    exact mul_nonneg (R.rk_nonneg _) h
  rw [nonpos e _ h]; exact e.trace_nonneg ..

theorem traceIso (i : IsoA X Y) (t) : e.trace X t = e.trace Y t :=
  (traceEpi e i.inv_epic t).antisymm (traceEpi e i.hom_epic t)
theorem add {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    e.trace X s + e.trace Z t ≤ e.trace Y (s+t) := by
  let S := (v.trans 0 t Z).ker
  obtain ⟨a,b,_,_,w⟩ := preimage (v.shift_exact 0 h) S
  obtain ⟨k,d⟩ := ker' e ht Z
  obtain ⟨V,q,_,_,ep,u⟩ := replace w (v.proj_epic (-s) 0 X)
  have kv : v.Killed (s+t) V := by
    rw [add_comm]; apply Place.Killed.ext_width _ k u.exact
    simpa only [wid, max_eq_left hs] using v.killed_reduce (-s) 0 X
  have H := traceEpi e ep (s+t)
  rw [traceKilled e kv, e.len_exact kv.isLocal u] at H
  have G := gain e (((v.shift 0).map g).pull S).incl_monic (add_nonneg hs ht)
  have rk : R.rk S.obj = 0 := R.rk_eq_zero.mpr k.isLocal.isTorsion
  rw [v.rk_shift, R.rk_exact w, v.rk_shift, rk, R.rk_exact h, traceIso e (v.shiftUnit Y)] at G
  rw [d]
  change e.len (v.reduce (-s) 0 X) + (e.len S.obj + _) ≤ _
  linear_combination H + G + mul_nonneg (R.rk_nonneg Z) hs

theorem lossEq (hx : v.IsLocal X) : e.loss X = ENNReal.ofReal (e.len X) := by
  obtain ⟨t,h⟩ := hx
  apply le_antisymm
  · refine iSup_le fun s => ENNReal.ofReal_le_ofReal ?_
    rw [← traceKilled e (h.mono (le_max_right s t))]
    exact traceMono e X (le_max_left ..)
  · rw [← traceKilled e h]; exact e.trace_le_loss ..
theorem lossShort {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g) :
    e.loss Y = e.loss X + e.loss Z := by
  apply le_antisymm
  · refine iSup_le fun t => (ENNReal.ofReal_le_ofReal (short e h t)).trans ?_
    exact ENNReal.ofReal_add_le.trans (add_le_add (e.trace_le_loss ..) (e.trace_le_loss ..))
  · unfold Place.Eval.loss
    rw [ENNReal.iSup_add]
    refine iSup_le fun s => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun t => ?_
    rw [← ENNReal.ofReal_add (e.trace_nonneg ..) (e.trace_nonneg ..)]
    refine le_trans (ENNReal.ofReal_le_ofReal <| le_trans ?_
      (add e h (le_max_right s 0) (le_max_right t 0))) (e.trace_le_loss ..)
    exact add_le_add (traceMono e X (le_max_left ..)) (traceMono e Z (le_max_left ..))

theorem lossTensor (A : R.Bundle) (X) :
    e.loss (A.obj ⊗ₒ X) = ENNReal.ofReal A.rank * e.loss X := by
  have n : 0 ≤ A.rank := A.rank_eq_rk ▸ R.rk_nonneg _
  simp only [Place.Eval.loss, traceTensor, ENNReal.ofReal_mul n,
    ENNReal.mul_iSup]

public theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TraceKit.proved (R : Arith) : TraceKit R where
  trace_mono := traceMono
  trace_of_nonpos := fun {_} e X {_} => nonpos e X
  len_reduce := lenRed
  trace_reduce := traceRed
  trace_bundle := traceBundle
  trace_tensor_bundle := traceTensor
  trace_le_of_epic := traceEpi
  trace_le_of_monic := traceMon
  trace_iso := traceIso
  trace_eq_len := traceKilled
  trace_ker := fun {_} e {_ _} h X => (ker e h X).2
  trace_short := short
  trace_short_add := fun {_} e {_ _ _ _ _} h {_ _} s t => add e h s t
  loss_short := lossShort
  loss_eq_len := lossEq
  loss_tensor_bundle := lossTensor

end TraceWork
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
