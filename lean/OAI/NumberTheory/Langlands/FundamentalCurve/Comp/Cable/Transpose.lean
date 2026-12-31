module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.TuneLevels

/-! Translation of non-negative melodies. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}
structure Transpose (F G : t.Tune) (z c : ℝ) : Prop where
  nonneg : 0 ≤ c
  before : Melodic F z
  after : Melodic G (z+c)
  shift (a) : G (a+c) = F a
  full (a) : a ≤ 0 → F a t.home 0 = ⊤

namespace Transpose
variable {G : t.Tune} {c : ℝ} (h : Transpose F G z c)
include h

omit [Venue B] in
lemma level_shift (a) : level G (a+c) = level F a := by rw [level,h.shift]; rfl

omit [Venue B] in
lemma intro_level {a} (k : a ≤ c) : level G a = t.c := by
  rw [←sub_add_cancel a c,h.level_shift,level,h.full _ (by linarith), Sb.rk_top]
  apply (div_eq_iff (t.mass_pos _).ne').mpr
  exact t.law.rank _ le_rfl

lemma vol {w} (k : z ≤ w) :
    rk (play G (w+c)) = rk (play F w) + t.c*c := by
  rw [h.after.exact_size (by linarith),h.before.exact_size k,←
    intervalIntegral.integral_add_adjacent_intervals (h.after.fall.integrable le_rfl h.nonneg)
      (h.after.fall.integrable h.nonneg (by linarith [h.before.pos]))]
  have a := intervalIntegral.integral_comp_add_right (a:=0) (b:=z) (level G) c
  simp only [h.level_shift, zero_add] at a
  rw [←a,add_comm]
  congr 1
  rw [intervalIntegral.integral_congr (g:=fun _ => t.c)]
  · simp [mul_comm]
  · rw [Set.uIcc_of_le h.nonneg]; exact fun _ i => h.intro_level i.2

lemma long {w} (k : z ≤ w) :
    play G (w+c) = (t.tail w (w+c)).pull (play F w) := by
  have p := h.before.pos.trans k
  have l : w ≤ w+c := by linarith [h.nonneg]
  apply eq_of_le_of_rk_ge
  · refine iSup_le fun a => Mor.push_le_iff.mp ?_
    rw [←sub_add_cancel a c,h.shift]
    exact (dampen _ p l (b := a-c) (by linarith)).trans (le_iSup (fun b => tone (F b) b w) _)
  · let f := t.tail w (w+c)
    have m : f.Epic := t.tep p l
    have n := posneg f
    rw [m.range,t.full p,t.full (p.trans l)] at n
    have b := weight f (f.pull (play F w))
    rw [m.push_pull,inf_eq_right.mpr (by rw [←Mor.pull_bot]; exact Mor.pull_mono _ bot_le)] at b
    rw [h.vol k,←b]
    linarith

lemma screen {u} (p : 0 ≤ u) :
    play G (u+c) = (t.tail u (u+c)).pull (play F u) := by
  have k := le_max_left u z
  have l : u ≤ u+c := by linarith [h.nonneg]
  rw [← h.after.law.pre (p.trans l) (by exact add_le_add_left k c),
    h.long (le_max_right ..), t.splice p l k (by ring),
    h.before.law.pre p k]

lemma initial {u} (p : 0 ≤ u) (k : u ≤ c) : play G u = ⊤ := by
  have b : play F 0 = ⊤ :=
    eq_of_le_of_rk_ge le_top (by rw [zero_rank,zero_rank])
  rw [← h.after.law.pre p (show u ≤ 0+c by linarith),h.screen le_rfl,b,Mor.pull_top,
    Mor.push_top,(t.hep p (by linarith)).range]

lemma block {w u v} (p : 0 ≤ u) (q : u ≤ v) (k : v ≤ w) :
    (t.tail w (w+c)).pull ((t.block u v w).pull (play F u)) =
      (t.block (u+c) (v+c) (w+c)).pull (play G (u+c)) := by
  have n := h.nonneg
  rw [h.screen p,←Mor.seq_pull,←Mor.seq_pull,t.tb p q k (by linarith) (f:=v+c) (by ring),
    cut,cut, Mor.seq_assoc,t.tt p (by linarith) (by linarith)]

lemma tests (a w) :
    test (play G) (a+c) (w+c) = (t.tail w (w+c)).pull (test (play F) a w) := by
  have n := h.nonneg
  apply le_antisymm
  · rw [←Mor.push_le_iff]
    refine le_test.mpr fun u v p q k l => ?_
    rw [Mor.push_le_iff,Mor.push_le_iff,h.block p q k,←Mor.push_le_iff]
    exact in_test _ (by linarith) (by linarith) (by linarith) (by linarith)
  · refine le_test.mpr fun u v p q k l => ?_
    rcases le_total u c with m|m
    · rw [h.initial p m]; exact le_top
    rw [Mor.push_le_iff,←sub_add_cancel u c, ←sub_add_cancel v c,
      ←h.block (by linarith) (by linarith) (by linarith)]
    exact Mor.pull_mono _ (Mor.push_le_iff.mp (in_test _
      (by linarith) (by linarith) (by linarith) (by linarith)))

lemma tape {d} (p : 0 ≤ d) (a) :
    tapeNote G d (a+c) = tapeNote F d a := by
  rw [tapeNote,tailcode,add_right_comm a c d, h.tests]
  rcases le_total 0 a with k|k
  · rw [←Mor.seq_pull,t.trimL p (by linarith) (by linarith [h.nonneg])]
    rfl
  · have z := test_anti (play F) (w:=a+d) k
    rw [test_zero] at z
    rw [top_unique z,Mor.pull_top,Mor.pull_top,tape_full _ _ k]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Transpose
