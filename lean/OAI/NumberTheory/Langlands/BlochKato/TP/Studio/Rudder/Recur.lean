module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Arc
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Brush

/-!
# Paying for a recurrent pencil

Take x-height N^14/q for an arbitrary fixed positive recurrence.
The same pencil works uniformly over spring widths d ≤ N^13/q.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open HB (natScale logScale cubeFee)
open scoped Studio.RowGrowth

namespace Rudder

variable {I : Batch} {π : I.Blocks} {q : RowSeq I Nat.Primes}

lemma period (h : Reef π q) :
    ∃ ℓ, Period q ℓ ∧ logScale^100 ≤ ℓ.felt ∧ ℓ.felt ≤ 2*logScale^100 ∧
      Batch.Flat π.ν (rows ℓ) := by
  have maxqp : QP' (fun n => Real.exp (2*Real.log n ^ 100)) := by growth [huge_N]
  have fit : TimeFit (fun n i => Real.log (q n i).val) := by
    apply (RowQP.uniform maxqp).of_abs_le
    filter_upwards [h.band] with n hn i
    rw [abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (Real.log_pos (by exact_mod_cast (q n i).property.one_lt)).le]
    exact Real.exp_le_exp.mpr (hn i).2
  refine ⟨HT.mk _ fit, HT.draw_mk _ fit, ?_, ?_, ?_⟩
  · ultra
    exact h.band.mono fun _ hn i => (hn i).1
  · ultra
    exact h.band.mono fun _ hn i => (hn i).2
  · ultra [h.flat] with n hn i j hij
    rw [hn i j hij]

lemma recurrence (c ℓ : HT I) (j : ℕ) : ∃ m : HT I, m.felt = c.felt + j*ℓ.felt := by
  induction j with
  | zero => exact ⟨c, by simp⟩
  | succ j ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m+ℓ, by rw [HT.felt_add, hm, Nat.cast_succ]; ring⟩

lemma spring_width {d : HB I} {ℓ : HT I} (hq : Period q ℓ) (hd : Spring d q) :
    0 ≤ d ∧ d ≤ natScale^13*ℓ.back := by
  constructor
  · ultra
    exact hd.mono fun _ hn i => (hn i).1
  · ultra
    filter_upwards [((draw ℓ).iff.mp hq), hd] with n eq hn i
    rw [eq i, Real.exp_neg, Real.exp_log (by exact_mod_cast (q n i).property.pos)]
    simpa only [div_eq_mul_inv] using (hn i).2

lemma yield_height {c ℓ m : HT I}
    (hc : logScale^4 ≤ c.felt) (hl : logScale^100 ≤ ℓ.felt)
    (hm : c.felt + ℓ.felt ≤ m.felt) :
    natScale^100 ≤ m.front * (natScale^14 * ℓ.back) := by row_growth [hc,hl,hm]

lemma cover_height {c ℓ m : HT I}
    (hc : logScale^4 ≤ c.felt) (hl : logScale^100 ≤ ℓ.felt)
    (hm : c.felt + ℓ.felt ≤ m.felt) :
    1000*(c.front*natScale)*(m - HT.const I 0.15).back ≤ natScale^14 * ℓ.back := by
  row_growth [hc,hl,hm]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma Arc.regen (w : Arc I K)
    {P : Packets K} {E : HS I K} {c : HT I} {j : ℕ}
    (he : Broad P E c) (reef : Reef π q) (hj : 0 < j) :
    ∃ C, Pencil π P C ∧ Notch C c q (fun _ _ => j) ∧
    ∀ {x y}, x ≠ y → ∀ {d}, Spring d q →
      ∀ {p : Panel K} {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F →
        F.Guard {seam x y E, mark x (HP.tagPrime q d)} (seam x y C) := by
  obtain ⟨h,he,hh,hc,cu,_,fc,_⟩ := he
  obtain ⟨ℓ,hq,hl,lu,fl⟩ := period reef
  obtain ⟨m,hm⟩ := recurrence c ℓ j
  have fm : Batch.Flat π.ν (rows m) := by
    ultra [hm, fl, fc.of_all π.ν] with n hm fl fc i i' hi
    rw [hm i, hm i', fl i i' hi, fc i i' hi]
  have big : 4 ≤ ℓ.felt := by row_growth [hl]
  have ml : c.felt + ℓ.felt ≤ m.felt := by
    rw [hm]
    ultra [big] with n big i
    exact add_le_add le_rfl (le_mul_of_one_le_left
      ((by norm_num : (0:ℝ) ≤ 4).trans (big i)) (by exact_mod_cast hj))
  have mu : m.felt ≤ logScale^300 := by rw [hm]; row_growth [hc,cu,hl,lu]
  obtain ⟨e,hb⟩ := brush K (s := 0.16) (r := 0.17) (by norm_num) (by norm_num) (by norm_num)
  have ha : 0 ≤ natScale^14*ℓ.back := by row_growth []
  have fa : Batch.Flat π.ν (rows (natScale^14*ℓ.back)) := by
    ultra [fl] with n fl i i' hi
    rw [fl i i' hi]
  have dab := hb.dab m ha
  refine ⟨_, ⟨m,_,hb.stout m P ha, by row_growth [hl], yield_height hc hl ml, mu,
      stroke_flat _ fm fa, fm, fa⟩, ⟨m, dab.cue, ?_⟩, ?_⟩
  · ultra at hm
    ultra
    filter_upwards [hm, (draw ℓ).iff.mp hq] with n hm eq i
    rw [hm i, eq i]
  intro x y hxy d sd p R _ F use
  obtain ⟨hd,du⟩ := spring_width hq sd
  refine w.notch use hxy hq hj big hm he.dab (hb.filled m ha) dab.nonneg dab.short ha
    (by row_growth [] : 0 ≤ c.front * natScale) hd ?_ ?_ (cover_height hc hl ml)
  · obtain ⟨_,hu⟩ := hh.nat_bound
    row_growth [hl,lu,he.dab.thick,hu,hd,du]
  · row_growth [hd,du]

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
