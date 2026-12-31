module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Translate

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open Real (exp)
open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

/-- Support in a time box. -/
def HS.InBox (x : HS I K) (t : HT I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (reps x n i).InBox (reps t n i)

variable {x y : HS I K} {t : HT I}

namespace Slices

@[scoped ultra_rule]
lemma reel_box {f g} (hx : Draw x f) (ht : Draw t g) :
    (reel hx).InBox (reel ht) ↔ ∀ᶠ n in uf.f, ∀ i, (f n i).InBox (g n i) :=
  eventually_congr (by filter_upwards [hx.eventually, ht.eventually] with n hx ht
                       simp only [reel, hx, ht])

end Slices

namespace HS

lemma InBox.short (h : x.InBox t) : x.Short := by
  obtain ⟨c,hc,hc1,hb⟩ := RowQP.bound t.fit
  have e (n) : exp (Real.log (c n)) = c n := Real.exp_log (lt_of_lt_of_le zero_lt_one (hc1 n))
  refine ⟨fun n => Real.log (c n),by simpa only [e] using hc,?_⟩
  filter_upwards [h,hb] with n hn hb i
  apply (hn i).mono
  rw [← Real.exp_le_exp, e]
  exact (Real.exp_le_exp.mpr (le_abs_self _)).trans ((le_abs_self _).trans (hb i))

lemma Short.box (h : x.Short) : ∃ t, 0 ≤ t ∧ x.InBox t := by
  obtain ⟨c,hc,h⟩ := h
  have e : TimeFit (I := I) (fun n _ => max (c n) 0) := by
    apply ((RowQP.uniform hc).max RowQP.one).congr
    filter_upwards with n i
    rw [abs_of_nonneg (le_max_right ..), Real.exp_monotone.map_max, Real.exp_zero]
  refine ⟨HT.mk _ e, ?_, ?_⟩
  · ultra with n i; exact le_max_right ..
  · ultra [h] with n hn i; exact (hn i).mono (le_max_left ..)

@[simp] lemma short_zero : (0 : HS I K).Short := by
  apply InBox.short (t := 0)
  ultra with n i
  simp [Seam.InBox]

lemma Short.add (h : x.Short) (k : y.Short) : (x+y).Short := by
  obtain ⟨t,ht,h⟩ := h.box
  obtain ⟨s,hs,k⟩ := k.box
  apply InBox.short (t := t + s)
  ultra [ht,h,hs,k] with n ht h hs k i z hz
  rw [Seam.add_apply] at hz
  by_cases e : reps x n i z = 0
  · rw [e,zero_add] at hz
    exact (k i z hz).trans (le_add_of_nonneg_left (ht i))
  · exact (h i z e).trans (le_add_of_nonneg_right (hs i))

lemma Short.smul (h : x.Short) (r : HB I) : (r • x).Short := by
  obtain ⟨t,-,h⟩ := h.box
  apply InBox.short (t := t)
  ultra [h] with n h i z hz
  exact h i z (right_ne_zero_of_mul hz)

lemma Short.neg (h : x.Short) : (-x).Short := by simpa using h.smul (-1)

lemma Short.sub (h : x.Short) (k : y.Short) : (x-y).Short := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma Short.turn (h : x.Short) : (turn x).Short := by
  obtain ⟨t,-,h⟩ := h.box
  apply InBox.short (t := t)
  ultra [h] with n h i; exact (h i).flip

lemma Short.translate (h : x.Short) (s : HT I) : (x.translate s).Short := by
  obtain ⟨t,-,h⟩ := h.box
  have hs : TimeFit (fun n i => |reps s n i|) := by simpa [TimeFit] using s.fit
  apply InBox.short (t := t + HT.mk _ hs)
  ultra [h] with n h i z hz
  rw [Seam.translate_apply] at hz
  have hb := h i _ (right_ne_zero_of_mul hz)
  rw [advance_time, ← sub_eq_add_neg] at hb
  apply le_trans _ (add_le_add_left hb _)
  simpa using abs_add_le (z.1.toAdd - reps s n i) (reps s n i)

lemma short_const {x : Seam K} (h : HasCompactSupport x) : (const I x).Short := by
  obtain ⟨t,ht⟩ := Seam.exists_box h
  apply InBox.short (t := HT.const I t)
  ultra with n i; exact ht

lemma Short.compact [CompactSpace K] {f} (h : x.Short) (hx : Draw x f) :
    ∀ᶠ n in uf.f, ∀ i, HasCompactSupport (f n i) := by
  obtain ⟨T,-,h⟩ := hx.short.mp h
  exact h.mono fun n hn i => (hn i).compact

end HS

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Twist

variable {d e : HD I K}

@[simp] lemma allShort_zero : (0 : HD I K).AllShort := fun _ => HS.short_zero

lemma AllShort.add (h : d.AllShort) (k : e.AllShort) : (d+e).AllShort :=
  fun r => (h r).add (k r)

lemma AllShort.neg (h : d.AllShort) : (-d).AllShort := fun r => (h r).neg

lemma AllShort.sub (h : d.AllShort) (k : e.AllShort) : (d-e).AllShort :=
  fun r => (h r).sub (k r)

@[simp] lemma allShort_rect (a) : (rect a : HD I K).AllShort :=
  fun _ => HS.short_zero

@[simp] lemma allShort_mark (j p) : (mark j p : HD I K).AllShort :=
  fun _ => HS.short_zero

lemma allShort_stitch (r : Pair) (h : x.Short) : (stitch r x : HD I K).AllShort := by
  intro u
  simp only [stitch_snd, Finsupp.single_apply]
  split
  · exact h
  · exact HS.short_zero

lemma allShort_seam (j k : ℕ) (h : x.Short) : (seam j k x : HD I K).AllShort := by
  rcases lt_trichotomy j k with e|rfl|e
  · rw [seam_of_lt e]; exact allShort_stitch _ h
  · simp
  · rw [seam_of_gt e]; exact allShort_stitch _ h.turn

lemma SeamsSmall.allShort {d : Paint K} (h : d.SeamsSmall) : (HD.const I d).AllShort :=
  fun r => HS.short_const (h r)

lemma AllShort.compact {f : RowSeq I (Paint K)} (h : d.AllShort) (hd : Draw d f) :
    ∀ᶠ n in uf.f, ∀ i, (f n i).SeamsSmall := by
  have hs : ∀ᶠ n in uf.f, ∀ r ∈ d.2.support, ∀ i, HasCompactSupport ((f n i).2 r) := by
    rw [eventually_all_finset]; exact fun r _ => (h r).compact (hd.snd.get r)
  filter_upwards [hs,hd.snd.support] with n hs ht i r
  by_cases e : r ∈ d.2.support
  · exact hs r e i
  rw [Finsupp.notMem_support_iff.mp (fun g => e (ht i g))]
  exact HasCompactSupport.zero

end Twist

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
