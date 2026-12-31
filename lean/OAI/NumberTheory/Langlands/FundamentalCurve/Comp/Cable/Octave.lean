module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Joint

/-! Adjoining one slot to a screen. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


lemma mass_pos (I : Box L) : 0 < t.mass I := div_pos I.mass_pos t.law.g_pos

lemma top_slot (I : Box L) {w} (h : 0 ≤ w) :
    rk (⊤ : (t.S I w).Cut) = t.c*t.mass I :=
  (Sb.rk_top _).trans (t.law.rank _ h)

abbrev lft (I u w) := (t.slot I).gen t.q u w
abbrev rgt (I u w) := (t.slot I).gen t.p u w

abbrev song (I : Box L) : t.Screen := fun w => (t.emitG I w).range

lemma song_size (I : Box L) {w} (h : t.mass I ≤ w) : rk (t.song I w) = t.c*t.mass I := by
  classical
  simpa [song] using t.law.together (s:={I}) (by simp [Set.PairwiseDisjoint]) (w:=w) (by simpa)

lemma inject (I : Box L) {w} (h : t.mass I ≤ w) : (t.emitG I w).Monic := by
  have e := posneg (t.emitG I w)
  rw [t.song_size I h,t.top_slot I ((t.mass_pos I).le.trans h)] at e
  rw [Mor.monic_iff_ker]
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [Sb.rk_bot]
  linarith

lemma song_full (I : Box L) : t.song I (t.mass I) = ⊤ :=
  eq_of_le_of_rk_ge le_top (by rw [t.song_size I le_rfl,t.full (t.mass_pos I).le])

lemma la (I) {u w} (hu : 0 ≤ u) (h : u ≤ w) : (t.lft I u w).IsIso :=
  (t.law.damped I t.hq hu h).iso
lemma ra (I) {u w} (hu : 0 ≤ u) (h : u ≤ w) : (t.rgt I u w).IsIso :=
  (t.law.damped I t.hp hu h).iso

lemma high (I) {u w} (hu : 0 ≤ u) (h : u ≤ w) :
    t.emitG I w ≫ₐ t.head u w = t.lft I u w ≫ₐ t.emitG I u :=
  t.law.emit_rad I t.hq hu h

lemma low (I) {u w} (hu : 0 ≤ u) (h : u ≤ w) :
    t.emitG I w ≫ₐ t.tail u w = t.rgt I u w ≫ₐ t.emitG I u :=
  t.law.emit_rad I t.hp hu h

lemma song_law (I) : Law (t.song I) where
  pre hu h := by rw [←Mor.range_seq,t.high I hu h,(t.la I hu h).epic.range_seq]
  post hu h := by rw [←Mor.range_seq,t.low I hu h,(t.ra I hu h).epic.range_seq]

abbrev octave {t : Cable B L} (H : t.Screen) (I : Box L) : t.Screen := fun w =>
  H w ⊔ t.song I w

lemma Law.oct {t : Cable B L} {H : t.Screen} (f : Law H) (I) :
    Law (octave H I) where
  pre hu h := by unfold octave; rw [Mor.push_sup,f.pre hu h,(t.song_law I).pre hu h]
  post hu h := by
    rw [octave,Mor.push_sup]
    exact sup_le_sup (f.post hu h) ((t.song_law I).post hu h)

variable [Coherent B.R] {t} {H J : t.Screen} {s a u v e w : ℝ}

variable {N y : ℝ}

omit [Coherent B.R] in
lemma octave_full (H : t.Screen) (I) : octave H I (t.mass I) = ⊤ := by
  rw [octave,t.song_full,sup_top_eq]

lemma Law.tail_full (f : Law H) (h : H s = ⊤) : tailcode H s v = ⊤ := by
  have all : test H s (s+v) = ⊤ := by
    apply top_unique
    apply le_test.mpr
    intro u _ hu _ _ i
    rw [←f.pre hu i,h,Mor.push_top,Mor.push_top,(t.hep hu i).range]
    exact le_top
  rw [tailcode,all,Mor.pull_top]

/-- Exact comparison identities for tails. -/
structure Tight (H : t.Screen) : Prop extends Law H where
  same (I) {s v} : 0 ≤ s → 0 ≤ v → tailcode H s v = tailcode (octave H I) (s+t.mass I) v

lemma tight (f : Law H) (e : ∀ I, Echo H (octave H I) N (t.mass I) y)
    (b : ∀ w, 0 ≤ w → rk (H w) ≤ y) : Tight H where
  toLaw := f
  same I {s v} hs hv := by
    rcases hs.eq_or_lt with r|p
    · rw [←r,tail_zero,zero_add,(f.oct I).tail_full (octave_full ..)]
    obtain ⟨w,i,j⟩ : ∃ w, s ≤ w ∧ N < w := ⟨max s (N+1),le_max_left ..,lt_max_of_lt_right (by linarith)⟩
    have m := (t.mass_pos I).le
    have w0 := hs.trans i
    apply (e I).tight f (f.oct I) m p hv i j (b w w0)
    rw [octave_full,t.full m,sub_le_iff_le_add]
    apply (show _ ≤ rk (H _) + rk (t.song I _) from by
      rw [←rk_sup_add_rk_inf]; exact le_add_of_nonneg_right (rk_nonneg _)).trans
    rw [t.song_size I (by linarith)]
    exact add_le_add (b _ (add_nonneg w0 m)) le_rfl

namespace Tight
variable (k : Tight H) (I : Box L)
include k

lemma rate_eq (hs : 0 ≤ s) : rate H s = rate (octave H I) (s+t.mass I) :=
  congrArg rk (k.same I hs zero_le_one)

lemma octave_size (hs : 0 ≤ s) :
    rk (octave H I (s+t.mass I)) = rk (H s) + t.c*t.mass I := by
  have m := (t.mass_pos I).le
  have a := ((k.oct I).delay_area m).total (delay_fall _ m) hs
  rw [zero_add,octave_full,t.full m] at a
  rw [←k.integral hs,←sub_eq_iff_eq_add,←a]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hs] at hx
  exact (k.rate_eq I hx.1).symm
lemma octave_le (hs : 0 ≤ s) (h : s ≤ w) :
    test H s w ≤ test (octave H I) (s+t.mass I) w := by
  have v := sub_nonneg.mpr h
  have m := (t.mass_pos I).le
  have g := k.oct I
  rw [k.decomp hs v (add_sub_cancel ..)]
  apply sup_le (le_trans le_sup_left g.raw)
  rw [k.same I hs v,←t.trimL v (by linarith)
      (show w ≤ s+t.mass I+(w-s) by linarith),Mor.seq_push]
  exact le_trans (Mor.push_mono _ (Mor.push_le_iff.mpr (show tailcode _ _ _ ≤ _ from le_rfl)))
    (tail_test _ (by linarith))

lemma octave_test (hs : 0 ≤ s) (h : s+t.mass I ≤ w) :
    test (octave H I) (s+t.mass I) w = test H s w ⊔ t.song I w := by
  have v := sub_nonneg.mpr h
  have m := (t.mass_pos I).le
  have g := k.oct I
  apply le_antisymm _ (sup_le (k.octave_le I hs (by linarith)) (le_trans le_sup_right g.raw))
  rw [g.decomp (add_nonneg hs m) v (add_sub_cancel ..), ←k.same I hs v]
  apply sup_le (sup_le_sup k.raw le_rfl)
  apply le_trans _ le_sup_left
  rw [tail_push _ hs v (show s ≤ s+t.mass I by linarith) (add_sub_cancel ..)]
  exact inf_le_left

end Tight

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
