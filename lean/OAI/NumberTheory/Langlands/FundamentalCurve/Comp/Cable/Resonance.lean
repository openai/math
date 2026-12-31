module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Octave

/-! Survivors on a slot, using the right-deletion identification at width zero. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


def Chords := ∀ ⦃I K : Box L⦄, K ≤ I → ∀ ⦃w⦄, 0 ≤ w →
  t.resG I K w ≫ₐ t.lft I 0 w = t.lft K 0 w ≫ₐ t.resG I K 0

def openSlot (I w) : Mor (t.S I 0).gen (t.S I w).gen :=
  open Classical in
  if h : 0 ≤ w then (t.la I le_rfl h).iso.inv else 0

abbrev signal (I w) := t.openSlot I w ≫ₐ t.emitG I w

variable {u w : ℝ}

lemma closed (I) (h : 0 ≤ w) : t.openSlot I w ≫ₐ t.lft I 0 w = aid _ := by
  rw [openSlot,dite_eq_left h]
  exact IsoA.inv_hom _

lemma opened (I) (h : 0 ≤ w) : t.lft I 0 w ≫ₐ t.openSlot I w = aid _ := by
  rw [openSlot,dite_eq_left h]
  exact (t.la I le_rfl h).iso.hom_inv

lemma access (I) (h : 0 ≤ w) : (t.openSlot I w).IsIso :=
  ⟨_,t.closed I h,t.opened I h⟩

lemma access_pre (I) (h : 0 ≤ u) (k : u ≤ w) :
    t.openSlot I w ≫ₐ t.lft I u w = t.openSlot I u := by
  rw [← (t.la I le_rfl h).monic.cancel,Mor.seq_assoc,
    (t.law.square I).trans t.hq le_rfl h k,t.closed I (h.trans k),t.closed I h]

lemma signal_pre (I) (h : 0 ≤ u) (k : u ≤ w) :
    t.signal I w ≫ₐ t.head u w = t.signal I u := by
  rw [signal,Mor.seq_assoc,t.high I h k,←Mor.seq_assoc,t.access_pre I h k]

lemma signal_range (I) (h : 0 ≤ w) : (t.signal I w).range = t.song I w :=
  (t.access I h).epic.range_seq _

lemma access_res (c : t.Chords) {I K} (k : K ≤ I) (h : 0 ≤ w) :
    t.resG I K 0 ≫ₐ t.openSlot I w = t.openSlot K w ≫ₐ t.resG I K w := by
  rw [← (t.la I le_rfl h).monic.cancel,Mor.seq_assoc,t.closed I h,Mor.seq_aid,
    Mor.seq_assoc,c k h,←Mor.seq_assoc,t.closed K h,Mor.aid_seq]

lemma signal_res (c : t.Chords) {I K} (k : K ≤ I) (h : 0 ≤ w) :
    t.resG I K 0 ≫ₐ t.signal I w = t.signal K w := by
  rw [signal,←Mor.seq_assoc,t.access_res c k h,Mor.seq_assoc,t.law.res_emit k h]

lemma signal_price (I) (h : 0 ≤ w) (x : (t.T w).Cut) :
    rk ((t.signal I w).pull x) = t.c*t.mass I-(rk (x ⊔ t.song I w)-rk x) := by
  have a := (t.signal I w).gap_gc ⊤ x
  rw [Mor.push_top,t.signal_range I h,gap_eq,sup_comm,gap,top_inf_eq,t.top_slot I le_rfl] at a
  linarith

variable [Coherent B.R] {t} {H J : t.Screen} {s a : ℝ}

/-- Slot level. -/
def resonance (H : t.Screen) (I : Box L) (s : ℝ) : (t.S I 0).Cut :=
  ⨅ w, ⨅ (_ : 0 ≤ w), (t.signal I w).pull (test H s w)

lemma resonates (H : t.Screen) (I s) (h : 0 ≤ w) :
    resonance H I s ≤ (t.signal I w).pull (test H s w) :=
  iInf₂_le w h

lemma resonance_anti (H : t.Screen) (I) : Antitone (resonance H I) :=
  fun _ _ k => iInf_mono fun _ => iInf_mono fun _ => Mor.pull_mono _ (test_anti H k)

lemma resonance_mono (I s) (h : ∀ w, 0 ≤ w → H w ≤ J w) :
    resonance H I s ≤ resonance J I s :=
  iInf_mono fun _ => iInf_mono fun _ => Mor.pull_mono _ (test_mono h)

lemma Law.limit_resonance (f : Law H) (I) {x}
    (h : ∀ a, 0 ≤ a → a < s → x ≤ resonance H I a) :
    x ≤ resonance H I s := by
  refine le_iInf₂ fun w hw => Mor.push_le_iff.mp (f.limit_test fun a ha l => ?_)
  exact Mor.push_le_iff.mpr ((h a ha l).trans (resonates H I a hw))

lemma resonance_sub (c : t.Chords) (H : t.Screen) {I K} (k : K ≤ I) (s) :
    (t.resG I K 0).push (resonance H K s) ≤ resonance H I s := by
  refine le_iInf₂ fun w hw => ?_
  rw [Mor.push_le_iff,←Mor.seq_pull,t.signal_res c k hw]
  exact resonates _ _ _ hw

lemma signal_anti (H : t.Screen) (I s) (h : 0 ≤ u) (k : u ≤ w) :
    (t.signal I w).pull (test H s w) ≤ (t.signal I u).pull (test H s u) := by
  rw [←t.signal_pre I h k,Mor.seq_pull (t.signal I w) (t.head u w)]
  exact Mor.pull_mono _ (Mor.push_le_iff.mp (head_test H k))

namespace Tight
variable (f : Tight H) (I : Box L)
include f

lemma signal_size (hs : 0 ≤ s) (h : s+t.mass I ≤ w) :
    rk ((t.signal I w).pull (test H s w)) = t.mass I * rate H s := by
  have m := (t.mass_pos I).le
  rw [t.signal_price I (by linarith),←f.octave_test I hs h,
      (f.oct I).vol (add_nonneg hs m) h,f.octave_size I hs,
      ←f.rate_eq I hs,f.vol hs (by linarith)]
  ring

lemma resonance_eq (hs : 0 ≤ s) (h : s+t.mass I ≤ w) :
    resonance H I s = (t.signal I w).pull (test H s w) := by
  have m := (t.mass_pos I).le
  have hw := (add_nonneg hs m).trans h
  apply le_antisymm (resonates H I s hw)
  refine le_iInf₂ fun v hv => ?_
  rcases le_total v w with l|l
  · exact signal_anti H I s hv l
  · exact (eq_of_le_of_rk_ge (signal_anti H I s hw l)
      (by rw [f.signal_size I hs h,f.signal_size I hs (h.trans l)])).ge

lemma resonance_size (hs : 0 ≤ s) : rk (resonance H I s) = t.mass I * rate H s := by
  rw [f.resonance_eq I hs le_rfl,f.signal_size I hs le_rfl]

lemma survivor (hs : 0 ≤ s) (h : s+t.mass I ≤ w) :
    (t.signal I w).pull (H w) ≤ resonance H I s := by
  rw [f.resonance_eq I hs h]
  exact Mor.pull_mono _ f.raw

/-- Needed for return (ii). -/
lemma scant (h : t.mass I ≤ w) :
    w * rk ((t.emitG I w).pull (H w)) ≤ t.mass I * rk (H w) := by
  have p := (t.mass_pos I).le
  have a := sub_nonneg.mpr h
  have b := (t.emitG I w).gap_gc ⊤ (H w)
  have z := f.octave_size I a
  rw [sub_add_cancel] at z
  rw [Mor.push_top,gap_eq,sup_comm,z,gap,top_inf_eq,t.top_slot I (p.trans h)] at b
  have c := (f.area a (sub_le_self w p)).2
  have d := (f.area le_rfl a).1
  simp only [zero_rank,sub_zero] at d
  rw [show rk ((t.emitG I w).pull (H w)) = rk (H w)-rk (H (w-t.mass I)) by linarith]
  linarith only [mul_le_mul_of_nonneg_left c a,mul_le_mul_of_nonneg_left d p]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Tight
