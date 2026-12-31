module

public import OAI.NumberTheory.Langlands.ContactAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Comparing depth using marker windows

Tools to identify the contact depth by squeezed upper/lower bounds, using the
evaluation traces of concrete markers on witness tapes.
-/

public section
namespace OAI.NumberTheory.Langlands

open FundamentalCurve
open ArithmeticIntersections Arith
open scoped Ac ENNReal

namespace ArithmeticIntersections.Arith.Place.Eval
variable {R : Arith} {v : R.Place} [TraceKit R] {e : v.Eval}

lemma Lower.le_of_done {A : R.Bundle} {U : Sb A.obj} {s t : ℝ} (h : e.Lower U s)
    (ht : e.Done U.quot t) (ha : 0 < A.rank) :
    ENNReal.ofReal s ≤ ENNReal.ofReal t := by
  have hle := (e.trace_le_loss U.quot s).trans ht
  have hs := (ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg _ _)).mp hle
  rw [h] at hs
  have hst := hs.trans (e.trace_le_of_epic U.proj_epic t)
  rw [e.trace_bundle, e.trace_bundle] at hst
  replace hst := le_of_mul_le_mul_left hst ha
  simpa using ENNReal.ofReal_le_ofReal hst
lemma not_lower_of_trace_zero {A : R.Bundle} {U : Sb A.obj} {s : ℝ} (hs : 0 < s)
    (ha : 0 < A.rank) (hz : e.trace U.quot s = 0) :
    ¬ e.Lower U s := by
  intro h
  rw [h, e.trace_bundle, max_eq_left hs.le] at hz
  exact (mul_pos ha hs).ne' hz

lemma Done.push {X Y : R.C} {U : Sb X} {f : Mor X Y} (hf : f.IsIso)
    {t} (ht : e.Done U.quot t) : e.Done (f.push U).quot t := by
  let i := U.proj_epic.iso (hf.epic.seq (f.push U).proj_epic)
    (by rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, hf.monic.pull_push])
  unfold Done Eval.loss
  simp only [← e.trace_iso i]
  exact ht
end ArithmeticIntersections.Arith.Place.Eval

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

namespace ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G} {w : ℝ} {H A C : Profile G}

lemma BraidOK.left_lt (h : l.BraidOK w H A C) : A.mass < w := by
  refine lt_of_le_of_lt ?_ h.broad
  rw [Profile.mass_add]
  exact le_add_of_nonneg_left (Profile.mass_nonneg _)

lemma BraidOK.right_lt (h : l.BraidOK w H A C) : C.mass < w := by
  refine lt_of_le_of_lt ?_ h.broad
  rw [Profile.mass_add, Profile.mass_add]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left H.mass_nonneg) A.mass_nonneg
lemma RegularLsc.slot_ok (_ha : l.RegularLsc A) (firm : Jet.Firm l A) (hw : A.mass < w) :
    l.slots.OK w A :=
  ⟨firm, .inl hw⟩

lemma RegularLsc.rank_slot_pos (ha : l.RegularLsc A) (hl : l.HasSlots)
    (firm : Jet.Firm l A) (hw : A.mass < w) (hpos : 0 < A.mass) :
    0 < (l.slots.slot w A).rank := by
  rw [hl.valid.rank (ha.slot_ok firm hw)]
  exact mul_pos hl.valid.mult_pos hpos

end ArithmeticIntersections.Tape.Label

namespace ArithmeticIntersections.PrimeMotion.BraidLaw

open Profile

variable [IsCompactLie G] {B : Base} {m : PrimeMotion B.P G} {L : ℝ}
  {t : Tape B.P L} {l : t.Label G}
  (law : m.BraidLaw l)
  [TraceKit B.R] {v : B.R.Place} (e : v.Eval)
  {b A C : Profile G} {w : ℝ}

include law

lemma done_mark (hb : b.ContactTest)
    (hac : l.BraidOK w 0 A C) (hcovers : b.Covers (Profile.upper A C)) {s}
    (hs : m.contactDepth e b ≤ ENNReal.ofReal s) :
    e.Done (l.mark w A C).quot s := by
  rw [← (law.braid_mark hac).2]
  exact (law.upper e hac hb hcovers hs).push (law.braid_mark hac).1
/-- Lower bound on contact depth via a positive marker. -/
lemma le_depth (hl : l.HasSlots) (hb : b.ContactTest) (hac : l.BraidOK w 0 A C)
    (firm : Jet.Firm l A)
    (hpos : 0 < A.mass) (hcovers : b.Covers (Profile.upper A C)) {s}
    (hs : e.Lower (l.mark w A C) s) :
    ENNReal.ofReal s ≤ m.contactDepth e b := by
  by_cases ht : m.contactDepth e b = ∞
  · exact ht.symm ▸ le_top
  rw [← ENNReal.ofReal_toReal ht]
  exact hs.le_of_done (law.done_mark e hb hac hcovers (ENNReal.ofReal_toReal ht).ge)
    (hac.left.rank_slot_pos hl firm hac.left_lt hpos)

/-- Upper bound on contact depth via stabilization of a marker. -/
lemma depth_le (hl : l.HasSlots) (hb : b.ContactTest)
    (ha : l.RegularLsc A) (hc : l.RegularLsc C) (hw : A.mass < w)
    (firm : Jet.Firm l A)
    (hpos : 0 < A.mass) (hcovers : C.Covers (grow A.shadow b.shadow)) {s}
    (hs : e.Done (l.mark w A C).quot s) :
    m.contactDepth e b ≤ ENNReal.ofReal s := by
  by_contra! h
  obtain ⟨d, hd, hd'⟩ := exists_between h
  have hfin : d ≠ ∞ := (hd'.trans_le le_top).ne
  rw [← ENNReal.ofReal_toReal hfin] at hd hd'
  exact hd.not_ge
    ((law.lower e ha hc hw hb hcovers hd'.le).le_of_done hs
      (ha.rank_slot_pos hl firm hw hpos))

end ArithmeticIntersections.PrimeMotion.BraidLaw
end OAI.NumberTheory.Langlands
