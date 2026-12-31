module

public import OAI.NumberTheory.Langlands.SegmentSat

/-! Characterization of intervals -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

theorem interval_iff {R : Arith} (A B : R.Bundle) :
    A.form.Interval B.form ↔
      ∃ (C : R.Bundle) (i : Mor C.obj A.obj) (p : Mor C.obj B.obj),
        i.SatMono ∧ p.Epic := by
  constructor
  · rintro ⟨q,h⟩
    have hr := (A.rational_form _).mp (Form.d_ne_bot.mp h.hi)
    obtain ⟨i,-,hi⟩ := (segment_mono_iff ..).mp hr.segment_incl
    obtain ⟨p,-,hp⟩ := (segment_epi_iff hr.subbundle B q.proj_epic).mp
      (hr.segment_incl.seq_iff.mp (by rw [Sq.mono_seq_epi, q.span_proj]; exact h))
    exact ⟨hr.subbundle, i, p, hi, hp⟩
  · rintro ⟨C,i,p,hi,hp⟩
    have m := (C.segment_map_mono A _ ((C.monic_map_iff A _).mpr hi.monic)).mpr hi
    exact (m.seq ((C.segment_map_epi B _ (C.epic_map B hp)).mpr hp)).interval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
