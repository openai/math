module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormAdd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Segment
public import OAI.NumberTheory.Langlands.Sq.SqSquare
public import OAI.NumberTheory.Langlands.ProtoAdd.Seg
import OAI.NumberTheory.Langlands.ProtoSaturation

/-!
# The interval calculus on forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form

open scoped Ac

variable {R : Arith} {X Y Z W : R.G}
variable {L : Form X} {M : Form Y} {N : Form Z} {T : Form W}
variable {q : Sq X Y}

theorem segment_iff_sat :
    L.Segment M q ↔ R.protoAdd.Sat L M q :=
  ⟨fun h => { h with }, fun h => { h with }⟩

namespace Segment

variable (h : L.Segment M q)
include h

theorem sat : R.protoAdd.Sat L M q :=
  segment_iff_sat.mp h

theorem lo : L.d q.lo ≠ ⊥ := h.sat.lo

theorem hi : L.d q.hi ≠ ⊥ := h.sat.hi

theorem d_pull (V : Sb Y) : L.d (q.pull V) = L.d q.lo + M.d V := h.sat.pull V

theorem rational_pull (V : Sb Y) :
    L.Rational (q.pull V) ↔ M.Rational V := by
  rw [← d_ne_bot, ← d_ne_bot, h.d_pull, EReal.add_ne_bot_iff, and_iff_right h.lo]

theorem seq_iff {r : Sq Y Z} :
    L.Segment N (q.seq r) ↔ M.Segment N r := by
  rw [segment_iff_sat, segment_iff_sat]
  exact h.sat.seq_iff

theorem seq {r : Sq Y Z} (k : M.Segment N r) :
    L.Segment N (q.seq r) := h.seq_iff.mpr k

theorem bip {r : Sq Z W} (k : N.Segment T r) :
    (L.bip N).Segment (M.bip T) (q.prod r) :=
  segment_iff_sat.mpr (h.sat.prod k.sat)


theorem descend {r : Sq Z W} (k : N.Segment T r)
    {f : Mor X Z} {g : Mor Y W}
    (e : q.Square r f g) (hf : L.Integral N f) :
    M.Integral T g :=
  (intg ..).mp (h.sat.descend k.sat e ((intg ..).mpr hf))

theorem unique {M' : Form Y} (k : L.Segment M' q) : M = M' := by
  simpa using (respects ..).mp (h.sat.unique k.sat)

theorem interval : L.Interval M := ⟨_, h⟩

end Segment

theorem segment_iso (e : IsoA X Y) :
    L.Segment M (.epi e.hom e.hom_epic) ↔ L.reframe e = M := by
  rw [segment_iff_sat, ProtoAdd.sat_iso, respects]

theorem segment_refl (L : Form X) : L.Segment L (.refl X) :=
  segment_iff_sat.mpr (R.protoAdd.sat_refl L)

theorem segment_reframe (L : Form X) (e : IsoA X Y) :
    L.Segment (L.reframe e) (.epi e.hom e.hom_epic) :=
  (segment_iso e).mpr rfl

theorem interval_reframe (L : Form X) (e : IsoA X Y) :
    L.Interval (L.reframe e) :=
  (segment_reframe L e).interval

theorem Interval.refl (L : Form X) : L.Interval L :=
  L.segment_refl.interval

theorem Interval.trans (h : L.Interval M) (k : M.Interval N) : L.Interval N := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact (h.seq k).interval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form
