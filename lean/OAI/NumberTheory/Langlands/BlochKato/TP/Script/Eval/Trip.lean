module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Canonical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.DuoSquare
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalParadeAPI
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps

/-!
# A parade and effective widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections FundamentalCurve
open scoped Ac
open Filter Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {l : t.Label G} {m : PrimeMotion P G}

open ED
variable [Division] {d : Type} [Fintype d]
  {s : Scalar R} {w : ℝ} {D : Parade P L G d}

structure Trip (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (D : Parade P L G d) (w : ℝ) : Prop extends D.Valid l m s where
  run : l.RunSetup m
  scalar : s.Valid
  pos : 0 < w

/-- Effective twists. -/
abbrev Ticket (D : Parade P L G d) (w : ℝ) := ↥(D.domain w)

namespace Ticket
variable (i : Ticket D w)

abbrev pennant := D i
abbrev width := w + D.shift i
abbrev room := D.T w i
abbrev wire := R.gen i.room
abbrev label := i.pennant.label

lemma pos : 0 < i.width := i.property

end Ticket

namespace Trip
variable (h : Trip l m s D w)
include h

def start : Ticket D w := ⟨0,h.score.zero_mem h.pos⟩

lemma base : h.start.width = w := by rw [Ticket.width,start,h.score.zero,add_zero]

lemma pen : IsPencil s.target (D.domain w) (D.T w) := h.tape ⟨_,h.start.property⟩

lemma upper : Upper (D.domain w) := h.score.upper ⟨_,h.start.property⟩

lemma setup (i : Ticket D w) : i.label.RunSetup m :=
  ⟨(h.obj i.val).toUnitPhase, h.run.arith, h.run.trimmed, h.run.form⟩

lemma facts [ParadeAPI] : D.Facts l s := ParadeAPI.facts h.run h.scalar h.toValid

lemma pennant [PennantAPI] (i : Ticket D w) : i.pennant.Facts l :=
  PennantAPI.facts h.run (h.obj i.val)

lemma ok [PennantAPI] (i : Ticket D w) {f} (hf : l.SlotOK 0 f) : i.label.SlotOK i.width f :=
  (h.pennant i).slotOK.symm ▸ hf.all_width _

variable [TorsionData] [TorsionLaws]

def penRay : Ray Subtype.val (Ticket.room (D := D) (w := w)) := beam h.pen
def ray : Ray Subtype.val (Ticket.wire (D := D) (w := w)) := h.penRay.post R.gen

lemma read {f} (hf : l.SlotOK 0 f) :
    Reads h.penRay (D.slot w f) (fun i => D.eval w f i.val) :=
  beam_reads h.pen (h.toValid.eval w hf)

end Trip

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
