module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Critical
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
import OAI.NumberTheory.Langlands.Splits

/-! Critical-width evaluation in a phase -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase
open FundamentalCurve Arith

variable {R : Arith} [Ambient R]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  {l : t.Label G} {m : PrimeMotion P G}

theorem critical [Jet.SetupAPI] [SlotsAPI]
    (h : l.Phase m) (full : t.Full) {f : Profile G}
    (hf : l.SlotOK f.mass f) (pos : 0 < f.mass)
    (n : WireClass.all.OK (t.T f.mass)) :
    let S := m.D.sub.stage false
    (S.F.bundle n.inN).Fluid ((S.slots l).slot f.mass f) (S.eval l f.mass f n) := by
  intro S
  have s := (h.slotSetup full).slots
  have a : S.HasSlots l := s.lift (s.horiz false (by simp)).cutExact
  exact a.critical s.ambient h.tape (s.all false (by simp)) hf pos (h.slot_splits _) n

