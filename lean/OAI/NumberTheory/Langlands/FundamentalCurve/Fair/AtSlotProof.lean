module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalAtSlotAPI
public import OAI.NumberTheory.Langlands.LiftPennant
public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Slot jets in renewal -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fair

open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G}
variable [R.NeutralTensor]
variable [SlotMoverAPI] [Jet.SetupAPI]
variable (h : Fair l m) {close : Bool} (c : close = true → R.FormComplete)
include h

local notation "S" => m.D.sub.stage close

theorem jets : SlotJetTheory .all l m.sample :=
  letI := h.ambient
  (h.toPhase.slotSetup h.full).slotJets

omit [R.NeutralTensor] [SlotMoverAPI] in
theorem setup : SlotSetup l m.sample :=
  letI := h.ambient
  h.toPhase.slotSetup h.full

theorem slots : SlotTheory .all l m.sample :=
  letI := h.ambient
  h.setup.slots

include c

theorem hor : (S).Horizontal m.sample close :=
  h.slots.horiz close c

theorem stageSlots : (S).HasSlots l :=
  h.slots.lift (h.hor c).cutExact

theorem ok {w f} (hf : l.SlotOK w f) : ((S).slots l).OK w f :=
  (h.slots.all close c).ok hf

theorem laws : (S).JetLaws S l m.sample :=
  h.jets.jet (h.hor c) (h.hor c).toValid le_rfl

variable {w : ℝ} {g : Profile G}

theorem gok (hg : l.SlotOK w g) : ((S).slots l).GOK w 0 g :=
  (h.stageSlots c).valid.gzero (h.ok c hg)

theorem hasJet (hg : l.SlotOK w g) : (S).HasJet S l m.sample w 0 g :=
  (h.laws c).hasJet (h.gok c hg)

theorem moverLaws : (S).MoverLaws S l m.sample :=
  letI := h.ambient
  h.setup.moverLaws (h.hor c) (h.hor c).toValid le_rfl

theorem hasMover (hg : l.SlotOK w g) : (S).HasMover S l m.sample w 0 g :=
  (h.moverLaws c).mover (h.gok c hg)

variable [SetupPricesAPI]

theorem slot_deg (hg : l.SlotOK w g) :
    (((S).slots l).slot w g).deg = l.slotCost g + (w - g.mass) * g.moment := by
  exact (((S).realize.deg_eq _).symm.trans
    (R.deg_iso ((h.stageSlots c).valid.compare_iso (h.ok c hg)).iso)).trans
    (h.prices.deg hg)

theorem grade_deg (hg : l.SlotOK w g) :
    (((S).slots l).grade w 0 g).deg = l.slotCost g + (w - g.mass) * g.moment := by
  exact ((S).H.deg_iso ((h.stageSlots c).valid.inc_zero_isIso w g).iso).trans
    (h.slot_deg c hg)

theorem slotFacts (hg : l.SlotOK w g) : SlotFacts m close l w g where
  rank X := by
    refine ((S).realize.rank_eq _).trans ?_
    simpa only [h.mult, Profile.mass_zero, sub_zero, one_mul] using!
      (h.hasJet c hg).valid.rank X
  affine X := by
    refine ((S).realize.deg_eq _).trans ?_
    simpa only [h.grade_deg c hg, h.mult, Profile.moment_zero, sub_zero, one_mul] using!
      (h.hasJet c hg).valid.affine X
  mover :=
    (h.hasMover c hg).valid.toCoh.seq (S).realize.coh_mover

end OAI.NumberTheory.Langlands.FundamentalCurve.Fair
