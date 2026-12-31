module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic

/-!
# Jet in a grade or slot

Descended from the port jet by quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open FundamentalCurve Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    (l : t.Label G)

/-- Map from a port to a slot. -/
def portMap (p : Port L) (w : ℝ) (b : Profile G) :
    Mor (p.S t w).obj (l.slots.slot w b).obj :=
  match p with
  | .tape => l.eval w b
  | .slot B => l.boxMap B w b

/-- Generic map from a port to a slot. -/
def portG (p : Port L) (w : ℝ) (b : Profile G) :
    Mor (p.S t w).gen (l.slots.slot w b).gen :=
  (p.S t w).map _ (l.portMap p w b)

open Classical in
def anyPort (w : ℝ) (b : Profile G) : Port L :=
  if h : ∃ p : Port L, p.Broad w b then h.choose else .tape

/-- Induce a horizontal cut into a profile slot. -/
def seedJet (s : Sample P G) (w : ℝ) (b : Profile G) (X : R.Bundle) (Y : X.Cut) :
    (X.tensor (l.slots.slot w b)).Cut :=
  let p := anyPort (L := L) w b
  (X.gen ◁ₐ l.portG p w b).push (jet l s p w b X Y)

/-- Induce a horizontal cut into a profile grade. -/
def gradeJet (s : Sample P G) (w : ℝ) (a b : Profile G) (X : R.Bundle) (Y : X.Cut) :
    (X.tensor (l.slots.grade w a b)).Cut :=
  (X.gen ◁ₐ ((l.slots.grade w a b).map _ (l.slots.inc w a b))).pull (l.seedJet s w b X Y)

/-- Agreement with the raw port jet, independently of port. -/
def PortJets (s : Sample P G) : Prop :=
  ∀ (p : Port L) ⦃w b⦄, l.SlotOK w b → p.Broad w b →
    ∀ (X : R.Bundle) ⦃Y⦄, s.Core X Y →
      l.seedJet s w b X Y = (X.gen ◁ₐ l.portG p w b).push (jet l s p w b X Y)

variable {l} {w : ℝ} {b : Profile G}

theorem SlotOK.exists_port (h : l.SlotOK w b) : ∃ p : Port L, p.Broad w b := by
  rcases h.fits with hw | ⟨B,hB⟩
  · exact ⟨.tape,hw⟩
  · exact ⟨.slot B,hB⟩

theorem SlotOK.anyPort_broad (h : l.SlotOK w b) :
    (anyPort (L := L) w b).Broad w b := by
  rw [anyPort,dite_eq_left h.exists_port]
  exact h.exists_port.choose_spec

theorem HasSlots.portMap_ker (h : l.HasSlots) (p : Port L) (ok : l.SlotOK w b)
    (hp : p.Broad w b) :
    (l.portMap p w b).ker = (p.S t w).sat (p.F l w b) := by
  cases p with
  | tape => exact h.valid.eval_ker ok hp.fits.valid
  | slot B => exact h.valid.boxMap_ker B ok hp

theorem HasSlots.portMap_epic (h : l.HasSlots) (p : Port L) (ok : l.SlotOK w b)
    (hp : p.Broad w b) :
    (l.portMap p w b).Epic := by
  cases p with
  | tape => exact h.valid.eval_epic ok hp
  | slot B => exact h.valid.boxMap_epic B ok hp

theorem HasSlots.portMap_res (h : l.HasSlots) (p : Port L) {a}
    (ok : l.slots.GOK w a b) (hp : p.Broad w b) :
    l.portMap p w b ≫ₐ l.slots.res w b a = l.portMap p w a := by
  cases p with
  | tape => exact h.valid.eval_res ok hp.fits.valid
  | slot B => exact h.valid.boxMap_res B ok hp

theorem HasSlots.portMap_rad (h : l.HasSlots) (p : Port L) (ok : l.SlotOK w b)
    (hp : p.Broad w b) {q} (hq : q ∈ t.uses) {u} (hu : w ≤ u) :
    l.portMap p w b ≫ₐ l.slots.rad q w u b = p.rad t q w u ≫ₐ l.portMap p u b := by
  cases p with
  | tape => exact h.valid.eval_rad hq ok hp.fits.valid hu
  | slot B => exact h.valid.boxMap_rad B hq ok hp hu

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
