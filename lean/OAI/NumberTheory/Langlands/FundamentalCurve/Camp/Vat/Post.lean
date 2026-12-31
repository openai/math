module

public import OAI.NumberTheory.Langlands.Vat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
public import OAI.NumberTheory.Langlands.SbFactor
public import OAI.NumberTheory.Langlands.Postage
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.StageClear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat
import OAI.NumberTheory.Langlands.FundamentalCurve.DescendGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.SatArrow

/-! # Sending letterpress into jets in the vat -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

abbrev slab := v.camp.slab v.nn
abbrev ink := v.camp.press v.nn

def label (a : W.book U) :
    Mor ((Q).F (v.ink.L a)) ((Q).F ((Q).P a) ⊗ₒ (Q).F v.slab) :=
  (Q).F.map (v.ink.e a) ≫ₐ ((Q).F.mul ..).inv

theorem label_sat (a : W.book U) : (v.label a).SatMono := by
  let i := v.camp.basket v.nn a
  have h : ((Q).F.map i.incl).SatMono := by
    have := (Q).ink i.quot
    apply ShortExactA.satMono (g := (Q).F.map i.proj)
    exact (S).exact_wires i.short
  exact h.seq ((Q).F.mul ..).inv_isIso.satMono

theorem label_arrow (a : W.book U) :
    ((S).realize.frame (v.ink.L a)).Arrow
      (((S).realize.frame ((Q).P a)).tensor ((S).realize.frame v.slab))
      (v.label a) (W.obj.map (v.ink.e a)) := by
  have hm : ((S).realize.frame ((Q).P a)).tensor ((S).realize.frame v.slab)
      |>.Arrow ((S).realize.frame ((Q).P a ⊗ₒ v.slab)) (((Q).F.mul _ _).hom) (aid _) := by
    rw [mul_align]
    exact (S).realize.frame_mul ..
  rw [← Mor.seq_aid (W.obj.map _)]
  exact ((S).realize.frame_arrow (v.ink.e a)).seq (hm.inv (e' := IsoA.refl _))

def postage : Mor ((Q).F v.slab) v.cell.obj :=
  (S).eval l w b (v.camp.lamp.widths v.nn) ≫ₐ
    (v.camp.lamp.valid.inc_zero_isIso w b).iso.inv

def submit (a : W.book U) : Mor ((Q).F (v.ink.L a)) (v.wet a).obj :=
  v.label a ≫ₐ _ ◁ₐ v.postage

private theorem postage_arrow :
    ∃ z, z ≫ₐ l.slots.inc w 0 b = l.eval w b ∧
    ((S).realize.frame v.slab).Arrow (v.camp.lamp.slots.plate v.ok) v.postage z := by
  let i := (v.camp.lamp.est.valid.inc_zero_isIso w b).iso
  have h := v.camp.lamp.slots
  refine ⟨l.eval w b ≫ₐ i.inv, ?_, ?_⟩
  · rw [Mor.seq_assoc, show l.slots.inc w 0 b = i.hom from rfl, i.inv_hom, Mor.seq_aid]
  have c : (h.plate v.ok).Arrow (h.slotPlate v.ok.right)
      (v.camp.lamp.valid.inc_zero_isIso w b).iso.hom i.hom :=
    (h.covers_inc v.ok).eq
  have e : ((S).realize.frame v.slab).Arrow (h.slotPlate v.ok.right)
      ((S).eval l w b _) (l.eval w b) :=
    h.valid.compare_eval _ v.ok.right v.nn
  exact e.seq c.inv

private theorem label_sub (a : W.book U) :
    (S).realize.c.subVia (((S).realize.frame ((Q).P a)).tensor ((S).realize.frame v.slab)).i
      (v.label a).range =
    ((W.sheet U a).tensor (t.T w)).sat
      ((Jet.jetSource l).sections s w (W.sheet U a) (W.printCut U a)) := by
  rw [(((S).realize.frame _).tensor ((S).realize.frame _)).subVia_range (v.label_sat a)]
  congr 1
  rw [Bundle.fiber_range (W.board U (v.ink.L a))]
  exact (v.label_arrow a).range.trans (v.camp.basket_type v.nn a)

private theorem dip_sub (a : W.book U) :
    (S).realize.c.subVia (((S).realize.frame ((Q).P a)).tensor (v.camp.lamp.slots.plate v.ok)).i
      (v.dip a).range =
    ((W.sheet U a).tensor (l.slots.grade w 0 b)).sat
      (l.gradeJet s w 0 b (W.sheet U a) (W.printCut U a)) := by
  rw [(((S).realize.frame _).tensor (v.camp.lamp.slots.plate v.ok)).subVia_range (v.dip_sat a),
    HStage.HasSlots.plate_cut]
  erw [v.dip_fiber, v.ready.realize_cut]
  rfl

theorem arrives (a : W.book U) :
    (v.submit a).range ≤ (v.dip a).range ∧
    ∀ k, Jet.SlopeLower (W.sheet U a) (W.printCut U a) k → l.portage b k < w →
      (v.dip a).range ≤ (v.submit a).range := by
  obtain ⟨z,hz,h⟩ := v.postage_arrow
  have e := (((S).realize.frame ((Q).P a)).id.tensor h).c.subVia_push
    (S).realize.exactC (v.label a).range
  rw [label_sub] at e
  have hy : s.Code (W.sheet U a) (W.printCut U a) :=
    ⟨v.camp.core a, (v.camp.toBody.rational_iff _).mpr (W.rational_page U a)⟩
  have arr := v.camp.lamp.est.grade_eval ((S).gok_ambient l v.ok) v.broad v.nn hy
    (v.camp.sec.clear_sections v.nn hy.1).asRat hz
  let p := ((S).realize.frame ((Q).P a)).tensor (v.camp.lamp.slots.plate v.ok)
  rw [submit, Mor.range_seq]
  constructor
  · apply ((S).realize.toMap.faithfulC.subVia_le_iff p.i).mp
    erw [dip_sub, e]; exact arr.1
  · intro k hk km
    apply ((S).realize.toMap.faithfulC.subVia_le_iff p.i).mp
    erw [dip_sub, e]; exact arr.2 k hk km

def send (a : W.book U) : Mor ((Q).F (v.ink.L a)) (v.jet.c ((Q).U a)) :=
  (v.dip_sat a).monic.lift (v.submit a) (v.arrives a).1

theorem send_dip (a : W.book U) : v.send a ≫ₐ v.dip a = v.submit a :=
  (v.dip_sat a).monic.lift_seq _ _

theorem send_epic (a : W.book U) {k : ℝ}
    (hk : Jet.SlopeLower (W.sheet U a) (W.printCut U a) k) (km : l.portage b k < w) :
    (v.send a).Epic := by
  rw [Mor.epic_iff_range, ← top_le_iff, ← (v.dip_sat a).monic.push_le_push,
    Mor.push_top, ← Mor.range_seq, send_dip]
  exact (v.arrives a).2 k hk km

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat
