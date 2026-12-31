module

public import OAI.NumberTheory.Langlands.ED.Mix.RealField
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
import OAI.NumberTheory.Langlands.ED.Mix.AmbientBobbin
import OAI.NumberTheory.Langlands.ED.Mix.Bobbin.BobbinJet
import OAI.NumberTheory.Langlands.JetInfo
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-! # Real field property of mover pairs -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith Bobbin
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

  [T2Space G] [SecondCountableTopology G]
  {c c' : Bool} {T : HStage R}

local notation "S" => s.D.sub.stage c

theorem realField [SlotMoverAPI] (h : SlotSetup l s)
    (hc : c = true → R.FormComplete) (hle : c ≤ c') (ht : T.Valid c')
    (pt : PointLaw s.D c) (act : s.Action) (w : ℝ) (ok : T.SlotOK l 0 g) :
    RealField l s c (slotMover s.D c T l s w g) w g := by
  have hs : (S).Horizontal s c := h.slots.horiz c hc
  have j := h.slotJets.jetInfo w hs ht hle ok
  have k := (h.moverLaws hs ht hle).mover j.gok
  let p := field j.hasJet k (j.slots.realizeGrade_iso j.gok)
    (h.slots.ambient.valid.inc_zero_isIso w g)
  refine ⟨pt, ⟨p.valid, fun X => (T.realize.rank_eq _).trans (j.rank X),
    fun X => (T.realize.deg_eq _).trans (j.affine X)⟩, fun F => ?_⟩
  let D : Scene s :=
    ⟨R.ofN F.C, R.ofN F.P, F.Y, (S).realize.cut F.x, (S).realize.cut F.packed, F.b,
      hs.core _, hs.core (X := F.C ⊗ₒ F.P) _⟩
  refine ⟨D, fun z => ?_, ?_⟩
  · have e := pt.shows z F
    erw [act.D_eval, act.D_eval] at e
    exact e
  · have e := F.shows p
    unfold p at e
    erw [gear_ambient, field_cut, field_cut] at e
    exact e

end OAI.NumberTheory.Langlands.ED.Mix
