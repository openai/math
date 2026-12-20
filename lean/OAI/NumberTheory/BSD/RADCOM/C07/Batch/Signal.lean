module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.PaintField
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Sample
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Chord
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Coh
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.System
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Singleton signal with a mask

The score reads masked colengths of a singleton win.
The cross-entry identity then calculates the signal.

-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws] [VMark.PECTheory]
  [PhaseV.MaskTheory] [GramTheory]

namespace SignalAux

variable {G : QGroup} {v : PhaseV T W P G} {A : HMat ℕ} {B : Box} {w : ℝ} {m : Set (Z G)} {a : Ask}

local notation "L" => place v A B w
local notation "D₀" => (Singleton.singleton a.t : Finset Draw)
local notation "X" => v.maskedKer (legs D₀) B w (batchPair D₀) a.cone m
local notation "F" => v.maskedQ (legs D₀) B w (batchPair D₀) a.cone m

variable (h : k.Active (place v A B w) {a.t}) (ha : a.Live B {a.t})
  (hm : v.Masks v.y) (hs : MeasurableSet m)

include ha

theorem valid : a.cone.Valid B (eyes D₀) := by
  simpa [Stone.event, ha] using (Stone.cone a).event_valid (B := B) (D := D₀)

include h hm hs

theorem props : fieldCut L D₀ X ∧ (F).Fine := by
  have y := ((hm.maskLaw h.ready.toValid k.good h.room).masked h.plays.batchPair_valid
    (batchPair_signed _) (valid ha) hs).pec w
  have s := h.field_tail (Λ := T.E.dyadic) (.var (.cone a))
  change (L).fieldDom D₀ ⊆ Event.tail ((Stone.cone a).event B D₀) _ _ _ at s
  rw [Stone.event, ite_eq_left ha] at s
  exact ⟨y.flat.over s, y.quotient⟩

theorem gram :
    Eul.gram (fieldAxes v.y D₀) (k.music L D₀ X) = (F).gram k.Y.g Ob.rk := by
  obtain ⟨x,f⟩ := props h ha hm hs
  change Eul.gram (fieldAxes (L).v.y D₀) _ = _
  rw [← h.base_supp x]
  funext U
  exact k.tests.good_g.tuned.gram_iso (h.base_fine x).sound_true f.sound_true rfl
    (Pen.EqOn.isoOn ⟨fun _ => rfl, fun _ _ _ => rfl⟩) U

theorem mask_backing :
    k.backing L D₀ X =
      k.cone L D₀ a ⊔ (v.proj A B w m).ker * (k.engine.gx a.t).full := by
  have e := h.eventKer_base (valid ha)
  have msk := (hm.maskLaw h.ready.toValid k.good h.room).dp_ker h.dp (scan_dp _) hs B w
  change v.maskKer _ _ _ _ ((L).fieldPt D₀) = _ at msk
  rw [backing, PhaseV.maskedKer, Pi.sup_apply, msk]
  change ((L).eventKer D₀ a.cone _ ⊔ _) * _ =
    _ ⊔ _ * (W.η.ob (litSeat T W D₀ * k.passive D₀)).full
  rw [e, Cut.sup_mul_cut, W.η.ob_mulT, Ob.full_mul, ← mul_assoc]
  rfl

theorem both (i) :
    k.engine.both v A B w m a.t a.e a.l i =
      a.t.tone (k.music L D₀ X) ((L).fieldPt D₀) i := by
  funext b
  rw [← h.tone (props h ha hm hs).1, sample, Draw.keys_sup, mask_backing h ha hm hs]
  change _ - OAI.NumberTheory.HeckeWeil.AR.len (_ ⊔ k.fire L D₀ a i b) =
    (W.η.ob ((L).slot * k.ext D₀)).rk - _
  rw [W.η.ob_mulT, k.fire_live L D₀ ha]
  congr 2
  simp only [sup_comm, sup_assoc, sup_left_comm]

theorem read :
    ∑ i, a.t.w.signal (k.engine.both v A B w m a.t a.e a.l i) • axis i =
      v.calGram k.Y B w a.t.y a.t.z a.e a.l m (A + a.t.w.c • HMat.diagId {a.t.z}) a.t.y a.t.z := by
  simp_rw [both h ha hm hs]
  rw [(h.score (props h ha hm hs).1).mixed (h.plays.tuned ha.mem)]
  change Eul.gram (fieldAxes v.y D₀) _ _ _ _ = _
  rw [gram h ha hm hs, legs_singleton, batchPair_singleton, Arena.fieldPt, fieldBase, scan_singleton]
  rfl

end SignalAux

theorem signal (k : Kit T W P) : k.Signal where
  read {_G _v _A _B} _w {t e l _m} hv hm ht _ hl hs :=
    SignalAux.read (a := ⟨t,e,l⟩)
      ⟨hv, .singleton ht, Finset.singleton_nonempty _⟩ ⟨Finset.mem_singleton_self _, hl⟩ hm hs

public theorem signalLaw : SignalLaw where
  get := signal

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
