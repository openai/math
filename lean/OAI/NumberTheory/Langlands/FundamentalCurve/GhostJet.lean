module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GhostSlot
public import OAI.NumberTheory.Langlands.PointBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.MoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetSpectator
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-!
# Vanishing clash of separated jets
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

theorem SeparatesReadings.scale {a b a' b' : R.C → ℝ} {c : ℝ}
    (h : SeparatesReadings a b)
    (hc : 0 < c) (ha : ∀ X, c * a X = a' X) (hb : ∀ X, c * b X = b' X) :
    SeparatesReadings a' b' := by
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := h _ hε
  have aux {p q} (e : ∀ X, c * p X = q X) : t.via q = t.via p := by
    simp_rw [PointTest.via_eq, rkArrow, ← e]
    rw [← mul_sub, mul_div_mul_left _ _ hc.ne']
  exact ⟨t,(aux ha).symm ▸ ht,(aux hb).symm ▸ ht'⟩

variable [R.NeutralTensor]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {l : t.Label G} {s : Sample P G}
    {w : ℝ} {A E D : Profile G}

namespace BandTheory

theorem jet_separation (h : BandTheory l s)
    (ha : l.SlotOK w A) (he : l.SlotOK w E)
    (ma : 0 < A.mass) (me : 0 < E.mass)
    (x : s.D.Pt)
    (hd : Disjoint ((· • x) '' tsupport A) ((· • x) '' tsupport E)) :
    SeparatesReadings
      (fun X => x ((s.plate.jet s.plate l s w 0 A).c X))
      (fun X => x ((s.plate.jet s.plate l s w 0 E).c X)) := by
  refine SeparatesReadings.scale
    (((h.shell ha ma).backing x.toPoint).separates ((h.shell he me).backing x.toPoint) ?_)
    h.mult_pos (h.width (h.zeroGrade ha) _) (h.width (h.zeroGrade he) _)
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ le
  have eq := h.shells.maximal (b • x).ng le
  exact Set.disjoint_left.mp hd ⟨a,ha,rfl⟩
    ⟨b,hb, WireSys.SubRightAct.Pt.injective eq⟩

theorem eval_vanish [IntervalAPI]
    (h : BandTheory l s) (hl : l.HasSlots)
    (gen : s.plate.Valid)
    (ex : s.plate.ExactJetLaws s.plate l s)
    (mv : s.plate.MoverLaws s.plate l s)
    (da : (s.plate.slots l).GOK w A D) (de : (s.plate.slots l).GOK w E D)
    (n : WireClass.all.OK (t.T w)) (hw : D.mass < w)
    (ma : 0 < A.mass) (me : 0 < E.mass)
    (x : s.D.Pt)
    (hd : Disjoint ((· • x) '' tsupport A) ((· • x) '' tsupport E)) :
    x ((s.plate.eval l w A n).clash (s.plate.eval l w E n)) = 0 := by
  have j := ex.toJetLaws
  have v := j.slots.valid.toValid
  have a := v.gzero da.left
  have e := v.gzero de.left
  have d := v.gzero da.right
  have sep := h.jet_separation (s.plate.slotOK_ambient l da.left)
    (s.plate.slotOK_ambient l de.left) ma me x hd
  rw [j.eval_clash x.toPoint da de n hw hl]
  refine clash_zero gen.generates (s.plate.jetRes _ l s w 0 D 0 A)
    (s.plate.jetRes _ l s w 0 D 0 E)
    (AddMap.exactC _).rightExact (AddMap.exactC _).rightExact (AddMap.exactC _).rightExact
    x.toPoint
    ((j.hasJet d).probe x.toPoint.probe)
    ((j.hasJet a).probe x.toPoint.probe)
    ((j.hasJet e).probe x.toPoint.probe)
    (fun X => (ex.exact a da X).epic)
    (fun X => (ex.exact e de X).epic) sep ?_ _
  intro X Y
  exact ⟨((mv.mover d).valid.iso X Y).iso, ((mv.mover a).valid.iso X Y).iso,
    ((mv.mover e).valid.iso X Y).iso,
    mv.map_mover d a (j.res d a le_rfl da.le) X Y,
    mv.map_mover d e (j.res d e le_rfl de.le) X Y⟩

end BandTheory

end OAI.NumberTheory.Langlands.FundamentalCurve
