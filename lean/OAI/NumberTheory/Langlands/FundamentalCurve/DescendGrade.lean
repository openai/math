module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recipe
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.MoveConstruction

/-!
# Computing grade cuts in horizontal systems

Apply the recipe to descend the grade jet through realization.
Any map that carries the two slots in question carries these cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

open Filter Topology HStage

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

variable {w : ℝ} {X : W.N} {a b a' b' : Profile G}

def HStage.HasSlots.slotPlate (hs : S.HasSlots l) (ok : (S.slots l).OK w b) :
    S.realize.Plate ((S.slots l).slot w b) (l.slots.slot w b) :=
  ⟨(hs.valid.compare_iso ok).iso⟩

def HStage.HasSlots.plate (hs : S.HasSlots l) (ok : (S.slots l).GOK w a b) :
    S.realize.Plate ((S.slots l).grade w a b) (l.slots.grade w a b) :=
  ⟨(hs.realizeGrade_iso ok).iso⟩

theorem HStage.HasSlots.plate_cut (hs : S.HasSlots l) (ok : (S.slots l).GOK w a b) :
    ((S.realize.frame X).tensor (hs.plate ok)).cut = S.realizeGradeCut l w a b := rfl

variable (S l) in
def GradeRecipe.run (c : GradeRecipe t w X) (a b : Profile G) :
    ((S.F.bundle X).tensor ((S.slots l).grade w a b)).Cut :=
  extractGrade S.F c.f _ ((S.slots l).slot c.u b) (S.eval l c.u b c.ok)
    ((S.slots l).inc w a b ≫ₐ (S.slots l).rad c.p w c.u b)


theorem GradeRecipe.realize_run (c : GradeRecipe t w X) (hs : S.HasSlots l)
    (ok : (S.slots l).GOK w a b) :
    S.realizeGradeCut l w a b (c.run S l a b) = c.ambient l a b := by
  have ob := hs.valid.mono ok.right c.wide
  rw [← hs.plate_cut ok]
  unfold run ambient
  apply extractGrade_cut (y := hs.slotPlate ob)
  · exact hs.valid.compare_eval _ ob c.nn
  · refine TMap.Plate.Arrow.seq (y := hs.slotPlate ok.right) ?_ ?_
    · exact (hs.covers_inc ok).eq
    · exact hs.valid.compare_rad c.used ok.right c.wide

theorem HStage.HasSlots.isometry_realizeGradeCut (hs : S.HasSlots l)
    (ok : (S.slots l).GOK w a b) :
    Isometry (S.realizeGradeCut (X := X) l w a b) := by
  rw [← hs.plate_cut ok]
  exact TMap.Plate.isometry _ S.realize.rank_eq

variable [R.Coherent] {s : Sample P G} (h : SlotEstimates l s)
  (sec : (jetSource l).SectionLaws s)
  (hw : W.HasTape t)

include h sec hw in
theorem SlotEstimates.descend (hs : S.HasSlots l) (comp : S.H.Coherent)
    (ok : (S.slots l).GOK w a b) {Y} (hy : s.Core (W.ofN X) Y) :
    l.gradeJet s w a b (W.ofN X) Y ∈ Set.range (S.realizeGradeCut (X := X) l w a b) := by
  obtain ⟨c,hc⟩ := h.stream sec hw w hy
  apply (hs.isometry_realizeGradeCut ok).isClosedEmbedding.isClosed_range.mem_of_tendsto
    (hc a b (S.gok_ambient l ok).right)
  exact Eventually.of_forall fun n => ⟨_,(c n).realize_run hs ok⟩


variable {m : BasedTMap S.F T.F} (ha : S.Moves T l m a a') (hb : S.Moves T l m b b')
    (mc : S.MoveContext T l)
    (ok : (S.slots l).GOK w a b) (ok' : (T.slots l).GOK w a' b')

def HStage.Moves.plate (ha : S.Moves T l m a a') (hb : S.Moves T l m b b')
    (mc : S.MoveContext T l)
    (ok : (S.slots l).GOK w a b) (ok' : (T.slots l).GOK w a' b') :
    m.Plate ((S.slots l).grade w a b) ((T.slots l).grade w a' b') :=
  ⟨(ha.moveGrade_iso hb mc ok ok').iso⟩

omit [R.Coherent] in
theorem GradeRecipe.move_run (c : GradeRecipe t w X) :
    ((m.frame X).tensor (ha.plate hb mc ok ok')).cut (c.run S l a b) = c.run T l a' b' := by
  have ob := mc.src.valid.mono ok.right c.wide
  have ob' := mc.tgt.valid.mono ok'.right c.wide
  unfold run
  apply extractGrade_cut (y := ⟨(hb.move.iso ob ob').iso⟩)
  · exact hb.move.eval _ ob ob' c.nn
  · refine TMap.Plate.Arrow.seq (y := ⟨(hb.move.iso ok.right ok'.right).iso⟩) ?_ ?_
    · exact (ha.covers_inc hb mc ok ok').eq
    · exact hb.move.rad ok.right ok'.right c.used c.wide


include h sec in
theorem SlotEstimates.move_cut (hr : ∀ Z, T.H.rank (m.g Z) = S.H.rank Z) {Y}
    (hy : s.Core (W.ofN X) Y) {p q}
    (hp : S.realizeGradeCut (X := X) l w a b p = l.gradeJet s w a b (W.ofN X) Y)
    (hq : T.realizeGradeCut (X := X) l w a' b' q = l.gradeJet s w a' b' (W.ofN X) Y) :
    ((m.frame X).tensor (ha.plate hb mc ok ok')).cut p = q := by
  obtain ⟨c,hc⟩ := h.stream sec mc.tape w hy
  have hp' : Tendsto (fun n => (c n).run S l a b) atTop (𝓝 p) := by
    rw [(mc.src.isometry_realizeGradeCut ok).isEmbedding.tendsto_nhds_iff, hp]
    simpa only [Function.comp_def, GradeRecipe.realize_run _ mc.src ok]
      using hc a b (S.gok_ambient l ok).right
  have hq' : Tendsto (fun n => (c n).run T l a' b') atTop (𝓝 q) := by
    rw [(mc.tgt.isometry_realizeGradeCut ok').isEmbedding.tendsto_nhds_iff, hq]
    simpa only [Function.comp_def, GradeRecipe.realize_run _ mc.tgt ok']
      using hc a' b' (T.gok_ambient l ok').right
  apply tendsto_nhds_unique _ hq'
  simpa only [Function.comp_def, GradeRecipe.move_run] using
    (((m.frame X).tensor (ha.plate hb mc ok ok')).isometry hr).continuous.continuousAt.tendsto.comp hp'

end OAI.NumberTheory.Langlands.FundamentalCurve
