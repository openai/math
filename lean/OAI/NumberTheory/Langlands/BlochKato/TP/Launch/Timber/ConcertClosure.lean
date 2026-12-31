module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Timber
public import OAI.NumberTheory.Langlands.BlochKato.TP.Ibex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Hymn
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Actor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sing
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sprig
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.World.Multiplier

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Timber

open ED Pad Cap

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {α : Type} [Fintype α] {R : Rates K} {χ : Chime K α} {w : Widths}
    [Division] [TorsionData] [Code.Phases] [Quartic] [Package]
    {W : World (Chart.little K) w χ.weight}

theorem concert [RadAPI] [ActorLaws] (h : Timber R χ w W)
    (cur : (W.B.cadre W.E w).Creek (W.B.dye W.E w)) :
    Nonempty (Y.Hymn (W.B.cadre W.E w) ((W.B.cadre W.E w).weave (W.B.dye W.E w))
      (W.B.ember W.E w) χ R) ∧
    (W.B.cadre W.E w).Scions (W.B.dye W.E w) (W.B.resin W.E w) := by
  let := W.has_multiplier
  let := W.commute_multiplier
  have scene : Y.Scene R W := ⟨h.ready, h.assembly, h.mark⟩
  have over : Y.Overtone W := Y.overtone_of_refinement h.refines
  refine ⟨scene.sing over cur, 320, by decide, ?_⟩
  obtain ⟨p, hp⟩ := Y.big_whisper h.ready.spare
  intro z hz n _ hn
  refine ⟨{
    beta := Y.sprig W z p n
    basis := fun hd => scene.sprig_basis hp hz hd n
    red := fun hd _ _ _ _ a x => scene.sprig_red hp hz hd n over a x
    wider := fun hd he le _ _ _ _ => scene.sprig_wider hp hz hd n he le
    force := ?_ }⟩
  intro d hd m _ H r hH hr x y hx hy
  rw [Nat.cast_ofNat]
  exact scene.sprig_cost hp hz hd n cur over hH hr (x := (x,y)) hx hy

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Timber
