module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Shelf
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Casting
import OAI.NumberTheory.Langlands.BlochKato.Corpus.Compose
import OAI.NumberTheory.Langlands.BlochKato.Corpus.Upgrade
import OAI.NumberTheory.Langlands.BlochKato.Corpus.EconomyClosure
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.NullityClosure
import OAI.NumberTheory.Langlands.BlochKato.Crossover.SquareClosure
import OAI.NumberTheory.Langlands.BlochKato.S7.Conclusions
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI.SweepClosure
import OAI.NumberTheory.Langlands.BlochKato.Square.GeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure

/-!
# Compendium for the arithmetic square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section S7 Sheets Transverse
open scoped NNReal

open Theater Square ArithmeticIntersections.Packet Fam

open scoped Section.Closed

private theorem collects
    : Collects := by
  let := divisorTheory
  let := geometryClosed
  let := zoomGeometry
  let := SweepAPI.proved
  refine @collects_of _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · intro D F _ _ hs hl
    exact ⟨(Crossover.product_cells F hs hl).2,Crossover.cornice F hs hl⟩
  intro G _ _ _ _ _ _ _ _ B F v fin hf c
  have : F.Sound := ⟨hf⟩
  obtain ⟨R,e⟩ := economy v fin hf c
  exact ⟨R,e.upgrade (S7.conclusions F) F.nullity⟩

/-- See `Theater.casting`
and `Theater.script` for occupancy. -/
theorem compendium (s : Script) (k : ℕ) (c : Casting s k) :
    Shelf c.b.viewer c.b.studio.corners := by
  exact collects (s.score_valid k) c.b.finite c.b.payload c.b.spines c.b.studio

end OAI.NumberTheory.Langlands.BlochKato.Corpus
