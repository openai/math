module

public import OAI.NumberTheory.Langlands.ED.Code.Mingle

/-!
# Matching results

`ratioLaws` is in `Reconnect`. Here we finish the proof of `MatchingLaw`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

theorem matchingLaw [Division] [TorsionData] [Phases] [Division.Laws] [TorsionLaws]
    [PhaseLaws] [InfiniteLaws] [PencilExtension.{0}] [CoreAPI.{0}] :
    MatchingLaw where
  exists_matches := by
    intro n _ C T hT X _ hs F h
    classical
    obtain ⟨A,b,hb⟩ := exists_frame hT hs h (CoreAPI.extend hT)
    exact ⟨A,_,hb.pencil,fun _ hp => hb.matches_axes_and_beyond hp⟩

end OAI.NumberTheory.Langlands.ED.Code
