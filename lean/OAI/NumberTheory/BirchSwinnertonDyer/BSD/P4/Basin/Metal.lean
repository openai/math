module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Song
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Axial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Flag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.SongAccessor

/-! # Coefficients and the arithmetic edge -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Basin
open Rec

variable (B : Basin) {Y Z : Primary} (f : Y ⟶ Z)

@[reassoc]
lemma d_bearing (s i) :
    (B.song Y).motif.reactor.d s i ≫ B.bearingDia f s (i+1) =
      B.bearingDia f s i ≫ (B.song Z).motif.reactor.d s i := by
  rw [song_eq, song_eq, aria_eq, aria_eq]; exact Ensemble.d_bearing ..

@[reassoc]
lemma jump_bearing (s t i) :
    (B.song Y).motif.reactor.jump s t i ≫ B.bearingDia f t (i+1) =
      B.bearingDia f s i ≫ (B.song Z).motif.reactor.jump s t i := by
  simp only [Reactor.jump, assoc, d_bearing, bearing_slide_assoc]

@[reassoc]
lemma F_bearing (h : B.Aligned Y Z) (t p s i) :
    (B.song Y).motif.F t p s i ≫ B.bearingDia f s i =
      B.axialDia f t p i ≫ (B.song Z).motif.F t p s i := by
  rw [song_eq, song_eq, aria_eq, aria_eq]; exact Ensemble.F_bearing _ _ _ h ..

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
