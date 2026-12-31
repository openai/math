module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Stereo

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Fill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Local
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingularClosure
import OAI.NumberTheory.Langlands.SingularClosure

/-!
# Closure of old decks

Part of P1 realization:F:comparison.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks

open CategoryTheory.Langlands

open Arith

public instance stereoAPI [LMS.CompletionTheory.{0}] : StereoAPI where
  speakers {B} _ _ _ _ _ σ _ _ _ _ hf hg _ _ hz he := by
    obtain ⟨s, sf, p, p', sp⟩ := (fill (σ := σ) hz he hf).1
    obtain ⟨t, tg, q, q', tq⟩ := (fill (σ := σ) hz he hg).2
    have ceil : Ceiling B.R := by
      intro A D F G f b h
      exact (singLaw_ceiling_iff _ _ _ _).mpr h
    obtain ⟨d, hd, rfl, rfl⟩ := speakers_sound ceil hz sp tq
    exact ⟨d, hd, sf, tg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks
