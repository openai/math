module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.HeroAPI.Hero
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Actor
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.World.Multiplier
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Crescendo
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Sparks
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Yard.Caroller
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Span

/-!
# Finite Y closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Cap
variable [Division] [TorsionData] [Code.Phases] [Quartic] [Package]

theorem heroAPI [ActorLaws] [RadAPI] : HeroAPI := by
  intro K _ _ _ _ _ _ _ _ d _ R _ χ w W mark ready
  let := W.has_multiplier
  let := W.commute_multiplier
  have yard := yard_of_ready R W ready
  refine ⟨⟨64,fun M _ => Yard.sparks W yard (paint_exists ready.spare)⟩, ?_⟩
  intro assem
  have scene : Scene R W := ⟨ready,assem,mark⟩
  obtain ⟨c,hc,bridge⟩ := scene.span
  refine crescendo R assem ?_ hc bridge
  intro z hz M _ many
  obtain ⟨_,hit⟩ := paint_exists ready.spare M many
  exact yard.carol hz hit (whispered many)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
