module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.CommonTheorem.Community
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Sound.Readings
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Sound.Stickers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Echo.Transfer

/-!
# Paired market closure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

variable [Oscillator.Process] [VerticalSystem] [TestAPI] [Exposure.CommonTheorem]

private theorem echo {N : Type} [Nontrivial N] {B : Samples N} {G : Net B} (h : G.Sound) :
    G.Echo where
  score b f v p i := (h p i).score b f v
  test p i a t _ _ hr hf := (h p i).test a t hr hf

theorem api : API where
  law _ h M _ := (echo h).law M
  widen _ h _ := (echo h).widen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
