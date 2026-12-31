module

public import OAI.NumberTheory.Langlands.Floor
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization

/-! # Horizontal kit from optimizers and resolution -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem DanceFloorAPI.of_optimizer [OptimizationAPI] [SetupPricesAPI] [Jet.SetupAPI]
    [ReflectionAPI] [Resolutions] [RegularResolutionAPI]
    [BasedLifts] [BasedTestAPI] [BasedUniqueAPI] :
    DanceFloorAPI where
  floor {G} _ _ _ _ _ {L R P t} _ {l m} h := by
    let := h.ambient
    have opt : m.sample.OptimizerLaws := (h.toPhase.slotSetup h.full).good.optimizerLaws
    have v (c) : (m.horiz c).Good c := opt.D_regular.horiz_good c (fun _ => h.form)
    exact {
      ambient := h.ambient
      optimizer := opt
      regular := opt.D_regular
      horiz := v
      compatible := fun c =>
        letI := (v c).coherent
        ReflectionAPI.compatible (v c).strong
      translate := fun c => opt.D_scales.translate (v c).toValid }

end OAI.NumberTheory.Langlands.FundamentalCurve
