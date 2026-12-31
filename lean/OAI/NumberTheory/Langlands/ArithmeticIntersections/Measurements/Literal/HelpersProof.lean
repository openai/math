module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Reader.Law.Control
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.GaugeStep.GaugeSteps

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

theorem helpers : Helpers where
  allowed := Runs.allowed
  gauge_exists := GaugeStep.exists_gauge
  gauge h _ _ _ _ _ _ _ _ hf i j _ hg := GaugeStep.gauge h hf i j hg
  iso h _ _ _ _ _ _ _ _ _ hf i j e fmt score _ hg := h.iso hf i j e fmt score hg
  split := Reader.Law.split
  seq h _ _ _ _ _ _ _ _ _ hf hg := h.seq hf hg
  control := Reader.Law.control

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
