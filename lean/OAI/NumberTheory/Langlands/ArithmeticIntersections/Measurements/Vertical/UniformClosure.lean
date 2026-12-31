module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Envelope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Easel.Design.Atlas

/-!
# Uniform atlases on a band

By specializing masks to enforce facet ray constraints.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

theorem uniformAtlasAPI [Engine] [ProfileAPI] : UniformAtlasAPI := by
  constructor
  intro N M I _ _ _ p _ a b cut σ hs hc
  obtain ⟨g⟩ := Easel.envelope hs hc
  let := Fintype.ofFinite I
  let book := fun k => (g.batch (p := p) a b k).some
  exact ⟨Easel.Design.atlas book,
    fun c k => (book k).bus c,
    fun c d k => (book k).stable c d⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
