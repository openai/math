import OAI.Algebra.Graded.KoszulDuality.DualCategory

/-!
A quadratic bar calculation identifies the complementary corner of a fully faithful vertex
inclusion.
-/

/-! ## Quadratic corner -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

theorem complementary_corner : JetBounds.CornerBound :=
  fun c b => Algebra.Graded.KoszulDuality.quadratic_corner c.koszul ⟨c.vertex,
      c.inj⟩ c.embed c.fullyFaithful b

end Jet

end

end OAI.Geometry.ExoticSphere
