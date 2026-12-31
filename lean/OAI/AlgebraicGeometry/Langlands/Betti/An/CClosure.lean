module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.CAPI
import OAI.AlgebraicGeometry.Langlands.Betti.An.Boundary

namespace OAI.AlgebraicGeometry.Langlands.Betti.An

public theorem claims : Claims := by
  exact ⟨fun s e ↦ etale s e, nice, pureDim, @dense, cusp, axes, immerse⟩

end OAI.AlgebraicGeometry.Langlands.Betti.An
