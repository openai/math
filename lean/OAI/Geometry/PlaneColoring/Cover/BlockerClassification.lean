module

public import OAI.Geometry.PlaneColoring.Cover.BeamDefinitions
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Parity.Circuit.Coverage
import OAI.Geometry.PlaneColoring.Parity.Tests.FromTests
import OAI.Geometry.PlaneColoring.Parity.Verified

public section

namespace OAI.Geometry.PlaneColoring.Cover

/-- The Parity Theorem. Here we take as hypothesis the Sixfold Theorem. -/
theorem parity_of_palette_bound (H : Cover) [H.Good] (hsix : ∀ x, (H.M x).card ≤ 5) : H.HasParity := by
  have cert : Parity.Circuit.Certificate := @Parity.Verified.valid
  exact cert.tests.hasParity hsix

end OAI.Geometry.PlaneColoring.Cover
