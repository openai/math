module

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Zigzag.Compare
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Affine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Global
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GrassyClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.RZProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.CrystalProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Graphs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleAPI

/-! Closure target for the Inf block. -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

theorem rzAPI : RZAPI := by
  let := concrete
  exact @Bridge.rz concrete (fun x ↦ Bridge.reaches (Bridge.graphs x))

theorem affineAPI : AffineAPI := by
  exact @affine concrete grassyAPI

variable (p : ℕ) [Fact p.Prime]

theorem comparison : Nonempty (Comparison p) := by
  exact ⟨@Zigzag.comparison p _ concrete⟩

theorem crystalLocal : CrystalLocal p := by
  let := concrete
  exact Bridge.crystalLocal (fun x ↦ Bridge.reaches (Bridge.graphs x))

theorem genericIso : GenericIso p := by
  exact genericProof affineAPI p

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

