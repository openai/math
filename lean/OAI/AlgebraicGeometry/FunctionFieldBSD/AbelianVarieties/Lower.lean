module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.TanSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim

/-!
# Lower bound on h¹ for abelian varieties

Immediate from duality, via the tangent space description.
-/

public section

open _root_.AlgebraicGeometry OAI.AlgebraicGeometry.FunctionFieldBSD

namespace OAI.NumberTheory.Transcendence.AGp

instance [PicCore.Tangent] [DualTheory] : Lift.AVLower where
  bound hA x := by
    obtain ⟨D,P,h⟩ := DualTheory.exists_dual hA
    rw [hA.rdim_eq, ← h.dim]
    exact (PicCore.Tangent.h h.rep).le

end OAI.NumberTheory.Transcendence.AGp
