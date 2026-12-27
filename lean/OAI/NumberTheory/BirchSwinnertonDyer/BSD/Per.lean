module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Per
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ensign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EnrollPeriod

/-!
# An application: periods from Lie functionals on abelian varieties
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.Plate
open scoped BSD.Common.Analytic

namespace BSD

variable {K : Type} [Field K]

namespace P5.Raw

private theorem ensign_period (G : GroupQP K) (b : K →+* ℂ) (ℓ : G.Lie →ₗ[K] K) :
    ∃ w, G.qp.dR.Deg 1 w ∧
      G.qp.per b w =
        ((G.bc b).scene (.id ℂ)).period ((G.bc b).ensign (G.lieDualBC b ℓ)) := by
  rw [← G.slice_ribbon ℓ b]
  refine ⟨_, ?_, QP.per_enroll_base b (G.valid_ribbon ℓ) (G.d_ribbon ℓ)⟩
  exact (G.qp.deg_enroll _ (G.deg_ribbon ℓ)).cl _

end P5.Raw

public theorem Common.AV.per_ensign (A : AV K) (b : K →+* ℂ) (ℓ : A.Lie →ₗ[K] K) :
    ∃ w, A.qp.dR.Deg 1 w ∧
      A.qp.per b w =
        ((A.toGS.bc b).scene (.id ℂ)).period ((A.toGS.bc b).ensign (A.lieDualBC b ℓ)) :=
  P5.Raw.ensign_period
    ⟨A.toGS, inferInstance, inferInstance, inferInstance, A.qProj⟩ b ℓ

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
