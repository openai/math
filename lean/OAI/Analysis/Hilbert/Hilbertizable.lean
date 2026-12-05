module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Closed subspaces of Hilbertizable spaces admit closed complements. -/

namespace OAI

/-!
# Hilbertizable normed spaces

A Prop/marker/API for _topological_ Hilbertizability without fixing/changing the norm.
No completeness requirement; assume `[CompleteSpace E]` separately when necessary.
Compare Mathlib's `InnerProductSpaceable` (concerns an inner product for the actual norm).

If typeclass search for `Hilbertizable` fails despite an `InnerProductSpace`
instance, check for a `NormedSpace` diamond. On an abstract inner product
space, do not include a separate `[NormedSpace ℝ E]` hypothesis.
-/

namespace Analysis.Hilbert

universe u v

public class Hilbertizable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  exists_equiv' : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
    Nonempty (E ≃L[ℝ] H)

namespace Hilbertizable

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F]

public theorem exists_equiv (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Hilbertizable E] : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
    Nonempty (E ≃L[ℝ] H) :=
  exists_equiv'

public instance (priority := 50) ofInnerProductSpace [InnerProductSpace ℝ F] :
    Hilbertizable F :=
  ⟨⟨F, inferInstance, inferInstance, ⟨.refl ℝ F⟩⟩⟩

-- Shrink a model inner product space to the same universe as E.
private theorem ofEquiv_aux [InnerProductSpace ℝ F] (e : E ≃L[ℝ] F) {H : Type u} (p : H ≃ F) :
    Hilbertizable E := by
  let := p.normedAddCommGroup
  let := p.addEquiv.module ℝ
  let : InnerProductSpace ℝ H := InnerProductSpace.induced (p.addEquiv.linearEquiv ℝ)
  let i : H ≃ₗᵢ[ℝ] F := ⟨p.addEquiv.linearEquiv ℝ, fun _ => rfl⟩
  exact ⟨⟨H, inferInstance, inferInstance, ⟨e.trans i.toContinuousLinearEquiv.symm⟩⟩⟩

variable [NormedSpace ℝ F]

public theorem ofEquiv (e : E ≃L[ℝ] F) [Hilbertizable F] :
    Hilbertizable E := by
  obtain ⟨H, _instAdd, _instInner, ⟨f⟩⟩ := exists_equiv F
  exact ofEquiv_aux (e.trans f) (e.trans f).toEquiv

public instance submodule [Hilbertizable E] (S : Submodule ℝ E) :
    Hilbertizable S := by
  obtain ⟨H, _instAdd, _instInner, ⟨e⟩⟩ := exists_equiv E
  exact ofEquiv (e.submoduleMap S)

public instance prod [Hilbertizable E] [Hilbertizable F] :
    Hilbertizable (E × F) := by
  obtain ⟨H, _instAdd, _instInner, ⟨e⟩⟩ := exists_equiv E
  obtain ⟨K, _instAdd₂, _instInner₂, ⟨f⟩⟩ := exists_equiv F
  exact ofEquiv ((e.prodCongr f).trans (WithLp.prodContinuousLinearEquiv 2 ℝ H K).symm)

public instance lpProd (p : ENNReal) [Fact (1 ≤ p)] [Hilbertizable E] [Hilbertizable F] :
    Hilbertizable (WithLp p (E × F)) :=
  ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ E F)

section pi
variable {ι : Type*} [Fintype ι] (X : ι → Type*) [∀ i, NormedAddCommGroup (X i)]
    [∀ i, NormedSpace ℝ (X i)] [∀ i, Hilbertizable (X i)]

public instance pi : Hilbertizable (∀ i, X i) := by
  choose H hG hI h using (fun i ↦ exists_equiv (X i))
  exact ofEquiv ((ContinuousLinearEquiv.piCongrRight (fun i ↦ (h i).some)).trans
    (PiLp.continuousLinearEquiv 2 ℝ H).symm)

public instance lpPi (p : ENNReal) [Fact (1 ≤ p)] :
    Hilbertizable (PiLp p X) :=
  ofEquiv (PiLp.continuousLinearEquiv p ℝ X)
end pi

public instance (priority := 10) finiteDimensional [FiniteDimensional ℝ E] :
    Hilbertizable E :=
  ofEquiv (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

public theorem completeSpace_codomain (e : E ≃L[ℝ] F) [CompleteSpace E] :
    CompleteSpace F :=
  (show E ≃ᵤ F from ⟨e.toEquiv, e.toContinuousLinearMap.uniformContinuous,
    e.symm.toContinuousLinearMap.uniformContinuous⟩).completeSpace_iff.mp
    inferInstance

public theorem closedComplemented_of_complete [Hilbertizable E] (S : Submodule ℝ E)
    [CompleteSpace S] : S.ClosedComplemented := by
  obtain ⟨H, _instAdd, _instInner, ⟨e⟩⟩ := exists_equiv E
  let T := S.map e.toLinearMap
  let f : S ≃L[ℝ] T := e.submoduleMap S
  have : CompleteSpace T := completeSpace_codomain f
  refine ⟨(f.symm : T →L[ℝ] S) ∘L T.orthogonalProjectionOnto ∘L e, ?_⟩
  intro x
  change f.symm (T.orthogonalProjectionOnto (f x)) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, f.symm_apply_apply]

public theorem closedComplemented [Hilbertizable E] [CompleteSpace E] (S : Submodule ℝ E)
    (hS : IsClosed (S : Set E)) : S.ClosedComplemented := by
  have : CompleteSpace S := hS.completeSpace_coe
  exact closedComplemented_of_complete S

public instance quotient [Hilbertizable E] [CompleteSpace E] (S : Submodule ℝ E)
    [hS : IsClosed (S : Set E)] : Hilbertizable (E ⧸ S) := by
  obtain ⟨T, h⟩ := (closedComplemented S hS).exists_isTopCompl
  exact ofEquiv (Submodule.quotientEquivOfIsTopCompl S T h)

end Hilbertizable
end Analysis.Hilbert

end OAI
