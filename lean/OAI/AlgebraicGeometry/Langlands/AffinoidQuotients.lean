module

public import Mathlib.Analysis.Normed.Group.Quotient
public import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.Banach.ClosedModule

/-!
# Quotients of strict affinoid algebras

For `I : Ideal A` and `[Affinoid K A]`, use
`haveI := Affinoid.isClosed K I` to enable the quotient
normed ring and affinoid instances.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands

instance quotientUltrametric {R M : Type*} [Ring R] [SeminormedAddCommGroup M]
    [Module R M] [IsUltrametricDist M] (S : Submodule R M) :
    IsUltrametricDist (M ⧸ S) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a,rfl,ha⟩ := Submodule.Quotient.norm_mk_lt x hε
  obtain ⟨b,rfl,hb⟩ := Submodule.Quotient.norm_mk_lt y hε
  rw [← max_add_add_right]
  exact (Submodule.Quotient.norm_mk_le S (a+b)).trans
    ((IsUltrametricDist.norm_add_le_max ..).trans (max_le_max ha.le hb.le))

namespace Affinoid

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]

include K in
lemma isClosed (I : Ideal A) : IsClosed (I : Set A) := by
  have := Affinoid.isNoetherianRing K A
  exact Banach.isClosed_submodule K I

instance quotient (I : Ideal A) [IsClosed (I : Set A)] : Affinoid K (A ⧸ I) :=
  of_surjective (Ideal.Quotient.mkₐ K I) (by exact continuous_quot_mk)
    Ideal.Quotient.mk_surjective

end Affinoid
end OAI.AlgebraicGeometry.Langlands
