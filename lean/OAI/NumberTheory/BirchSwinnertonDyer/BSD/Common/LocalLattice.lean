module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim

/-!
# Integral Lie lattice

Integral Lie algebras base change to the Lie algebra on the generic fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory NumberField Module

variable {K : Type} [Field K]

namespace GroupModel

variable {R : Type} [CommRing R] [Algebra R K] {G : GS K}
variable (M : GroupModel R G) [M.scheme.IsSmooth] [IsIso M.generic]

lemma lie_injective [FaithfulSMul R K] : Function.Injective M.lie :=
  (GS.lieEquiv (asIso M.generic)).injective.comp (M.scheme.lieExtend_injective K)

lemma isBaseChange_lie : IsBaseChange K M.lie :=
  (M.scheme.isBaseChange_lieExtend K).comp
    (IsBaseChange.ofEquiv (GS.lieEquiv (asIso M.generic)))

variable [FaithfulSMul R K]

def lieRangeEquiv : M.scheme.Lie ≃ₗ[R] M.lie.range :=
  LinearEquiv.ofInjective M.lie M.lie_injective

@[simp] lemma lieRangeEquiv_coe (x : M.scheme.Lie) :
    (M.lieRangeEquiv x).val = M.lie x := rfl

lemma isBaseChange_range_lie : IsBaseChange K M.lie.range.subtype :=
  (IsBaseChange.ofEquiv M.lieRangeEquiv).of_comp M.isBaseChange_lie

end GroupModel

namespace AV

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A : AV F)

lemma isBaseChange_localLie : IsBaseChange F A.localLie.subtype :=
  A.localNeron.isBaseChange_range_lie

instance : Module.Finite (LocalInt F) A.localLie :=
  Module.Finite.equiv A.localNeron.lieRangeEquiv

end Local

lemma lie_mem_localLie {F : Type} [NontriviallyNormedField F] [LocalFld F] (A B : AV F)
    (u : A.toGS ⟶ B.toGS) {x : A.toGS.Lie} (hx : x ∈ A.localLie) : u.lie x ∈ B.localLie := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_, (GS.extends_neronMap (LocalInt F) u).lie y⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
