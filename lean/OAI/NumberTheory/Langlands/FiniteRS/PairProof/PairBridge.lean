module

public import OAI.NumberTheory.Langlands.FiniteRS.PairProof.PairSphericalProof
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.ConductorBasic

/-! Assembly modulo shared inputs. -/

public section

namespace OAI.NumberTheory.Langlands.FiniteRS.PairProof

open BZ

section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]
  [IsUltrametricDist K] [Classification K]

theorem operations : Operations K where
  blocks_letter := Letter.blocks_toIrr
  blocks_usc := UPCusp.blocks_toIrr
  dual_twist π := π.dual_twist
  nu_add := Irr.nu_nu
  toIrr_twist := UPCusp.toIrr_twist
  twist_ofChar := Irr.twist_ofChar
  dual_ofChar χ := Irr.dual_ofChar χ
  dual_dual π := π.dual_dual
  unitary h := (Irr.dual_eq_conjugate _ h).symm
  conjugate_dual π := π.dual_conjugate.symm

attribute [local instance] operations

theorem roots [Roots K] : PairRoots K := proveRoots Roots.card_le

variable [Theory] [LocalTateAt K]
attribute [local instance] roots

theorem factors : PairFactors K :=
  proveFactors (AddCharacter.exists_conductor_eq (stdCharacter_ne_one K) _)

attribute [local instance] factors

theorem spherical [Satake.Classify] : PairSpherical K := proveSpherical

end

theorem assemble [AllClassification] [Theory] [Satake.Classify] [LocalTate] :
    PairTheory := ⟨fun K _ _ _ => roots K, fun K _ _ _ => factors K, fun K _ _ _ => spherical K⟩

end OAI.NumberTheory.Langlands.FiniteRS.PairProof
