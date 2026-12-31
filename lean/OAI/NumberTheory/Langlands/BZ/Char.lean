module

public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic

/-!
# Cuspidal data from local characters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

variable {K : Type} [NontriviallyNormedField K]

variable (K) in
/-- Trivial UPCusp (rank one). -/
@[instance_reducible]
def UPCusp.triv : UPCusp K where
  toIrr := .triv K 1
  pos := Nat.one_pos
  cuspidal := cuspidal_of_le_one _ le_rfl
  unitary := (Irr.rep_triv 1).unitarizable_iff.mpr (SmRep.unitarizable_trivial _)

instance : Inhabited (UPCusp K) := ⟨.triv K⟩

@[simp] lemma UPCusp.toIrr_triv : (triv K).toIrr = .triv K 1 := rfl

variable [LocalFld K] [IsUltrametricDist K]

lemma Irr.rep_ofChar (χ : LocalChar K) :
    (ofChar χ).rep.IsIso (.char (detChar χ)) :=
  isIso_ofRep (SmRep.irred_of_isoLine (LinearEquiv.refl ℂ ℂ))

/-- UPCusp from a unitary local character (rank one). -/
@[instance_reducible]
def UPCusp.ofChar (χ : LocalChar K) (hχ : χ.IsUnitary) : UPCusp K where
  toIrr := .ofChar χ
  pos := Nat.one_pos
  cuspidal := cuspidal_of_le_one _ le_rfl
  unitary := (Irr.rep_ofChar χ).unitarizable_iff.mpr (SmRep.unitarizable_char (fun _ => hχ _))

@[simp] lemma UPCusp.toIrr_ofChar (χ : LocalChar K) (hχ : χ.IsUnitary) :
    (ofChar χ hχ).toIrr = .ofChar χ := rfl

namespace Letter

variable (χ : LocalChar K)

/-- Letter from an arbitrary local character (rank one). -/
@[instance_reducible]
def ofChar : Letter K := ⟨.ofChar χ.unitaryPart χ.unitaryPart_isUnitary, χ.exponent⟩

lemma base_ofChar : (ofChar χ).base = .ofChar χ.unitaryPart χ.unitaryPart_isUnitary := rfl

@[simp] lemma exp_ofChar : (ofChar χ).exp = χ.exponent := rfl

@[simp] lemma rank_ofChar : (ofChar χ).rank = 1 := rfl

end Letter

end OAI.NumberTheory.Langlands.BZ
