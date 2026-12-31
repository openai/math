module

public import OAI.NumberTheory.Langlands.ContinuousRingEquiv.LanglandsContinuousRingEquiv
public import OAI.NumberTheory.Langlands.HeckeDefs
public import OAI.NumberTheory.Langlands.AddCharacter

/-!
# Transport of characters through topological ring isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace AddCharacter

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T]
variable (e : ContinuousRingEquiv R S)

/-- Transport an additive character. -/
def transport (ψ : AddCharacter R) : AddCharacter S :=
  ψ.comp e.symm.add

@[simp] lemma transport_apply (ψ : AddCharacter R) (x : S) :
    transport e ψ x = ψ (e.symm x) := rfl

@[simp] lemma transport_refl (ψ : AddCharacter R) :
    transport (.refl R) ψ = ψ := rfl

@[simp] lemma transport_trans (f : ContinuousRingEquiv S T) (ψ : AddCharacter R) :
    transport (e.trans f) ψ = transport f (transport e ψ) := rfl

@[simp] lemma transport_symm_transport (ψ : AddCharacter R) :
    transport e.symm (transport e ψ) = ψ := by ext; simp

@[simp] lemma transport_transport_symm (ψ : AddCharacter S) :
    transport e (transport e.symm ψ) = ψ := by ext; simp

lemma transport_bijective : Function.Bijective (transport e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨transport e.symm, transport_symm_transport e, transport_transport_symm e⟩

@[simp] lemma transport_one : transport e 1 = 1 := rfl

@[simp] lemma transport_eq_one_iff {ψ : AddCharacter R} :
    transport e ψ = 1 ↔ ψ = 1 := by
  rw [← transport_one e, (transport_bijective e).injective.eq_iff]

@[simp] lemma transport_mul (ψ φ : AddCharacter R) :
    transport e (ψ * φ) = transport e ψ * transport e φ := rfl

@[simp] lemma transport_inv (ψ : AddCharacter R) :
    transport e ψ⁻¹ = (transport e ψ)⁻¹ := rfl

end AddCharacter

namespace LocalChar

open Langlands

variable {R S T : Type} [Field R] [Field S] [Field T]
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T]
variable (e : ContinuousRingEquiv R S)

/-- Transport a local character. -/
def transport (χ : LocalChar R) : LocalChar S :=
  χ.comp e.symm.units

@[simp] lemma transport_apply (χ : LocalChar R) (x : Sˣ) :
    transport e χ x = χ (e.symm.units x) := rfl

@[simp] lemma transport_refl (χ : LocalChar R) :
    transport (.refl R) χ = χ := rfl

@[simp] lemma transport_trans (f : ContinuousRingEquiv S T) (χ : LocalChar R) :
    transport (e.trans f) χ = transport f (transport e χ) := rfl

@[simp] lemma transport_symm_transport (χ : LocalChar R) :
    transport e.symm (transport e χ) = χ := by ext; simp

@[simp] lemma transport_transport_symm (χ : LocalChar S) :
    transport e (transport e.symm χ) = χ := by ext; simp

lemma transport_bijective : Function.Bijective (transport e) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨transport e.symm, transport_symm_transport e, transport_transport_symm e⟩

@[simp] lemma transport_one : transport e 1 = 1 := rfl

@[simp] lemma transport_eq_one_iff {χ : LocalChar R} :
    transport e χ = 1 ↔ χ = 1 := by
  rw [← transport_one e, (transport_bijective e).injective.eq_iff]

@[simp] lemma transport_mul (χ φ : LocalChar R) :
    transport e (χ * φ) = transport e χ * transport e φ := rfl

@[simp] lemma transport_inv (χ : LocalChar R) :
    transport e χ⁻¹ = (transport e χ)⁻¹ := rfl

@[simp] lemma transport_isUnitary_iff (χ : LocalChar R) :
    (transport e χ).IsUnitary ↔ χ.IsUnitary := by
  constructor
  · intro h x
    simpa using h (e.units x)
  · exact fun h _ => h _

end LocalChar

end OAI.NumberTheory.Langlands
