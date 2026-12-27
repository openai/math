module

public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Relation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.CoindCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Powers of linear characters and cyclic decomposition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module

namespace BSD.Common.ArtinRep

variable {F : Type} [Field F] (A : ArtinRep F)

/-- Cardinality of the image. -/
abbrev imageOrder : ℕ := Nat.card A.Image

lemma imageOrder_pos [CharZero F] : 0 < A.imageOrder :=
  letI := A.finite_image
  Nat.card_pos

lemma pow_imageOrder [CharZero F] (g : GalAbs F) : A.ρ g ^ A.imageOrder = 1 := by
  change A.faithful (g : A.Image) ^ _ = _
  rw [← map_pow, imageOrder, pow_card_eq_one', map_one]

variable (h : A.dim = 1)

include h

lemma trace_smul_one (c : ℂ) :
    LinearMap.trace ℂ A (c • 1) = c := by
  simp [LinearMap.trace_one, show finrank ℂ A = 1 from h]

lemma action (g : GalAbs F) :
    A.ρ g = A.character g • 1 := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (h.symm ▸ Nat.zero_lt_one)
  have hd : finrank ℂ (Module.End ℂ A) = 1 := by
    simp [Module.End, Module.finrank_linearMap, show finrank ℂ A = 1 from h]
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp hd (A.ρ g)
  change _ = LinearMap.trace ℂ A (A.ρ g) • 1
  rw [← hc, trace_smul_one _ h]

lemma character_mul (g g' : GalAbs F) :
    A.character (g * g') = A.character g * A.character g' := by
  change LinearMap.trace ℂ A (A.ρ _) = _
  rw [map_mul, action _ h, action _ h, smul_mul_smul_comm, one_mul, trace_smul_one _ h]

/-- The character as a multiplicative homomorphism. -/
def linearCharacter : GalAbs F →* ℂ where
  toFun := A.character
  map_mul' := character_mul A h
  map_one' := by simp [h]

lemma character_eq_one_iff (g : GalAbs F) :
    A.character g = 1 ↔ g ∈ A.ρ.ker := by
  change _ ↔ A.ρ g = 1
  constructor
  · intro hg
    rw [action _ h, hg, one_smul]
  · intro hg
    change LinearMap.trace ℂ A _ = _
    rw [hg, ← one_smul ℂ (1 : Module.End ℂ A), trace_smul_one _ h]

lemma commute (g g' : GalAbs F) : Commute (A.ρ g) (A.ρ g') := by
  rw [action _ h]
  exact (Commute.one_left _).smul_left _

/-- nth power character, using the same space. -/
def power (n : ℕ) : ArtinRep F where
  carrier := A
  ρ := {
    toFun := fun g => A.ρ g ^ n
    map_one' := by simp
    map_mul' := fun g g' => by rw [map_mul, (A.commute h g g').mul_pow]
  }
  openKer := Subgroup.isOpen_mono (by
    intro g hg
    change A.ρ g ^ n = 1
    rw [show A.ρ g = 1 from hg, one_pow]) A.openKer

@[simp] lemma dim_power (n : ℕ) : (A.power h n).dim = 1 := h

@[simp] lemma power_one : A.power h 1 = A := by
  rcases A with ⟨⟨V,ρ⟩,hk⟩
  dsimp [power]
  congr

@[simp] lemma character_power (n : ℕ) (g : GalAbs F) :
    (A.power h n).character g = A.character g ^ n := by
  change LinearMap.trace ℂ A (A.ρ g ^ n) = _
  rw [action _ h, smul_pow, one_pow, trace_smul_one _ h]

lemma character_pow_imageOrder [CharZero F] (g : GalAbs F) :
    A.character g ^ A.imageOrder = 1 := by
  change A.linearCharacter h g ^ _ = _
  rw [← map_pow]
  apply (character_eq_one_iff _ h _).mpr
  change A.ρ _ = 1
  rw [map_pow, pow_imageOrder]

lemma ker_le_power (n : ℕ) : A.ρ.ker ≤ (A.power h n).ρ.ker := by
  intro g hg
  change A.ρ g ^ n = 1
  rw [show A.ρ g = 1 from hg, one_pow]

lemma ker_eq_or_order_lt [CharZero F] (n : ℕ) :
    A.ρ.ker = (A.power h n).ρ.ker ∨ (A.power h n).imageOrder < A.imageOrder := by
  have : A.ρ.ker.FiniteIndex := ⟨A.imageOrder_pos.ne'⟩
  rcases (A.ker_le_power h n).eq_or_lt with he|hlt
  · exact .inl he
  · exact .inr (Subgroup.index_strictAnti hlt)

lemma sum_power_character [CharZero F] (g : GalAbs F) [Decidable (g ∈ A.ρ.ker)] :
    ∑ i : Fin A.imageOrder, (A.power h (i.val + 1)).character g =
      if g ∈ A.ρ.ker then (A.imageOrder : ℂ) else 0 := by
  simp_rw [character_power]
  split
  · rename_i hg
    simp [(A.character_eq_one_iff h g).mpr hg]
  · rename_i hg
    have he := geom_sum_mul (A.character g) A.imageOrder
    rw [character_pow_imageOrder A h g, sub_self, mul_eq_zero] at he
    have hn := sub_ne_zero.mpr ((A.character_eq_one_iff h g).not.mpr hg)
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => A.character g ^ i),
      he.resolve_right hn, zero_mul]

variable [NumberField F]

theorem power_combo :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Places E),
      Combo ((triv E).coind ℚ)
        (fun i : Fin A.imageOrder => (A.power h (i.val + 1)).coind ℚ) (fun _ => 1) := by
  classical
  obtain ⟨E,hE⟩ := GalAbs.exists_quotient_ker_eq A.ρ.ker A.openKer
  let : NumberField E := NumberField.of_module_finite F E
  have hd : Module.finrank F E = A.imageOrder := by
    rw [← IsGalois.card_aut_eq_finrank]
    unfold imageOrder Image
    rw [← hE]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (GalAbs.quotient E.val).toMonoidHom (GalAbs.quotient_surjective E.val)).symm.toEquiv
  have hc : Combo ((triv E).coind F)
      (fun i : Fin A.imageOrder => A.power h (i.val + 1)) (fun _ => 1) := by
    intro g
    have hg : GalAbs.quotient E.val g = 1 ↔ g ∈ A.ρ.ker := by rw [← hE]; rfl
    rw [character_coind_triv_galois F E E.val, hd]
    simp only [Int.cast_one, one_mul, hg]
    exact (A.sum_power_character h g).symm
  refine ⟨E, inferInstance, inferInstance, Places.canonical E, fun g => ?_⟩
  rw [← character_coind_coind ℚ F (triv E)]
  exact hc.coind_aux ℚ g

theorem cyclic_aux :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Places E)
      (n : ℕ) (B : Fin n → ArtinRep F),
      (∀ i, (B i).dim = 1) ∧ (∃ i, B i = A) ∧
      Combo ((triv E).coind ℚ) (fun i => (B i).coind ℚ) (fun _ => 1) := by
  obtain ⟨E,_,_,_,hc⟩ := A.power_combo h
  exact ⟨E, inferInstance, inferInstance, inferInstance, A.imageOrder,
    fun i => A.power h (i.val + 1), fun _ => h,
    ⟨⟨0,A.imageOrder_pos⟩, A.power_one h⟩, hc⟩

end BSD.Common.ArtinRep

end OAI.NumberTheory.BirchSwinnertonDyer
