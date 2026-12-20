module
public import OAI.NumberTheory.BSD.RADCOM.KB
public import Mathlib.NumberTheory.NumberField.Basic

/-! # The number fields -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Bundled number field inside our algebraic closure. `F : NF` coerces to type
via `F.field : IntermediateField ℚ KB`, as well as set. -/
structure NF where
  field : IntermediateField ℚ KB
  fd : FiniteDimensional ℚ field

namespace NF

lemma field_injective : Function.Injective field := by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl

instance : SetLike NF KB := ⟨fun F => F.field, SetLike.coe_injective.comp field_injective⟩

instance : CoeSort NF Type := ⟨fun F => F.field⟩

@[simp] lemma mem_field {x : KB} {F : NF} : x ∈ F.field ↔ x ∈ F := Iff.rfl

attribute [instance] fd

variable (F G : NF)

instance : NumberField F where

instance : PartialOrder NF := .lift field field_injective

instance : IsConcreteLE NF KB := ⟨Iff.rfl⟩

@[ext] lemma ext {F G : NF} (h : ∀ x : KB, x ∈ F ↔ x ∈ G) : F = G := SetLike.ext h

instance : SubfieldClass NF KB where
  add_mem {F} := F.field.add_mem
  zero_mem F := F.field.zero_mem
  neg_mem {F} := F.field.neg_mem
  mul_mem {F} := F.field.mul_mem
  one_mem F := F.field.one_mem
  inv_mem {F} := F.field.inv_mem

@[simp] lemma coe_mem (x : F) : (x : KB) ∈ F := x.property

lemma of_le_fd {K : IntermediateField ℚ KB} (h : K ≤ F.field) :
    FiniteDimensional ℚ K :=
  .of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

instance : Max NF := ⟨fun F G => ⟨F.field ⊔ G.field, inferInstance⟩⟩
instance : Min NF := ⟨fun F G => ⟨F.field ⊓ G.field, F.of_le_fd inf_le_left⟩⟩
instance : Lattice NF := field_injective.lattice _ Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)
instance : OrderBot NF where
  bot := ⟨⊥, (IntermediateField.botEquiv ℚ KB).symm.toLinearEquiv.finiteDimensional⟩
  bot_le _ := bot_le (α := IntermediateField ℚ KB)

lemma field_bot : (⊥ : NF).field = ⊥ := rfl

lemma field_sup : (F ⊔ G).field = F.field ⊔ G.field := rfl
lemma field_inf : (F ⊓ G).field = F.field ⊓ G.field := rfl

variable {F G}
@[simp] lemma field_le_field : F.field ≤ G.field ↔ F ≤ G := Iff.rfl
@[simp] lemma field_inj : F.field = G.field ↔ F = G := field_injective.eq_iff
@[simp] lemma mem_inf {x : KB} : x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

def incl (h : F ≤ G) : F →ₐ[ℚ] G := IntermediateField.inclusion h

@[simp] lemma coe_incl (h : F ≤ G) (x : F) : (incl h x : KB) = x := rfl

def adjoin {S : Set KB} (h : S.Finite) : NF :=
  let := h.fintype
  ⟨IntermediateField.adjoin ℚ S,
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _⟩

lemma adjoin_le {S} (h : Set.Finite S) : adjoin h ≤ F ↔ S ⊆ F :=
  IntermediateField.adjoin_le_iff

lemma subset_adjoin {S} (h : Set.Finite S) : S ⊆ adjoin h := (adjoin_le h).mp le_rfl

lemma exists_mem (x : KB) : ∃ F : NF, x ∈ F :=
  ⟨_, subset_adjoin (Set.finite_singleton x) rfl⟩

end NF

/-- A fixed number field or the whole algebraic closure. -/
abbrev Ground := WithTop NF

end OAI.NumberTheory.BSD.RADCOM
