module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FiniteGroups


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Function

def len (ℓ : ℕ) (A : Type*) : ℤ := padicValNat ℓ (Nat.card A)

variable (ℓ : ℕ) {A B C : Type*}

lemma len_eq (A : Type*) : len ℓ A = padicValRat ℓ (Nat.card A) := by
  simp [len]

lemma len_nonneg (A : Type*) : 0 ≤ len ℓ A := by
  unfold len
  exact Int.natCast_nonneg _

lemma len_congr (e : A ≃ B) : len ℓ A = len ℓ B := by
  simp only [len, Nat.card_congr e]

lemma len_bijective {f : A → B} (hf : Bijective f) : len ℓ A = len ℓ B :=
  len_congr ℓ (Equiv.ofBijective f hf)

lemma len_range_inj {f : A → B} (hf : Injective f) : len ℓ (Set.range f) = len ℓ A :=
  len_congr ℓ (Equiv.ofInjective f hf).symm

lemma len_range_surj {f : A → B} (hf : Surjective f) : len ℓ (Set.range f) = len ℓ B :=
  len_bijective ℓ (f := Subtype.val) ⟨Subtype.val_injective, fun b => ⟨⟨b, hf b⟩, rfl⟩⟩

lemma len_subsingleton (A : Type*) [Subsingleton A] : len ℓ A = 0 := by
  cases isEmpty_or_nonempty A <;> simp [len, Nat.card_unique]

variable [Fact ℓ.Prime]

lemma len_prod (A B : Type*) [Nonempty A] [Finite A] [Nonempty B] [Finite B] :
    len ℓ (A × B) = len ℓ A + len ℓ B := by
  rw [len, Nat.card_prod, padicValNat.mul Nat.card_pos.ne' Nat.card_pos.ne', Int.natCast_add]
  rfl

section
variable [Finite B] [AddGroup B] [AddGroup C]
  {F : Type*} [FunLike F B C] [AddMonoidHomClass F B C] {f : A → B} {g : F}

lemma len_exact (e : Exact f g) :
    len ℓ B = len ℓ (Set.range f) + len ℓ (Set.range g) := by
  have : Nonempty (Set.range f) := ⟨⟨_,(e _).mp (map_zero g)⟩⟩
  rw [len_congr ℓ (OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.exactEquiv e), len_prod]

lemma len_short (hi : Injective f) (e : Exact f g) (hs : Surjective g) :
    len ℓ B = len ℓ A + len ℓ C := by
  rw [len_exact ℓ e, len_range_inj ℓ hi, len_range_surj ℓ hs]

lemma len_ker_add_range (g : B →+ C) :
    len ℓ B = len ℓ g.ker + len ℓ g.range := by
  have e : Exact g.ker.subtype g := by
    intro b; simp
  rw [len_exact ℓ e, len_range_inj ℓ g.ker.subtype_injective]
  rfl
end

section
variable [Finite A] [AddGroup A]

lemma len_subgroup (H : AddSubgroup A) :
    len ℓ A = len ℓ (A ⧸ H) + len ℓ H :=
  (len_congr ℓ AddSubgroup.addGroupEquivQuotientProdAddSubgroup).trans (len_prod ..)

lemma len_subgroup_le (H : AddSubgroup A) :
    len ℓ H ≤ len ℓ A :=
  (le_add_of_nonneg_left (len_nonneg ℓ _)).trans_eq (len_subgroup ℓ H).symm

end

variable [AddGroup A] [AddGroup B]
  {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] {f : F}

lemma len_le_inj [Finite B] (hi : Injective f) :
    len ℓ A ≤ len ℓ B := by
  rw [← len_range_inj ℓ hi]
  exact len_subgroup_le ℓ (f : A →+ B).range

lemma len_le_surj [Finite A] (hs : Surjective f) :
    len ℓ B ≤ len ℓ A := by
  rw [← len_range_surj ℓ hs, len_ker_add_range ℓ (f : A →+ B)]
  exact le_add_of_nonneg_left (len_nonneg ℓ _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
