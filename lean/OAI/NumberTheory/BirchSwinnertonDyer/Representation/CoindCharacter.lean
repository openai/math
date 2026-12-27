module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Coind

/-!
# The character of a coinduced representation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module BSD.Common

namespace Representation
open _root_.Representation

variable {H G k ι V : Type*} [Group H] [Group G] [Field k]
    (φ : H →* G)

open Classical in
/-- Evaluation on the image, zero elsewhere (used with injective φ). -/
def extendHere (x : G) : (H → k) →ₗ[k] k :=
  if h : x ∈ φ.range then LinearMap.proj (Classical.choose h) else 0

lemma extendHere_of_notMem (f : H → k) {x} (hx : x ∉ φ.range) :
    extendHere φ x f = 0 := by
  simp [extendHere, hx]

lemma extendHere_apply (inj : Function.Injective φ) (f : H → k) (h : H) :
    extendHere φ (φ h) f = f h := by
  have hx : φ h ∈ φ.range := ⟨h,rfl⟩
  rw [extendHere, _root_.dite_eq_left hx]
  exact congrArg f (inj (Classical.choose_spec hx))

section

variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V)

lemma character_coind_transversal (inj : Function.Injective φ) [Fintype ι]
    {t : ι → G} (ht : IsTransversal φ t) (g : G) :
    (coind φ ρ).character g =
      ∑ i, extendHere φ (t i * g * (t i)⁻¹) ρ.character := by
  classical
  rw [character, ← LinearMap.trace_conj' _ (ht.equiv ρ inj), trace_pi]
  refine Finset.sum_congr rfl fun i _ => ?_
  let D : Module.End k V :=
    (LinearMap.proj i ∘ₗ (ht.equiv ρ inj).conj (coind φ ρ g)) ∘ₗ LinearMap.single k (fun _ => V) i
  change LinearMap.trace k V D = _
  have hd (x : V) : D x = ((ht.equiv ρ inj).symm (Pi.single i x)).1 (t i * g) := rfl
  by_cases hm : t i * g * (t i)⁻¹ ∈ φ.range
  · obtain ⟨h, hh⟩ := hm
    have he : D = ρ h := by
      ext x
      rw [hd, ← (eq_mul_inv_iff_mul_eq.mp hh), ht.equiv_symm_apply, Pi.single_eq_same]
    rw [he, ← hh, extendHere_apply φ inj]
    rfl
  · have he : D = 0 := by
      obtain ⟨h, j, he⟩ := ht.cover (t i * g)
      have hne : j ≠ i := by
        rintro rfl
        exact hm ⟨h, eq_mul_inv_iff_mul_eq.mpr he.symm⟩
      ext x
      rw [hd, he, ht.equiv_symm_apply, Pi.single_eq_of_ne hne, map_zero]
      rfl
    rw [he, map_zero, extendHere_of_notMem _ _ hm]

end

variable [φ.range.FiniteIndex]

/-- Induction on characters. Linear operation defined for arbitrary functions,
with a dependence on the choice of coset representatives in that generality. -/
def induceCharacter : (H → k) →ₗ[k] (G → k) :=
  letI := Fintype.ofFinite (G ⧸ φ.range)
  LinearMap.pi (fun g => ∑ i : G ⧸ φ.range, extendHere φ (i.out⁻¹ * g * i.out))

lemma induceCharacter_apply [inst : Fintype (G ⧸ φ.range)] (f : H → k) (g : G) :
    induceCharacter φ f g =
      ∑ i : G ⧸ φ.range, extendHere φ (i.out⁻¹ * g * i.out) f := by
  cases Subsingleton.elim inst (Fintype.ofFinite (G ⧸ φ.range))
  simp [induceCharacter, LinearMap.sum_apply]

lemma character_coind [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k H V) (inj : Function.Injective φ) :
    (coind φ ρ).character = induceCharacter φ ρ.character := by
  let := Fintype.ofFinite (G ⧸ φ.range)
  funext g
  rw [induceCharacter_apply, character_coind_transversal _ _ inj (IsTransversal.standard φ)]
  simp

lemma induceCharacter_mul (inj : Function.Injective φ)
    (f : H → k) (h : G → k) (hc : ∀ x y, h (y⁻¹ * x * y) = h x) :
    induceCharacter φ ((h ∘ φ) * f) = h * induceCharacter φ f := by
  let := Fintype.ofFinite (G ⧸ φ.range)
  funext g
  rw [Pi.mul_apply, induceCharacter_apply, induceCharacter_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : i.out⁻¹ * g * i.out ∈ φ.range
  · obtain ⟨x,hx⟩ := hx
    rw [← hx, extendHere_apply _ inj, extendHere_apply _ inj, Pi.mul_apply,
      Function.comp_apply, hx, hc]
  · simp [extendHere_of_notMem _ _ hx]

lemma induceCharacter_map {k' : Type*} [Field k'] (σ : k →+* k')
    (f : H → k) (g : G) :
    induceCharacter φ (σ ∘ f) g = σ (induceCharacter φ f g) := by
  let := Fintype.ofFinite (G ⧸ φ.range)
  rw [induceCharacter_apply, induceCharacter_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold extendHere
  split
  · rfl
  · simp

lemma induceCharacter_one_normal [φ.range.Normal] (g : G) [Decidable (g ∈ φ.range)] :
    induceCharacter φ (1 : H → k) g = if g ∈ φ.range then (φ.range.index : k) else 0 := by
  let := Fintype.ofFinite (G ⧸ φ.range)
  rw [induceCharacter_apply]
  have hm (x : G) : x⁻¹ * g * x ∈ φ.range ↔ g ∈ φ.range := by
    have n : φ.range.Normal := inferInstance
    constructor
    · intro h
      simpa [mul_assoc] using n.conj_mem _ h x
    · intro h
      simpa using n.conj_mem g h x⁻¹
  split
  · rename_i hg
    simp [extendHere, hm, hg, Subgroup.index, Nat.card_eq_fintype_card]
  · rename_i hg
    simp [extendHere, hm, hg]

/-- Adjointness with respect to normalized pairings. Here in bilinear,
denominator-free form; even valid if the inducing function isn't central. -/
lemma sum_mul_induceCharacter [Fintype G] [Fintype H] (inj : Function.Injective φ)
    (f : H → k) (h : G → k) (hc : ∀ x y, h (y⁻¹ * x * y) = h x) :
    ∑ g, h g * induceCharacter φ f g = φ.range.index * ∑ x, h (φ x) * f x := by
  let := Fintype.ofFinite (G ⧸ φ.range)
  change ∑ g, (h * induceCharacter φ f) g = _
  rw [← induceCharacter_mul _ inj f h hc]
  simp_rw [induceCharacter_apply]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (g := fun _ => ∑ x, h (φ x) * f x) (fun i _ => ?_)).trans ?_
  · have he : ∀ g, i.out⁻¹ * g * i.out = MulAut.conj i.out⁻¹ g := by simp
    simp_rw [he]
    refine (Equiv.sum_comp (MulAut.conj i.out⁻¹).toEquiv
      (fun g => extendHere φ g ((h ∘ φ) * f))).trans ?_
    symm
    refine Fintype.sum_of_injective φ inj _ _ ?_ ?_
    · exact fun x hx => extendHere_of_notMem _ _ hx
    · intro x
      rw [extendHere_apply _ inj]; rfl
  · simp [Subgroup.index, Nat.card_eq_fintype_card]

end Representation

end OAI.NumberTheory.BirchSwinnertonDyer
