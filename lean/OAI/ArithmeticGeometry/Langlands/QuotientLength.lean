module

public import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Length of quotients; exact sequences
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped ENNReal
open Submodule Function

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {M : Type*} [AddCommGroup M] [Module (AinfC p) M]
  {N : Type*} [AddCommGroup N] [Module (AinfC p) N]
  {P : Type*} [AddCommGroup P] [Module (AinfC p) P]
  {X Y Z : Submodule (AinfC p) M}

theorem boxOut_le_boxLen (X Y : Submodule A M) : boxOut p X Y ≤ boxLen p M :=
  boxOut_mono le_top bot_le

theorem boxLen_subsingleton (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (AinfC p) M] [Subsingleton M] :
    boxLen p M = 0 := by
  unfold boxLen
  exact boxOut_zero (fun x _ ↦ (mem_bot _).mpr (Subsingleton.elim _ _))

theorem boxLen_submodule (X : Submodule A M) : boxLen p X = boxOut p X ⊥ := by
  rw [← boxOut_top_subtype, comap_bot, ker_subtype]
  rfl

theorem boxLen_quotient (X : Submodule A M) : boxLen p (M ⧸ X) = boxOut p ⊤ X := by
  rw [boxLen, ← boxOut_comap_surjective X.mkQ X.mkQ_surjective,
    comap_top, comap_bot, ker_mkQ]

theorem boxOut_eq_boxLen (X Y : Submodule A M) :
    boxOut p X Y = boxLen p (X ⧸ Y.comap X.subtype) := by
  rw [boxLen_quotient, boxOut_top_subtype]

theorem boxLen_quotient_add (X : Submodule A M) :
    boxLen p (M ⧸ X) + boxLen p X = boxLen p M := by
  rw [boxLen_quotient, boxLen_submodule]
  exact boxOut_add le_top bot_le

theorem boxLen_range (f : M →ₗ[A] N) : boxLen p f.range = boxOut p ⊤ f.ker := by
  rw [boxLen_submodule, ← Submodule.map_top, boxOut_map, comap_bot]

theorem boxLen_range_add_ker (f : M →ₗ[A] N) :
    boxLen p f.range + boxLen p f.ker = boxLen p M := by
  rw [boxLen_range, boxLen_submodule]
  exact boxOut_add le_top bot_le

theorem boxLen_range_injective (f : M →ₗ[A] N) (hf : Injective f) :
    boxLen p f.range = boxLen p M := by
  rw [boxLen_range, LinearMap.ker_eq_bot.mpr hf]
  rfl

theorem boxLen_range_surjective (f : M →ₗ[A] N) (hf : Surjective f) :
    boxLen p f.range = boxLen p N := by
  rw [boxLen_submodule, LinearMap.range_eq_top.mpr hf]
  rfl

theorem boxLen_congr (e : M ≃ₗ[A] N) : boxLen p M = boxLen p N := by
  rw [← boxLen_range_injective e.toLinearMap e.injective]
  exact boxLen_range_surjective _ e.surjective

theorem boxLen_le_of_injective (f : M →ₗ[A] N) (hf : Injective f) :
    boxLen p M ≤ boxLen p N := by
  rw [← boxLen_range_injective f hf, boxLen_submodule]
  exact boxOut_le_boxLen ..

theorem boxLen_le_of_surjective (f : M →ₗ[A] N) (hf : Surjective f) :
    boxLen p N ≤ boxLen p M := by
  rw [← boxLen_range_surjective f hf, boxLen_range]
  exact boxOut_le_boxLen ..

theorem boxLen_exact (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    boxLen p N = boxLen p M + boxLen p P := by
  rw [← boxLen_range_add_ker g, add_comm, boxLen_range_surjective g hg,
    h.linearMap_ker_eq, boxLen_range_injective f hf]

theorem boxLen_exact_le (f : M →ₗ[A] N) (g : N →ₗ[A] P) (h : Exact f g) :
    boxLen p N ≤ boxLen p M + boxLen p P := by
  rw [← boxLen_range_add_ker g, add_comm, h.linearMap_ker_eq,
    boxLen_range f, boxLen_submodule]
  exact add_le_add (boxOut_le_boxLen ..) (boxOut_le_boxLen ..)

section
variable (p M N)

theorem boxLen_prod : boxLen p (M × N) = boxLen p M + boxLen p N := by
  rw [← boxLen_range_add_ker (LinearMap.snd A M N), add_comm,
    boxLen_range_surjective _ LinearMap.snd_surjective,
    LinearMap.ker_snd, boxLen_range_injective _ LinearMap.inl_injective]

theorem boxLen_pi {ι : Type*} [Fintype ι] (D : ι → Type*) [∀ i, AddCommGroup (D i)]
    [∀ i, Module A (D i)] :
    boxLen p (∀ i, D i) = ∑ i, boxLen p (D i) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro α β _ e ih D _ _
    let := Fintype.ofEquiv β e.symm
    rw [← boxLen_congr (LinearEquiv.piCongrLeft A D e),
      ih (fun i ↦ D (e i))]
    exact e.sum_comp (fun i ↦ boxLen p (D i))
  · intro D _ _
    rw [boxLen_subsingleton, Fintype.sum_empty]
  · intro α _ ih D _ _
    rw [boxLen_congr (LinearEquiv.piOptionEquivProd A),
      boxLen_prod, ih (fun i ↦ D (some i)), Fintype.sum_option]

theorem boxLen_pi_const (ι : Type*) [Finite ι] :
    boxLen p (ι → M) = Nat.card ι * boxLen p M := by
  let := Fintype.ofFinite ι
  rw [boxLen_pi p (fun _ ↦ M), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

end

theorem boxReal_nonneg (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module (AinfC p) M] : 0 ≤ boxReal p M := ENNReal.toReal_nonneg

theorem boxReal_congr (e : M ≃ₗ[A] N) : boxReal p M = boxReal p N :=
  congrArg _ (boxLen_congr e)

end OAI.ArithmeticGeometry.Langlands
