module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Artinian.Module

/-! # Algebraic lemmas for eventual independence -/

open Function

namespace LinearMap

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module S N]

public lemma mem_smul_top_iff (f : M →ₛₗ[σ] N) (hf : Bijective f) (I : Ideal R) (x : M) :
    x ∈ I • (⊤ : Submodule R M) ↔
      f x ∈ I.map σ • (⊤ : Submodule S N) := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f' : M →ₗ[R] N := { f with map_smul' := f.map_smul' }
  change _ ↔ f' x ∈ ((I.map (algebraMap R S)) • (⊤ : Submodule S N)).restrictScalars R
  rw [I.smul_restrictScalars, Submodule.restrictScalars_top, ← Submodule.mem_comap,
    Submodule.comap_smul'' (f := f') hf.injective (f'.range_eq_top.mpr hf.surjective).ge,
    Submodule.comap_top]

public lemma exists_pow_smul_separating [IsNoetherianRing S] [IsLocalRing S]
    [Module.Finite S N] [IsArtinian R M] (f : M →ₛₗ[σ] N) (hf : Injective f)
    {I : Ideal S} (h : I ≠ ⊤) :
    ∃ n : ℕ, ∀ x, f x ∈ I ^ n • (⊤ : Submodule S N) → x = 0 := by
  let a (n : ℕ) := Submodule.comap f (I ^ n • ⊤)
  have mono : Antitone a :=
    fun _ _ h => Submodule.comap_mono (Submodule.smul_mono (Ideal.pow_le_pow_right h) le_rfl)
  obtain ⟨n, hn : ∀ m, n ≤ m → a n = a m⟩ := IsArtinian.monotone_stabilizes ⟨a,mono⟩
  refine ⟨n, fun x hx => hf ?_⟩
  rw [map_zero, ← Submodule.mem_bot (R := S), ← I.iInf_pow_smul_eq_bot_of_isLocalRing h,
    Submodule.mem_iInf]
  intro m
  change x ∈ a m
  apply mono (le_max_left m n)
  rw [← hn _ (le_max_right ..)]
  exact hx

end LinearMap
