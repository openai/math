module
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithfully flat base change in the IsBC API
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
  {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]
  [Module R M₁] [Module R M₂] [Module R M₃]
  [Module S N₁] [Module S N₂] [Module S N₃]
  {i₁ : M₁ → N₁} {i₂ : M₂ → N₂} {i₃ : M₃ → N₃}

lemma injective_faithfullyFlat (h : IsBC σ i₁) (ff : σ.FaithfullyFlat) :
    Injective i₁ := by
  let := σ.toAlgebra
  have : Module.FaithfullyFlat R S := ff
  change IsBC (algebraMap R S) i₁ at h
  intro x y e
  rw [← h.equiv_apply, ← h.equiv_apply] at e
  exact Module.FaithfullyFlat.tensorProduct_mk_injective M₁ (h.equiv.injective e)

variable (h : IsBC σ i₁) (k : IsBC σ i₂) (ff : σ.FaithfullyFlat)
  (f : M₁ →ₗ[R] M₂) (g : N₁ →ₗ[S] N₂) (sq : ∀ x, g (i₁ x) = i₂ (f x))
include h k ff sq

lemma ff_range_iff (y : M₂) :
    (∃ x, g x = i₂ y) ↔ ∃ x, f x = y := by
  refine ⟨?_, fun ⟨x,e⟩ ↦ ⟨i₁ x, (sq x).trans (congrArg i₂ e)⟩⟩
  rintro ⟨x,hx⟩
  let := σ.toAlgebra
  let Q := M₂ ⧸ LinearMap.range f
  let m : Q →ₛₗ[σ] S ⊗[R] Q := (tensor R S Q).linearMap
  have hm : Injective m := (tensor R S Q).injective_faithfullyFlat ff
  let t : M₂ →ₛₗ[σ] S ⊗[R] Q := m.comp (LinearMap.range f).mkQ
  have zero (x : N₁) : k.lift t (g x) = 0 := by
    induction x using h.induction with
    | smul a x =>
      rw [map_smul, sq, map_smul, k.lift_apply]
      have z : (LinearMap.range f).mkQ (f x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
      change a • m ((LinearMap.range f).mkQ (f x)) = 0
      rw [z,map_zero,smul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  have z := zero x
  rw [hx, k.lift_apply] at z
  have e : (LinearMap.range f).mkQ y = 0 := hm (z.trans (map_zero m).symm)
  exact (Submodule.Quotient.mk_eq_zero _).mp e

lemma ff_injective_iff : Injective g ↔ Injective f :=
  ⟨fun hg _ _ e ↦ h.injective_faithfullyFlat ff (hg (by rw [sq,sq,e])),
    fun hf ↦ map_injective f g h k sq hf ff.flat⟩

lemma ff_surjective_iff : Surjective g ↔ Surjective f :=
  ⟨fun hg y ↦ (ff_range_iff h k ff f g sq y).mp (hg _),
    map_surjective f g k sq⟩

lemma ff_bijective_iff : Bijective g ↔ Bijective f :=
  and_congr (ff_injective_iff h k ff f g sq) (ff_surjective_iff h k ff f g sq)

lemma ff_exact_iff (ℓ : IsBC σ i₃)
    (f' : M₂ →ₗ[R] M₃) (g' : N₂ →ₗ[S] N₃) (sq' : ∀ x, g' (i₂ x) = i₃ (f' x)) :
    Exact g g' ↔ Exact f f' := by
  refine ⟨fun E y ↦ ?_, fun e ↦ map_exact_or f f' g g' h k ℓ sq sq' e (.inr ff.flat)⟩
  rw [← (ℓ.injective_faithfullyFlat ff).eq_iff, ← sq', show i₃ 0 = 0 from map_zero ℓ.linearMap]
  exact (E _).trans (ff_range_iff h k ff f g sq y)

end OAI.NumberTheory.Transcendence.IsBC
