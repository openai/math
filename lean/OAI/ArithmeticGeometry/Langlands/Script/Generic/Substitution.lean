module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Based
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Linear substitution on vector families
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED TensorProduct

variable {X : Type} {A B : Type*}
variable [AddCommGroup A] [Module K0 A] [AddCommGroup B] [Module K0 B]

private theorem inj : Function.Injective (piScalarRightHom K0 K0 A X) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n,a,f,rfl⟩ := exists_sum_tmul_eq z
  simp only [map_sum, piScalarRightHom_tmul] at hz
  let V := Submodule.span K0 (Set.range f)
  have : Module.Finite K0 V := Module.Finite.span_of_finite K0 (Set.finite_range f)
  obtain ⟨p,_⟩ := Puncture.select (V := V) (fun _ => True)
    (fun _ _ h => funext fun x => h x trivial)
  have E (i : Fin n) :
      a i ⊗ₜ[K0] f i = ∑ j, (f i j.val • a i) ⊗ₜ[K0] (p.L j).val := by
    simp only [smul_tmul, ← tmul_sum]
    congr 1
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [mul_comm] using (p.interpolate (f := f i)
      (Submodule.subset_span (Set.mem_range_self i)) x).symm
  simp_rw [E]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := congrFun hz j
  rw [Finset.sum_apply, Pi.zero_apply] at h
  rw [← sum_tmul, h, zero_tmul]

variable (ℓ : (X → K0) →ₗ[K0] A →ₗ[K0] B)

theorem exists_substitution :
    ∃ L : (X → A) →ₗ[K0] B, ∀ f a, L (blade f a) = ℓ f a := by
  obtain ⟨g,hg⟩ := (piScalarRightHom K0 K0 A X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨(lift ℓ.flip).comp g, fun f a => ?_⟩
  have z := LinearMap.congr_fun hg (a ⊗ₜ[K0] f)
  rw [LinearMap.comp_apply, piScalarRightHom_tmul, LinearMap.id_apply] at z
  rw [blade_def, LinearMap.comp_apply, z, lift.tmul, LinearMap.flip_apply]

/-- Substitute into finite sums of pure functions.
Extended arbitrarily to all functions. -/
def substitute : (X → A) →ₗ[K0] B :=
  (exists_substitution ℓ).choose

theorem substitute_blade (f : X → K0) (a : A) :
    substitute ℓ (blade f a) = ℓ f a :=
  (exists_substitution ℓ).choose_spec f a

theorem substitute_sum {V : Submodule K0 (X → K0)}
    {p : X → A} (h : Based V p) (P : Puncture V) :
    ∑ i, ℓ (P.L i).val (p i.val) = substitute ℓ p := by
  simpa only [map_sum, substitute_blade] using congrArg (substitute ℓ) (h.puncture P)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
