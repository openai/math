module
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Artin local principal duality

For a finite-dimensional commutative local algebra R over a field
with principal ideals, the R-dual and the field-dual are (noncanonically)
isomorphic, so length is invariant under R-dual.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual

open Module
variable (K : Type*) [Field K] (R : Type*) [CommRing R]
variable [Algebra K R] [FiniteDimensional K R]
variable [IsLocalRing R] [IsPrincipalIdealRing R]


theorem dvd_or_dvd (x y : R) : x ∣ y ∨ y ∣ x := by
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal (Ideal.span {x, y})
  change _ = Ideal.span {z} at hz
  obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp
    (show z ∈ Ideal.span {x, y} by rw [hz]; exact Ideal.mem_span_singleton.mpr dvd_rfl)
  have hx : z ∣ x := Ideal.mem_span_singleton.mp (by rw [← hz]; apply Ideal.subset_span; simp)
  have hy : z ∣ y := Ideal.mem_span_singleton.mp (by rw [← hz]; apply Ideal.subset_span; simp)
  obtain ⟨a, ha⟩ := hx
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel 1 (a*b)) with h|h
  · right
    apply h.dvd_mul_left.mp
    refine ⟨a*c, ?_⟩
    linear_combination ha - a * hbc
  · left
    apply dvd_trans _ hy
    rw [ha]
    have : a ∣ 1 := dvd_trans (dvd_mul_right a b) h.dvd
    simpa using mul_dvd_mul (dvd_refl z) this

theorem Frobenius :
    ∃ t : Dual K R, ∀ x : R, (∀ y, t (x*y) = 0) → x = 0 := by
  have art : IsArtinian R R := isArtinian_of_tower K inferInstance
  obtain ⟨_, ⟨z, hz, rfl⟩, min⟩ := art.has_min
    {I | ∃ x, x ≠ 0 ∧ I = Ideal.span {x}}
    ⟨_, 1, one_ne_zero, rfl⟩
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_ne_zero K hz
  refine ⟨t, fun x hx => ?_⟩
  by_contra h
  have : x ∣ z := by
    rcases dvd_or_dvd R x z with i | i
    · exact i
    apply Ideal.span_singleton_le_span_singleton.mp
    by_contra H
    exact min _ ⟨x, h, rfl⟩ (lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr i) H)
  obtain ⟨y, rfl⟩ := this
  exact ht (hx y)

theorem dual_iso (M : Type*) [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M] :
    Nonempty (Dual R M ≃ₗ[K] Dual K M) := by
  obtain ⟨t, ht⟩ := Frobenius K R
  let e : Dual R M →ₗ[K] Dual K M := {
    toFun f := t.comp (f.restrictScalars K)
    map_add' f g := LinearMap.ext fun x => map_add t (f x) (g x)
    map_smul' a f := LinearMap.ext fun x => map_smul t a (f x) }
  refine ⟨LinearEquiv.ofBijective e ⟨(injective_iff_map_eq_zero e).mpr ?_, ?_⟩⟩
  · intro f h
    ext x
    apply ht
    intro y
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    exact LinearMap.congr_fun h (y • x)
  let s := (t.compRight K).comp (LinearMap.mul K R)
  have surj : Function.Surjective s :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp
    ((injective_iff_map_eq_zero s).mpr fun r h => ht r fun y => LinearMap.congr_fun h y)
  intro g
  have (x : M) : ∃ r, ∀ y, t (r*y) = g (y • x) := by
    let h : R →ₗ[K] K := {
      toFun y := g (y • x)
      map_add' := by simp [add_smul]
      map_smul' := by simp [smul_assoc] }
    obtain ⟨r, hr⟩ := surj h
    exact ⟨r, fun y => LinearMap.congr_fun hr y⟩
  choose f hf using this
  let F : M →ₗ[R] R := {
    toFun := f
    map_add' := fun x z => sub_eq_zero.mp <| ht _ fun y => by
      rw [sub_mul, add_mul, map_sub, map_add, hf, hf, hf, smul_add, map_add, sub_self]
    map_smul' := fun a x => sub_eq_zero.mp <| ht _ fun y => by
      rw [sub_mul, RingHom.id_apply, smul_eq_mul, mul_comm a, mul_assoc, map_sub, hf, hf,
        mul_comm a y, mul_smul, sub_self] }
  exact ⟨F, LinearMap.ext fun x => by change t (f x) = _; simpa using hf x 1⟩

include K in
theorem length_dual (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    length R (Dual R M) = length R M := by
  let := Module.compHom M (algebraMap K R)
  have : IsScalarTower K R M := ⟨fun a b x => by
    rw [Algebra.smul_def a b, mul_smul]
    rfl⟩
  have : Module.Finite K M := Module.Finite.trans R M
  obtain ⟨e⟩ := dual_iso K R M
  have h : length K (Dual R M) = length K M := by
    rw [e.length_eq, length_eq_finrank, length_eq_finrank, Subspace.dual_finrank_eq]
  rw [IsLocalRing.length_restrictScalars K R, IsLocalRing.length_restrictScalars K R M] at h
  refine (ENat.mul_left_strictMono length_pos.ne' ?_).injective h
  refine ne_top_of_le_ne_top (b := length K R) length_ne_top ?_
  rw [IsLocalRing.length_restrictScalars K R R]
  exact ENat.self_le_mul_left _ length_pos.ne'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Dual
