module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlatBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Function TensorProduct

section

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private theorem tmul_comm (I : Ideal R) (f : M →ₗ[R] N) (z : I ⊗[R] M) :
    TensorProduct.lid R N (I.subtype.rTensor N (f.lTensor I z)) =
      f (TensorProduct.lid R M (I.subtype.rTensor M z)) := by
  induction z with
  | tmul => simp
  | add _ _ h k => simp [h, k]

/-- Flatness by a principal nilpotent filtration. -/
theorem flat_of_thick {n : ℕ} (t : Module.End R M) (p : M →ₗ[R] N)
    (e : Exact t p) (s : Function.Surjective p)
    (z : t ^ n = 0)
    (k : ∀ i < n, ∀ x, (t ^ i) x = 0 → p x = 0)
    (h : Module.Flat R N) : Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_injective'] at *
  intro I
  rw [injective_iff_map_eq_zero]
  intro x hx
  suffices ∀ i ≤ n, ∃ y, (t ^ i).lTensor I y = x by
    obtain ⟨_, hy⟩ := this n le_rfl
    simpa [z] using hy.symm
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨x, ?_⟩
    rw [pow_zero, Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.id_apply]
  | succ i ih =>
    intro hi
    obtain ⟨y, hy⟩ := ih (by omega)
    have ky : p.lTensor I y = 0 := by
      apply h I
      apply (TensorProduct.lid R N).injective
      rw [tmul_comm, map_zero, map_zero]
      apply k i hi
      rw [← tmul_comm, hy, hx, map_zero]
    obtain ⟨z, hz⟩ := (lTensor_exact I e s y).mp ky
    exact ⟨z, by rw [pow_succ, Module.End.mul_eq_comp, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hz, hy]⟩

end

theorem ring_flat_of_thick {R M N : Type*} [CommRing R] [CommRing M] [CommRing N]
    (f : R →+* M) (p : M →+* N)
    {t : M} {n : ℕ} (ht : IsPowFlat M t n)
    (hp : ∀ x, p x = 0 ↔ t ∣ x)
    (hs : Function.Surjective p)
    (h : (p.comp f).Flat) : f.Flat := by
  let := f.toAlgebra
  let := (p.comp f).toAlgebra
  refine flat_of_thick (n := n) (Algebra.lmul R M t)
    ((⟨p, fun _ => rfl⟩ : M →ₐ[R] N).toLinearMap) ?_ hs ?_ ?_ h
  · intro x
    change p x = 0 ↔ ∃ y, t * y = x
    rw [hp]
    exact exists_congr fun _ => eq_comm
  · rw [← map_pow]
    exact LinearMap.ext fun x => ht.nil x
  · intro i hi x hx
    rw [← map_pow] at hx
    obtain ⟨y, rfl⟩ := (ht (show n-i+i=n by omega) x).mp hx
    exact (hp _).mpr (dvd_mul_of_dvd_left (dvd_pow_self t (by omega)) _)

end OAI.AlgebraicGeometry.FunctionFieldBSD

namespace AlgebraicGeometry.Scheme.Hom.IsHypersurface

variable {X Y S : Scheme.{0}} {i : X ⟶ Y} {s : Y.Raw}

theorem mapOs_zero_iff (hi : i.IsHypersurface s) (x : X) (a) :
    i.mapOs x a = 0 ↔ s (i x) ∣ a := by
  have := hi.closed
  rw [← RingHom.mem_ker, ← i.stalk_ker, hi.stalk, Ideal.mem_span_singleton]

theorem surjective_of_powFlat (hi : i.IsHypersurface s) {n : ℕ}
    (h : ∀ y, IsPowFlat (Y.Os y) (s y) n) : Surjective i := by
  constructor
  intro y
  apply (hi.mem_range_iff _).mpr
  intro u
  apply (u.pow n).ne_zero
  simpa using (h y).nil 1

/-- If a hypersurface in a power-flat thickening is flat over the
base then so is its thickening. -/
theorem flat_of_powFlat (hi : i.IsHypersurface s) {n : ℕ}
    (h : ∀ y, IsPowFlat (Y.Os y) (s y) n) {π : Y ⟶ S} (hf : Flat (i ≫ π)) : Flat π := by
  have := hi.closed
  apply Flat.of_stalkMap
  intro y
  obtain ⟨x, rfl⟩ := (hi.surjective_of_powFlat h).1 y
  refine OAI.AlgebraicGeometry.FunctionFieldBSD.ring_flat_of_thick (π.mapOs (i x)) (i.mapOs x)
    (h _) (hi.mapOs_zero_iff x) (SurjectiveOnStalks.stalkMap_surjective i x) ?_
  rw [← comp_mapOs]
  exact Flat.stalkMap ..

end AlgebraicGeometry.Scheme.Hom.IsHypersurface
