module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Nakayama

/-! # Uniform local p-coordinate generation -/

@[expose] public section

noncomputable section
open Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]

variable (k) in
/-- Finite over any subalgebra containing p-th powers. -/
def PWFinite (p : ℕ) (R : Type*) [CommRing R] [Algebra k R] : Prop :=
  ∀ S : Subalgebra k R, (∀ x : R, x ^ p ∈ S) → Module.Finite S R

variable (k) in
theorem pwFinite_of_fp [Algebra.FiniteType k R] {p : ℕ} (hp : 0 < p) : PWFinite k p R := by
  intro S hS
  have := Algebra.FiniteType.of_restrictScalars_finiteType k S R
  have : Algebra.IsIntegral S R :=
    ⟨fun x => IsIntegral.of_pow hp (isIntegral_algebraMap (x := (⟨_, hS x⟩ : S)))⟩
  exact Algebra.IsIntegral.finite ..

theorem mem_diff_sq [IsDedekindDomain R] (m : Ideal R) (h0 : m ≠ ⊥) (ht : m ≠ ⊤) :
    ∃ t ∈ m, t ∉ m ^ 2 := by
  by_contra! h
  have hh : m * m = m * ⊤ := by
    simp only [Ideal.mul_top]
    exact le_antisymm Ideal.mul_le_right (pow_two m ▸ h)
  exact ht (mul_left_cancel₀ h0 hh)

private theorem power_eq [IsDedekindDomain R] {m q : Ideal R} (hm : m.IsMaximal)
    (hq : q ≤ m) (hn : ¬ q ≤ m ^ 2) (p : ℕ) (hp : ∀ x ∈ m, x ^ p ∈ q) :
    q = m := by
  obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.mpr hq
  by_cases h : J = ⊤
  · simp [h]
  obtain ⟨n, hm', hj⟩ := Ideal.exists_le_maximal J h
  have hmn : m ≤ n := fun x hx =>
    hm'.isPrime.mem_of_pow_mem p (hj (Ideal.mul_le_right (hp x hx)))
  obtain rfl := hm.eq_of_le hm'.ne_top hmn
  rw [pow_two] at hn
  exact False.elim (hn (Ideal.mul_mono_right hj))

theorem PWFinite.cyclic [IsDedekindDomain R] {p : ℕ} (h : PWFinite k p R) (hp : 0 < p)
    (z : R →ₐ[k] k) (S : Subalgebra k R) (hs : ∀ x : R, x ^ p ∈ S)
    {t} (ht : t ∈ S) (hz : t ∈ RingHom.ker z) (hn : t ∉ RingHom.ker z ^ 2) :
    ∃ d, z d = 1 ∧ ∀ x : R, d * x ∈ S := by
  let m := RingHom.ker z
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective z (fun a => ⟨_, z.commutes a⟩)
  let q := m.comap (algebraMap S R)
  have eq : q.map (algebraMap S R) = m := by
    refine power_eq hm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_ p ?_
    · intro e
      have : (⟨_, ht⟩ : S) ∈ q := hz
      exact hn (e (Ideal.mem_map_of_mem _ this))
    · intro x hx
      have : (⟨_, hs x⟩ : S) ∈ q := m.pow_mem_of_mem hx _ hp
      exact Ideal.mem_map_of_mem (algebraMap S R) this
  let N : Submodule S R :=
    { S.toSubmodule with smul_mem' := fun c _ hx => S.mul_mem c.2 hx }
  have le : ⊤ ≤ N ⊔ q • (⊤ : Submodule S R) := by
    rw [Ideal.smul_top_eq_map, eq]
    intro x _
    refine Submodule.mem_sup.mpr ⟨_, S.algebraMap_mem (z x), x - algebraMap k R (z x),
      ?_, add_sub_cancel ..⟩
    change z _ = 0
    simp
  obtain ⟨d, hd, he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (h S hs).fg_top le_rfl le
  refine ⟨d, ?_, fun x => he (Submodule.smul_mem_pointwise_smul x d _ trivial)⟩
  change z ((d : R) - 1) = 0 at hd
  simpa [sub_eq_zero] using hd

end OAI.AlgebraicGeometry.Langlands.CFF
