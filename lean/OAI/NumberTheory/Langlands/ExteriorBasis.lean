module

public import OAI.NumberTheory.Langlands.ExteriorMap
public import OAI.NumberTheory.Langlands.ExteriorRank
public import Mathlib.LinearAlgebra.Determinant
import OAI.NumberTheory.Langlands.HasRank.Spanning

/-!
# Top power in a basis
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Exterior

open exteriorPower Function Module

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {m n : ℕ}

variable (b : Basis (Fin n) R M)

lemma bijective_det :
    Bijective (alternatingMapLinearEquiv b.det) := by
  have hM : HasRank R M n := by simpa using HasRank.of_basis b
  have h : Surjective (alternatingMapLinearEquiv b.det) := fun r =>
    ⟨r • ιMulti R n b, by simp [Basis.det_self]⟩
  exact ⟨hM.det.injective_of_surjective (HasRank.self _) h, h⟩

/-- Volume form in a basis. -/
def volume : ⋀[R]^n M ≃ₗ[R] R :=
  LinearEquiv.ofBijective _ (bijective_det b)

@[simp]
lemma volume_ιMulti (v : Fin n → M) :
    volume b (ιMulti R n v) = b.det v :=
  alternatingMapLinearEquiv_apply_ιMulti ..

lemma volume_symm (r : R) :
    (volume b).symm r = r • ιMulti R n b := by
  apply (volume b).injective
  simp [Basis.det_self]

lemma volume_repr (x : ⋀[R]^n M) :
    volume b x • ιMulti R n b = x := by
  rw [← volume_symm, LinearEquiv.symm_apply_apply]

lemma det_smul (v : Fin n → M) :
    b.det v • ιMulti R n b = ιMulti R n v := by
  rw [← volume_ιMulti, volume_repr]
include b in
lemma map_eq_det_smul (f : M →ₗ[R] M) (x : ⋀[R]^n M) :
    map n f x = f.det • x := by
  induction x using induction with
  | zero => simp
  | add _ _ hx hy => rw [map_add, smul_add, hx, hy]
  | smul _ _ hx => rw [map_smul, hx, smul_comm]
  | pure v =>
    apply (volume b).injective
    rw [map_ιMulti, volume_ιMulti, map_smul, volume_ιMulti, smul_eq_mul]
    exact b.det_comp f v

lemma volume_map {S : Type} [CommRing S] {σ : R →+* S} {N : Type}
    [AddCommGroup N] [Module S N] (c : Basis (Fin n) S N) (f : M →ₛₗ[σ] N) (x : ⋀[R]^n M) :
    volume c (map n f x) = σ (volume b x) * c.det (f ∘ b) := by
  nth_rw 1 [← volume_repr b x]
  rw [map_smulₛₗ, map_ιMulti, map_smul, volume_ιMulti, smul_eq_mul]

end OAI.NumberTheory.Langlands.Exterior
end
end

/-!
# Basis criterion by top wedge
-/

public section
namespace OAI.NumberTheory.Langlands.HasRank

open exteriorPower Function Module

variable {R M N P : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {m n : ℕ}

lemma basis_of_volume (h : HasRank R M n) (f : M [⋀^Fin n]→ₗ[R] R)
    {v : Fin n → M} (hv : f v = 1) :
    ∃ b : Basis (Fin n) R M, ⇑b = v := by
  let g := LinearMap.pi (f.toMultilinearMap.toLinearMap v)
  let c := Pi.basisFun R (Fin n)
  have e (i : Fin n) : g (v i) = c i := by
    rw [Pi.basisFun_apply]
    funext j
    change f (update v j (v i)) = _
    by_cases hj : j = i
    · subst j; simp [hv]
    · rw [Pi.single_eq_of_ne hj]
      exact f.map_eq_zero_of_eq _ (by rw [update_self, update_of_ne (Ne.symm hj)]) hj
  have sur : Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← c.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨_, e i⟩
  have hc : HasRank R (Fin n → R) n := by simpa using of_basis c
  let l := LinearEquiv.ofBijective g ⟨h.injective_of_surjective hc sur,sur⟩
  refine ⟨c.map l.symm, funext fun i => ?_⟩
  rw [Basis.map_apply, LinearEquiv.symm_apply_eq]
  exact (e i).symm
lemma basis_iff_top (h : HasRank R M n) (v : Fin n → M) :
    (∃ b : Basis (Fin n) R M, ⇑b = v) ↔ ∀ x, ∃ r : R, r • ιMulti R n v = x := by
  constructor
  · rintro ⟨b,rfl⟩ x
    exact ⟨_,Exterior.volume_repr b x⟩
  intro sur
  let f := LinearMap.toSpanSingleton R _ (ιMulti R n v)
  have inj : Injective f := (self R).injective_of_surjective h.det sur
  let l := LinearEquiv.ofBijective f ⟨inj,sur⟩
  apply h.basis_of_volume (l.symm.toLinearMap.compAlternatingMap (ιMulti R n))
  apply l.injective
  change l (l.symm (ιMulti R n v)) = (1:R) • ιMulti R n v
  rw [LinearEquiv.apply_symm_apply, one_smul]

lemma span_iff_top (h : HasRank R M n) (v : Fin n → M) :
    Submodule.span R (Set.range v) = ⊤ ↔ ∀ x, ∃ r : R, r • ιMulti R n v = x := by
  rw [← h.basis_iff_top]
  constructor
  · intro hv
    obtain ⟨b,e⟩ := basis_of_spanning (by simpa) hv
    exact ⟨b,funext e⟩
  · rintro ⟨b,rfl⟩
    exact b.span_eq

end OAI.NumberTheory.Langlands.HasRank
end
