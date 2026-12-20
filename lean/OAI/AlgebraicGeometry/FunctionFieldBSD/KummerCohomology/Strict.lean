module

public import OAI.NumberTheory.Transcendence.Deep.ATower.Pi
public import OAI.NumberTheory.Transcendence.Deep.ATower.Finite

/-!
# Passing strictness to an extension

Formal algebra behind Kummer limits. The tower of μ-cohomology is an
extension of a Tate tower by the mod-ℓ^n quotients of a fixed group. This
implies strictness (reduction modulo ℓ^n of the limit injects at level n)
without a priori finiteness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ATower

open OAI.NumberTheory.Transcendence Function

variable {ℓ : ℕ} [Fact ℓ.Prime] {A B : ATower ℓ} {M : Type*} [AddCommGroup M]

omit [AddCommGroup M] in
lemma Hom.lim_surjective_of_dense (f : A.Hom B)
    (hf : ∀ n, Surjective (f.f n)) (c : M → A.Lim)
    (hex : ∀ n, Exact (fun z => c z n) (f.f n)) : Surjective f.lim := by
  intro x
  refine f.exists_lim_of_kerSurj ?_ x (fun n => hf n _)
  intro n y hy
  obtain ⟨z,rfl⟩ := (hex n y).mp hy
  exact ⟨_, (hex _ _).mpr ⟨z,rfl⟩, (c z).compat _⟩

lemma Strict.extension (hB : B.Strict) (f : A.Hom B)
    (hf : ∀ n, Surjective (f.f n)) (c : M →+ A.Lim)
    (hex : ∀ n, Exact (fun z => c z n) (f.f n))
    (hk : ∀ n z, c z n = 0 → ∃ w, ℓ^n • w = z) :
    A.Strict := by
  intro m x hx
  obtain ⟨b,hb⟩ := hB m (f.lim x) (by rw [Hom.lim_apply, hx, map_zero])
  obtain ⟨y,rfl⟩ := f.lim_surjective_of_dense hf c hex b
  let u := x - ℓ^m • y
  have hu : f.lim u = 0 := by rw [map_sub, map_nsmul, hb, sub_self]
  obtain ⟨v,hv⟩ := Lim.exists_of_surj (B := A)
    (fun n a => ∃ z, c z n = a ∧ ℓ^m • c z (m+n) = u (m+n)) (by
      exact ⟨_, 0, rfl, by rw [add_zero, A.kill, Lim.sub_apply, Lim.nsmul_apply, A.kill, hx, sub_self]⟩)
    (by
      rintro n _ ⟨z,rfl,hz⟩
      obtain ⟨w,hw⟩ := (hex (m+(n+1)) (u _)).mp
        (by rw [← Hom.lim_apply, hu]; rfl)
      beta_reduce at hw
      have h := congrArg (A.map (Nat.add_le_add_left (Nat.le_succ n) m)) hw
      rw [(c w).compat, u.compat] at h
      obtain ⟨t,ht⟩ := hk (m+n) (w - ℓ^m • z) (by
        rw [map_sub, map_nsmul, Lim.sub_apply, Lim.nsmul_apply, hz, h, sub_self])
      refine ⟨_, ⟨ℓ^n • t + z,rfl, ?_⟩, ?_⟩
      · rw [← Lim.nsmul_apply, ← map_nsmul, smul_add, ← mul_smul, ← pow_add, ht,
          sub_add_cancel, hw]
      · rw [Lim.compat, map_add, map_nsmul, Lim.add_apply, Lim.nsmul_apply, A.kill, zero_add])
  have hv' : ℓ^m • v = u := Lim.ext fun n => by
    obtain ⟨z,hz,ez⟩ := hv n
    have h := congrArg (A.map (Nat.le_add_left n m)) ez
    rwa [map_nsmul, Lim.compat, hz, Lim.compat] at h
  exact ⟨v + y, by rw [smul_add, hv', sub_add_cancel]⟩

open IsLocalRing

lemma Strict.mem_of_dense (h : A.Strict) [Module.Finite ℤ_[ℓ] A.Lim]
    (S : Submodule ℤ_[ℓ] A.Lim) (x : A.Lim)
    (hx : ∀ n, ∃ y ∈ S, y n = x n) : x ∈ S := by
  have := adic_finite ℓ (A.Lim ⧸ S)
  rw [← Submodule.Quotient.mk_eq_zero]
  change S.mkQ x = 0
  apply IsHausdorff.haus' (I := maximalIdeal ℤ_[ℓ])
  intro n
  obtain ⟨y,hy,e⟩ := hx n
  obtain ⟨z,ez⟩ := h n (x - y) (by rw [Lim.sub_apply, e, sub_self])
  rw [adic_rel]
  exact ⟨S.mkQ z, by rw [← map_nsmul, ez, map_sub, Submodule.mkQ_apply S y,
    (Submodule.Quotient.mk_eq_zero _).mpr hy]⟩

end OAI.NumberTheory.Transcendence.Deep.ATower
