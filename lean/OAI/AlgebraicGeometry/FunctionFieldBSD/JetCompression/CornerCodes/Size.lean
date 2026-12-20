module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.CornerCodes.Local

/-!
# Dimension and generators of a geometric corner
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Spot

open Coding Module Function

variable {k R S M : Type} [Field k] [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M]
  (s : Spot k R) {m B r : ℕ}

theorem size (b : Basis (Fin r) R M)
    (gen : ∀ a : R, ∃ c y z, a = s.α c + s.x * y + s.t * z)
    [Algebra k S] (σ : R →+* S) (hc : ∀ a, σ (s.α a) = algebraMap k S a)
    (hs : Surjective σ) (he : Exact (s.t ^ B * ·) σ)
    [Module.Finite k S] (hd : finrank k S = m * B) :
    (s.corner B M).Size m B r := by
  let := s.modK M
  let p := s.proj B M
  let q : M →ₗ[k] (Fin r → S) :=
    { toFun := fun v i => σ (b.equivFun v i)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun a v => by
        change (fun i => σ (b.equivFun (s.α a • v) i)) = _
        ext
        rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, hc, ← Algebra.smul_def]; rfl }
  have hq : Surjective q := by
    intro x
    choose y hy using fun i => hs (x i)
    obtain ⟨v,rfl⟩ := b.equivFun.surjective y
    exact ⟨v, funext hy⟩
  have eq : LinearMap.ker p = LinearMap.ker q := by
    ext v
    refine (s.proj_zero B M v).trans ?_
    change _ ↔ (fun i => σ (b.equivFun v i)) = 0
    constructor
    · rintro ⟨w, rfl⟩
      rw [map_smul]
      funext i
      exact (he _).mpr ⟨_,rfl⟩
    · intro h
      choose y hy using fun i => (he (b.equivFun v i)).mp (congrFun h i)
      obtain ⟨w,rfl⟩ := b.equivFun.surjective y
      exact ⟨w, b.equivFun.injective (by rw [map_smul]; exact funext hy)⟩
  let e := (p.quotKerEquivOfSurjective (s.surj_proj B M)).symm.trans <|
    (Submodule.quotEquivOfEq _ _ eq).trans (q.quotKerEquivOfSurjective hq)
  refine ⟨Module.Finite.equiv e.symm, ?_, ?_⟩
  · rw [e.finrank_eq, finrank_pi_fintype]; simp [hd, mul_assoc]
  let j : (Fin r → k) →ₗ[k] M :=
    { toFun := fun c => b.equivFun.symm (fun i => s.α (c i))
      map_add' := fun _ _ => by rw [← map_add]; congr 1; ext; simp
      map_smul' := fun a c => by
        change _ = s.α a • (_ : M)
        rw [← map_smul]
        congr 1
        ext; simp }
  let L := LinearMap.range (s.corner B M).x ⊔ LinearMap.range (s.corner B M).t
  have surj : Surjective (L.mkQ ∘ₗ p ∘ₗ j) := by
    intro v
    obtain ⟨v,rfl⟩ := L.mkQ_surjective v
    obtain ⟨v,rfl⟩ := s.surj_proj B M v
    choose c y z h using fun i => gen (b.equivFun v i)
    obtain ⟨y,rfl⟩ := b.equivFun.surjective y
    obtain ⟨z,rfl⟩ := b.equivFun.surjective z
    have e : v = j c + s.x • y + s.t • z := by
      apply b.equivFun.injective
      rw [map_add, map_add, map_smul, map_smul,
        show b.equivFun (j c) = _ from b.equivFun.apply_symm_apply _]
      exact funext h
    refine ⟨c, ?_⟩
    rw [e, add_assoc, map_add, map_add]
    have : L.mkQ (p (s.x • y + s.t • z)) = 0 := by
      rw [map_add, ← x_proj, ← t_proj]
      exact (Submodule.Quotient.mk_eq_zero L).mpr
        (Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩)
    rw [this, add_zero]; rfl
  simpa using LinearMap.finrank_le_finrank_of_surjective surj

end OAI.AlgebraicGeometry.FunctionFieldBSD.Carrier.Spot
