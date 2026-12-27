module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# A primitive integer of a local base

Existence of an element generating integrally; its powers give
an integral basis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


open scoped LocalIntAlgebra
open IsLocalRing

variable (K : Base p)

private lemma liftResidue (a : LocalRes K) :
    ∃ θ : LocalInt K, residue _ θ = a ∧
      Ideal.span {θ - θ ^ Nat.card (LocalRes K)} = maximalIdeal (LocalInt K) := by
  obtain ⟨x,hx⟩ := residue_surjective a
  obtain ⟨π,hπ⟩ := LocalFld.exists_uniformizer K
  rw [← LocalFld.span_eq_maximalIdeal] at hπ
  have hπ' : residue _ π = 0 := by
    rw [residue_eq_zero_iff, ← hπ, Ideal.mem_span_singleton]
  let := Fintype.ofFinite (LocalRes K)
  rw [Nat.card_eq_fintype_card]
  let q := Fintype.card (LocalRes K)
  let θ := x^q + π
  have hθ : residue _ θ = a := by
    rw [map_add, map_pow, hx, hπ', add_zero, FiniteField.pow_card]
  refine ⟨θ,hθ,?_⟩
  let y := ∑ i ∈ Finset.range q, θ^i * x^(q-1-i)
  have hy : residue _ y = 0 := by
    simp only [y, map_sum, map_mul, map_pow, hθ, hx]
    rw [geom_sum₂_self, Nat.cast_card_eq_zero, zero_mul]
  obtain ⟨z,hz⟩ : π ∣ θ-x := by
    rw [← Ideal.mem_span_singleton, hπ, ← residue_eq_zero_iff, map_sub, hθ, hx, sub_self]
  have hu : IsUnit (1 - y*z) := by
    rw [← isUnit_map_iff (residue _), map_sub, map_one, map_mul, hy, zero_mul, sub_zero]
    exact isUnit_one
  have h : θ - θ^q = π * (1-y*z) := by
    have ha : y * (π*z) = θ^q-x^q := by rw [← hz, geom_sum₂_mul]
    have hb : θ = x^q + π := rfl
    linear_combination ha + hb
  rw [h, Ideal.span_singleton_mul_right_unit hu, hπ]

lemma monogenic :
    ∃ θ : LocalInt K, Algebra.adjoin (LocalInt ℚ_[p]) {θ} = ⊤ := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := (LocalRes K)ˣ)
  obtain ⟨θ,hθ,hπ⟩ := liftResidue K a
  let S := Algebra.adjoin (LocalInt ℚ_[p]) {θ}
  have ht : θ ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  let π := θ - θ ^ Nat.card (LocalRes K)
  change Ideal.span {π} = _ at hπ
  have hp : π ∈ S := S.sub_mem ht (S.pow_mem ht _)
  have hstep (x : LocalInt K) : ∃ y ∈ S, π ∣ x-y := by
    simp only [← Ideal.mem_span_singleton, hπ, ← residue_eq_zero_iff, map_sub, sub_eq_zero]
    by_cases hz : residue _ x = 0
    · exact ⟨0, S.zero_mem, hz.trans (map_zero _).symm⟩
    · obtain ⟨n,hn⟩ := ha (Units.mk0 _ hz)
      change a^n = _ at hn
      exact ⟨θ^n,S.pow_mem ht _,by rw [map_pow, hθ, ← Units.val_pow_eq_pow_val, hn]; rfl⟩
  have hall (x : LocalInt K) (n : ℕ) : ∃ y ∈ S, π^n ∣ x-y := by
    induction n generalizing x with
    | zero => exact ⟨0,S.zero_mem,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,w,hw⟩ := hstep x
      obtain ⟨b,hb,hh⟩ := ih w
      refine ⟨z+π*b,S.add_mem hz (S.mul_mem hp hb),?_⟩
      rw [← sub_sub, hw, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hh
  refine ⟨θ, top_unique ?_⟩
  change ⊤ ≤ S.toSubmodule
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _)
  rw [Ideal.smul_top_eq_map, LocalFld.map_maximalIdeal, ← hπ, Ideal.span_singleton_pow]
  intro x _
  obtain ⟨y,hy,h⟩ := hall x (localRam ℚ_[p] K)
  exact Submodule.mem_sup.mpr ⟨y,hy,x-y,Ideal.mem_span_singleton.mpr h,add_sub_cancel ..⟩

open Polynomial

@[no_expose] def seed : LocalInt K :=
  (monogenic K).choose

theorem seed_top : Algebra.adjoin (LocalInt ℚ_[p]) {seed K} = ⊤ :=
  (monogenic K).choose_spec

theorem seed_poly (x : LocalInt K) :
    ∃ f : (LocalInt ℚ_[p])[X], aeval (seed K) f = x :=
  by
    change x ∈ (aeval (R := LocalInt ℚ_[p]) (seed K)).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval, seed_top]; trivial

theorem seed_basis : ∃ b : PowerBasis ℚ_[p] K, b.gen = seed K ∧
    K.discVal = Padic.valuation (Algebra.discr ℚ_[p] b.basis) := by
  let c := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite _ _) (seed_top K)
  obtain ⟨d,hd,h⟩ := K.integralBasis_extends c.basis
  have he : c.gen = seed K := PowerBasis.ofAdjoinEqTop'_gen ..
  exact ⟨⟨_,c.dim,d,fun i => by rw [hd, c.basis_eq_pow, he]; rfl⟩,rfl,K.discVal_eq d h⟩

variable {K} {L : Base p}

theorem seed_inj :
    Function.Injective (fun i : K →ₐ[ℚ_[p]] L => i (seed K)) := by
  obtain ⟨b,hb,_⟩ := seed_basis K
  rw [← hb]
  exact fun _ _ h => b.algHom_ext h

def pour (i : K →ₐ[ℚ_[p]] L) : LocalInt K →ₐ[LocalInt ℚ_[p]] LocalInt L where
  __ := LocalInt.map i.toRingHom (norm_algHom i)
  commutes' x := Subtype.ext (i.commutes x)

theorem seed_dvd (i j : K →ₐ[ℚ_[p]] L) (x : LocalInt K) :
    pour i (seed K) - pour j (seed K) ∣ pour i x - pour j x := by
  obtain ⟨f,rfl⟩ := seed_poly K x
  rw [← aeval_algHom_apply, ← aeval_algHom_apply, ← eval_map_algebraMap, ← eval_map_algebraMap]
  exact sub_dvd_eval_sub ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
