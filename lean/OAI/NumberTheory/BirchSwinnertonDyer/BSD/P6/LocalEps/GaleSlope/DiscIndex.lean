module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDistance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Fiber.Fiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-! # An index formula for local discriminants -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
open Common Common.Hodge
open Common.Herbrand WithZero LocalFld Finset
open scoped Classical

variable {p : Nat.Primes}
variable (K L : Base p) [IsGalois ℚ_[p] L]

private theorem seed_jump (g : Gal(L/ℚ_[p])) (hg : g ≠ 1) :
    val L ((seed L : L) - g (seed L)) = exp (-(jump (localLower ℚ_[p] L) g : ℤ)) := by
  let k := jump (localLower ℚ_[p] L) g
  rw [← neg_sub, Valuation.map_neg]
  let y := g (seed L) - (seed L : L)
  let d := pour g.toAlgHom (seed L) - pour (AlgHom.id ℚ_[p] L) (seed L)
  change val L y = exp (-(k : ℤ))
  have h (n : ℕ) : n < k ↔ val L y ≤ exp (-((n+1 : ℕ) : ℤ)) := by
    rw [(isLower_localLower ℚ_[p] L).lt_jump hg, mem_localLower_val]
    refine ⟨fun h' => h' _ (seed L).property, fun hy x hx => le_trans ?_ hy⟩
    rw [val_le_val]
    exact LocalInt.dvd_iff.mp (seed_dvd g.toAlgHom (AlgHom.id ℚ_[p] L) ⟨x,hx⟩)
  apply le_antisymm
  · cases hk : k with
    | zero =>
      rw [Int.ofNat_zero, neg_zero, exp_zero, val_le_one]; exact d.property
    | succ n => exact (h n).mp (hk ▸ Nat.lt_succ_self _)

  · by_contra! hy
    apply lt_irrefl k
    rw [h, Nat.cast_add, Nat.cast_one, neg_add, ← sub_eq_add_neg]
    exact step_Zm0 hy



private theorem disc_vandermonde (i : K →ₐ[ℚ_[p]] L) :
    exp (-(localRam ℚ_[p] L * K.discVal)) =
      ∏ j : K →ₐ[ℚ_[p]] L, ∏ k ∈ ({j}ᶜ : Finset _), val L (j (seed K) - k (seed K)) := by
  let f := IsScalarTower.toAlgHom ℚ_[p] L (PadicAlgCl p)
  have hf : Function.Bijective (fun j : K →ₐ[ℚ_[p]] L => f.comp j) := by
    constructor
    · intro j k h
      exact DFunLike.ext _ _ fun x => f.injective (DFunLike.congr_fun h x)
    · intro j
      obtain ⟨g,hg⟩ := exists_gal_postcomp (f.comp i) j
      exact ⟨(GalAbs.quotient f g).toAlgHom.comp i, DFunLike.ext _ _ fun x =>
        (GalAbs.quotient_apply f g (i x)).trans (hg x)⟩
  obtain ⟨b,hb,hval⟩ := seed_basis K
  let e' := Equiv.ofBijective _ hf
  let e : Fin b.dim ≃ (K →ₐ[ℚ_[p]] L) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_congr e', AlgHom.card, b.finrank])
  let n := Module.finrank ℚ_[p] K
  let d := Algebra.discr ℚ_[p] b.basis
  have hd : algebraMap ℚ_[p] L d = (-1)^(n*(n-1)/2) *
      ∏ j, ∏ k ∈ ({j}ᶜ : Finset _), (e k b.gen - e j b.gen) := by
    apply embedding_injective f
    rw [f.commutes, Algebra.discr_powerBasis_eq_prod'' _ _ _ (e.trans e'),
      prod_prod_Ioi_mul_eq_prod_prod_off_diag]
    simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub]
    rfl
  have hd' : val L (algebraMap ℚ_[p] L d) = exp (-(localRam ℚ_[p] L * K.discVal)) := by
    let u : ℚ_[p]ˣ := Units.mk0 d (Algebra.discr_not_zero_of_basis _ _)
    rw [val_algebraMap, show d = u from rfl, val_eq_exp_neg_ord, ord_padic,
      ← exp_nsmul, nsmul_eq_mul, mul_neg, hval]
    rfl
  rw [← hd', hd, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_prod]
  refine Fintype.prod_equiv e _ _ (fun j => ?_)
  rw [map_prod]
  refine prod_equiv e (by simp) (fun k _ => ?_)
  rw [← hb, ← neg_sub, Valuation.map_neg]

private lemma exp_neg_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    exp (-∑ x ∈ s, f x) = ∏ x ∈ s, exp (-f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, neg_add, exp_add, ih, prod_insert hx]

private theorem disc_pairs (i : K →ₐ[ℚ_[p]] L) :
    localRam ℚ_[p] L * K.discVal =
      ∑ j : K →ₐ[ℚ_[p]] L, ∑ g : Gal(L/ℚ_[p]) with g.toAlgHom.comp j ≠ j,
        (jump (localLower ℚ_[p] L) g : ℤ) := by
  apply neg_injective
  apply exp_injective
  rw [disc_vandermonde K L i, exp_neg_sum]
  refine prod_congr rfl (fun j _ => ?_)
  simp_rw [Fiber.product j]
  rw [prod_fiberwise_eq_prod_filter _ _ (fun g : Gal(L/ℚ_[p]) => g.toAlgHom.comp j), exp_neg_sum]
  refine prod_congr (by simp) (fun g hg => seed_jump _ _ (fun h => ?_))
  apply (mem_filter.mp hg).2
  rw [h]; rfl

/-- Local discriminant as sum weighted by *moved* embeddings. -/
theorem disc_index (i : K →ₐ[ℚ_[p]] L) :
    localRam ℚ_[p] L * K.discVal = ∑ g : Gal(L/ℚ_[p]),
      (jump (localLower ℚ_[p] L) g : ℤ) *
      (Nat.card (K →ₐ[ℚ_[p]] L) -
        (Nat.card {j : K →ₐ[ℚ_[p]] L // g.toAlgHom.comp j = j} : ℤ)) := by
  rw [disc_pairs K L i]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun g _ => ?_)

  rw [← sum_filter, sum_const, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    nsmul_eq_mul, Fintype.card_subtype, mul_comm]
  congr 1
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, add_comm, card_filter_add_card_filter_not, card_univ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
