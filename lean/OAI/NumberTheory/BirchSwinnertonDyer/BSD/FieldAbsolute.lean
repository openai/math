module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteImpl.AbsoluteImpl

/-!
# Places and their absolute values

Includes `v.over i`, the place over `v` induced by an embedding into
`AlgebraicClosure K`, using our chosen prolongation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open NumberField IsDedekindDomain
open scoped LocalNorm PlaceNorm Pointwise

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {L : Type} [Field L] [NumberField L] [Places L]

namespace FPlace

/-- A nonarchimedean absolute value with the specified normalization
comes from a finite place. -/
lemma exists_abs (a : AbsoluteValue K ℝ) (hna : IsNonarchimedean a)
    (p : Nat.Primes) (hp : a (p.val : K) = (p.val : ℝ)⁻¹) :
    ∃ v : FPlace K, v.abs = a := by
  exact AbsoluteImpl.exists_abs a hna p hp
lemma abs_lt_one_iff_mem (v : FPlace K) (x : 𝓞 K) :
    v.abs (x : K) < 1 ↔ x ∈ v.asIdeal :=
  (v.norm_lt_one_iff x).trans (v.toPrime.valuation_lt_one_iff_mem _)

lemma abs_le_one (v : FPlace K) (x : 𝓞 K) : v.abs (x : K) ≤ 1 :=
  (v.norm_le_one_iff x).mpr (v.toPrime.valuation_le_one x)

lemma abs_p (v : FPlace K) : v.abs (v.p.val : K) = (v.p.val : ℝ)⁻¹ := by
  rw [abs_apply, map_natCast,
    ← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap', Padic.norm_p]

lemma absClosure_p (v : FPlace K) :
    v.absClosure (v.p.val : AlgebraicClosure K) = (v.p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap K (AlgebraicClosure K)), absClosure_algebraMap, abs_p]

lemma abs_injective : Function.Injective (abs (K := K)) := by
  intro v w h
  apply asIdeal_injective
  ext x
  rw [← abs_lt_one_iff_mem, ← abs_lt_one_iff_mem, h]

lemma ofLocal_exists (v : FPlace K) (j : L →+* AlgebraicClosure v.Completion) :
    ∃ w : FPlace L, ∀ x, w.abs x = ‖j x‖ := by
  let a := (NormedField.toAbsoluteValue _).comp j.injective
  have hn : IsNonarchimedean a := by
    intro x y
    change ‖j (x + y)‖ ≤ _
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hp : a (v.p.val : L) = (v.p.val : ℝ)⁻¹ := by
    change ‖j _‖ = _
    rw [map_natCast, ← absClosure_p, absClosure_apply, map_natCast]
  obtain ⟨w,h⟩ := exists_abs a hn v.p hp
  exact ⟨w, DFunLike.congr_fun h⟩

def ofLocal (v : FPlace K) (j : L →+* AlgebraicClosure v.Completion) : FPlace L :=
  (v.ofLocal_exists j).choose

lemma abs_ofLocal (v : FPlace K) (j : L →+* AlgebraicClosure v.Completion) (x) :
    (v.ofLocal j).abs x = ‖j x‖ :=
  (v.ofLocal_exists j).choose_spec x

private lemma exists_pullback (v : FPlace K) (i : L →+* K) :
    ∃ w : FPlace L, ∀ x, w.abs x = v.abs (i x) := by
  obtain ⟨w,h⟩ := v.ofLocal_exists
    ((algebraMap _ _).comp ((algebraMap K v.Completion).comp i))
  exact ⟨w,fun x => (h x).trans (norm_algebraMap' (AlgebraicClosure v.Completion)
    (algebraMap K v.Completion (i x)))⟩

lemma abs_algebraMap [Algebra K L] (w : FPlace L) (x : K) :
    w.abs (algebraMap K L x) = (w.below K).abs x := by
  obtain ⟨v,h⟩ := w.exists_pullback (algebraMap K L)
  have hv : v = w.below K := by
    apply asIdeal_injective
    ext y
    rw [← abs_lt_one_iff_mem, h, asIdeal_below, Ideal.mem_under, ← abs_lt_one_iff_mem]
    rfl
  rw [← hv, h]

omit [NumberField K] [Places K] in
lemma abs_smul [Algebra K L] (w : FPlace L) (σ : Gal(L/K)) (x : L) :
    (σ • w).abs x = w.abs (σ.symm x) := by
  obtain ⟨v,h⟩ := w.exists_pullback σ.symm.toAlgHom.toRingHom
  have hv : v = σ • w := by
    apply asIdeal_injective
    ext y
    rw [← abs_lt_one_iff_mem, h, asIdeal_smul, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      ← abs_lt_one_iff_mem]
    rfl
  rw [← hv]
  exact h x

end FPlace

namespace IPlace

def ofLocal (v : IPlace K) (j : L →+* AlgebraicClosure v.Completion) : IPlace L :=
  equivInfinite.symm (InfinitePlace.mk (v.toComplex.toAlgHom.toRingHom.comp j))

lemma abs_ofLocal (v : IPlace K) (j : L →+* AlgebraicClosure v.Completion) (x) :
    (v.ofLocal j).abs x = ‖j x‖ := by
  rw [abs_eq, ofLocal, toInfinite, Equiv.apply_symm_apply]
  rfl

lemma abs_injective : Function.Injective (abs (K := K)) := by
  intro v w h
  rw [← toInfinite_inj]
  ext
  rw [← abs_eq, ← abs_eq, h]

lemma abs_algebraMap [Algebra K L] (w : IPlace L) (x : K) :
    w.abs (algebraMap K L x) = (w.below K).abs x := by
  rw [abs_eq, abs_eq, toInfinite_below]
  rfl

omit [NumberField K] [Places K] in
lemma abs_smul [Algebra K L] (w : IPlace L) (σ : Gal(L/K)) (x : L) :
    (σ • w).abs x = w.abs (σ.symm x) := by
  rw [abs_eq, abs_eq, toInfinite_smul]
  rfl

lemma abs_natCast (v : IPlace K) (n : ℕ) : v.abs (n : K) = n := by
  rw [abs_eq, ← norm_complexEmbedding, map_natCast, Complex.norm_natCast]

lemma abs_ne_finite (v : IPlace K) (w : FPlace K) : v.abs ≠ w.abs := by
  intro h
  have H := w.abs_le_one ((2 : ℕ) : 𝓞 K)
  change w.abs ((2 : ℕ) : K) ≤ 1 at H
  rw [← h, abs_natCast] at H
  norm_num at H

end IPlace

namespace Place

/-- Place induced by an embedding into an algebraic closure of a completion. -/
def ofLocal : (v : Place K) → (L →+* AlgebraicClosure v.Completion) → Place L
  | .finite v, j => .finite (v.ofLocal j)
  | .infinite v, j => .infinite (v.ofLocal j)

lemma abs_ofLocal (v : Place K) (j : L →+* AlgebraicClosure v.Completion) (x) :
    (v.ofLocal j).abs x = ‖j x‖ := by
  cases v with
  | finite v => exact v.abs_ofLocal j x
  | infinite v => exact v.abs_ofLocal j x

lemma abs_injective : Function.Injective (abs (K := K)) := by
  rintro (v | v) (w | w) h
  · exact congrArg finite (FPlace.abs_injective h)
  · exact (w.abs_ne_finite v h.symm).elim
  · exact (v.abs_ne_finite w h).elim
  · exact congrArg infinite (IPlace.abs_injective h)

lemma ext_abs {v w : Place K} (h : ∀ x, v.abs x = w.abs x) : v = w :=
  abs_injective (DFunLike.ext _ _ h)

lemma abs_algebraMap [Algebra K L] (w : Place L) (x : K) :
    w.abs (algebraMap K L x) = (w.below K).abs x := by
  cases w with
  | finite w => exact w.abs_algebraMap x
  | infinite w => exact w.abs_algebraMap x

omit [NumberField K] [Places K] in
lemma abs_smul [Algebra K L] (w : Place L) (σ : Gal(L/K)) (x : L) :
    (σ • w).abs x = w.abs (σ.symm x) := by
  cases w with
  | finite w => exact w.abs_smul σ x
  | infinite w => exact w.abs_smul σ x

end Place

variable [Algebra K L]

namespace Place
variable (v : Place K)

/-- Place induced by an embedding, using the chosen prolongation. -/
def over (i : L →ₐ[K] AlgebraicClosure K) : Place L :=
  v.ofLocal (v.prolong.comp i).toRingHom

lemma abs_over (i : L →ₐ[K] AlgebraicClosure K) (x : L) :
    (v.over i).abs x = v.absClosure (i x) :=
  v.abs_ofLocal _ _

lemma below_over (i : L →ₐ[K] AlgebraicClosure K) :
    (v.over i).below K = v :=
  ext_abs fun x => by rw [← abs_algebraMap, abs_over, AlgHom.commutes, absClosure_algebraMap]

lemma smul_over (i : L →ₐ[K] AlgebraicClosure K) (σ : Gal(L/K)) :
    σ • v.over i = v.over (i.comp σ.symm.toAlgHom) :=
  ext_abs fun x => by rw [abs_smul, abs_over, abs_over]; rfl

end Place

namespace FPlace
variable (v : FPlace K)

/-- Place induced by an embedding, using the chosen prolongation. -/
def over (i : L →ₐ[K] AlgebraicClosure K) : FPlace L :=
  v.ofLocal (v.prolong.comp i).toRingHom

lemma place_over (i : L →ₐ[K] AlgebraicClosure K) :
    (Place.finite v).over i = .finite (v.over i) := rfl

lemma abs_over (i : L →ₐ[K] AlgebraicClosure K) (x : L) :
    (v.over i).abs x = v.absClosure (i x) :=
  v.abs_ofLocal _ _

lemma below_over (i : L →ₐ[K] AlgebraicClosure K) :
    (v.over i).below K = v :=
  Place.finite.inj ((Place.finite v).below_over i)

lemma smul_over (i : L →ₐ[K] AlgebraicClosure K) (σ : Gal(L/K)) :
    σ • v.over i = v.over (i.comp σ.symm.toAlgHom) :=
  Place.finite.inj ((Place.finite v).smul_over i σ)

end FPlace

namespace IPlace
variable (v : IPlace K)

/-- Place induced by an embedding, using the chosen prolongation. -/
def over (i : L →ₐ[K] AlgebraicClosure K) : IPlace L :=
  v.ofLocal (v.prolong.comp i).toRingHom

lemma place_over (i : L →ₐ[K] AlgebraicClosure K) :
    (Place.infinite v).over i = .infinite (v.over i) := rfl

lemma abs_over (i : L →ₐ[K] AlgebraicClosure K) (x : L) :
    (v.over i).abs x = v.absClosure (i x) :=
  v.abs_ofLocal _ _

lemma below_over (i : L →ₐ[K] AlgebraicClosure K) :
    (v.over i).below K = v :=
  Place.infinite.inj ((Place.infinite v).below_over i)

lemma smul_over (i : L →ₐ[K] AlgebraicClosure K) (σ : Gal(L/K)) :
    σ • v.over i = v.over (i.comp σ.symm.toAlgHom) :=
  Place.infinite.inj ((Place.infinite v).smul_over i σ)

end IPlace

variable {M : Type} [Field M] [NumberField M] [Places M] [Algebra K M] [Algebra L M]

namespace Place

omit [NumberField K] [Places K] in
lemma below_smul_of_commutes (w : Place M) (σ : Gal(M/K)) (τ : Gal(L/K))
    (h : ∀ x, σ (algebraMap L M x) = algebraMap L M (τ x)) :
    (σ • w).below L = τ • w.below L := by
  apply ext_abs
  intro x
  obtain ⟨x,rfl⟩ := τ.surjective x
  rw [abs_smul, ← abs_algebraMap, abs_smul, ← h,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, abs_algebraMap]

variable [IsScalarTower K L M] (L)

omit [NumberField K] [Places K] in
lemma below_smul_restrictNormal [Normal K L] (w : Place M) (σ : Gal(M/K)) :
    (σ • w).below L = σ.restrictNormal L • w.below L :=
  w.below_smul_of_commutes σ _ (fun x => (σ.restrictNormal_commutes L x).symm)

lemma below_over_tower (v : Place K) (i : M →ₐ[K] AlgebraicClosure K) :
    (v.over i).below L = v.over (i.comp (IsScalarTower.toAlgHom K L M)) :=
  ext_abs fun x => by rw [abs_over, ← abs_algebraMap, abs_over]; rfl

end Place

namespace FPlace

omit [NumberField K] [Places K] in
lemma below_smul_of_commutes (w : FPlace M) (σ : Gal(M/K)) (τ : Gal(L/K))
    (h : ∀ x, σ (algebraMap L M x) = algebraMap L M (τ x)) :
    (σ • w).below L = τ • w.below L :=
  Place.finite.inj ((Place.finite w).below_smul_of_commutes σ τ h)

variable [IsScalarTower K L M] (L)

omit [NumberField K] [Places K] in
lemma below_smul_restrictNormal [Normal K L] (w : FPlace M) (σ : Gal(M/K)) :
    (σ • w).below L = σ.restrictNormal L • w.below L :=
  w.below_smul_of_commutes σ _ (fun x => (σ.restrictNormal_commutes L x).symm)

lemma below_over_tower (v : FPlace K) (i : M →ₐ[K] AlgebraicClosure K) :
    (v.over i).below L = v.over (i.comp (IsScalarTower.toAlgHom K L M)) :=
  Place.finite.inj ((Place.finite v).below_over_tower L i)

end FPlace

namespace IPlace

omit [NumberField K] [Places K] in
lemma below_smul_of_commutes (w : IPlace M) (σ : Gal(M/K)) (τ : Gal(L/K))
    (h : ∀ x, σ (algebraMap L M x) = algebraMap L M (τ x)) :
    (σ • w).below L = τ • w.below L :=
  Place.infinite.inj ((Place.infinite w).below_smul_of_commutes σ τ h)

variable [IsScalarTower K L M] (L)

omit [NumberField K] [Places K] in
lemma below_smul_restrictNormal [Normal K L] (w : IPlace M) (σ : Gal(M/K)) :
    (σ • w).below L = σ.restrictNormal L • w.below L :=
  w.below_smul_of_commutes σ _ (fun x => (σ.restrictNormal_commutes L x).symm)

lemma below_over_tower (v : IPlace K) (i : M →ₐ[K] AlgebraicClosure K) :
    (v.over i).below L = v.over (i.comp (IsScalarTower.toAlgHom K L M)) :=
  Place.infinite.inj ((Place.infinite v).below_over_tower L i)

end IPlace

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
