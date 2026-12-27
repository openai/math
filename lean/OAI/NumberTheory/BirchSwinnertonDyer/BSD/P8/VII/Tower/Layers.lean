module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Tower.Projection
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Multiquadratic layers
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

namespace Tower

open BSDSpec.P8.VII NumberField IntermediateField

def layer (S : Set Nat.Primes) : IntermediateField ℚ ℝ :=
  adjoin ℚ ((fun p => Real.sqrt p.val) '' S)

variable (S : Set Nat.Primes)

instance : Algebra.IsAlgebraic ℚ (layer S) := by
  apply isAlgebraic_adjoin
  rintro _ ⟨p,_,rfl⟩
  apply IsAlgebraic.isIntegral
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Real.sq_sqrt (by positivity)]
  exact ((isIntegral_natCast (R := ℤ) _).tower_top (A := ℚ)).isAlgebraic

def radical {p : Nat.Primes} (hp : p ∈ S) : layer S :=
  ⟨Real.sqrt p.val, subset_adjoin _ _ ⟨p,hp,rfl⟩⟩

lemma radical_sq {p : Nat.Primes} (hp : p ∈ S) : (radical S hp)^2 = p.val := by
  apply (layer S).val.injective
  rw [map_pow, map_natCast]
  exact Real.sq_sqrt (by positivity)

lemma fixed {M F : Type} [Field F] [Algebra ℚ F] [Field M] [Algebra ℚ M] [IsAlgClosed M]
    (h : F →+* layer S) (i : F →+* M) (σ : M →+* M)
    (hσ : ∀ p ∈ S, ∀ x : M, x^2 = p.val → σ x = x) (x : F) : σ (i x) = i x := by
  let := h.toAlgebra
  let := i.toAlgebra
  have : Algebra.IsAlgebraic F (layer S) := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let j : layer S →ₐ[F] M := IsAlgClosed.lift
  have hj : σ.toRatAlgHom.comp (j.restrictScalars ℚ) = j.restrictScalars ℚ := by
    apply adjoin_algHom_ext
    rintro _ ⟨p,hp,rfl⟩
    apply hσ p hp (j (radical S hp))
    rw [← map_pow, radical_sq, map_natCast]
  change σ (algebraMap F M x) = algebraMap F M x
  rw [← j.commutes]
  exact DFunLike.congr_fun hj _

lemma galois (K : Type) [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] [Algebra K F] (h : InTower F) :
    IsGalois K F ∧ ∀ g : Gal(F/K), g ^ 2 = 1 := by
  let i : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have fixes (σ : GalAbs K) (x : F) : (σ^2) (i x) = i x :=
    fixed spots h.some i.toRingHom (σ^(2:ℕ)).toRingEquiv.toRingHom
      (fun p _ _ hy => square_fix σ hy) x
  constructor
  · have : IsGalois K i.fieldRange := by
      rw [← InfiniteGalois.normal_iff_isGalois]
      have sq (σ : GalAbs K) : σ^2 ∈ i.fieldRange.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        rintro _ ⟨x,rfl⟩
        exact fixes σ x
      constructor
      intro σ hσ τ
      rw [show τ*σ*τ⁻¹ = (τ*σ)^2 * σ⁻¹ * (τ⁻¹)^2 by rw [pow_two]; group]
      exact mul_mem (mul_mem (sq _) (inv_mem hσ)) (sq _)
    exact IsGalois.of_algEquiv i.equivFieldRange.symm
  intro g
  obtain ⟨σ,hσ⟩ := exists_gal_postcomp i (i.comp g.toAlgHom)
  have e x : σ (i x) = i (g x) := hσ x
  apply AlgEquiv.ext
  intro x
  refine i.injective ?_
  change i (g (g x)) = _
  rw [← e, ← e]
  exact fixes σ x

lemma totally {F : Type} [Field F] [NumberField F] (h : InTower F) : IsTotallyReal F where
  isReal w := by
    let i : F →+* ℂ := Complex.ofRealHom.comp (tower.val.toRingHom.comp h.some)
    have := (galois ℚ h).1
    obtain ⟨σ,hσ⟩ := exists_gal_precomp i.toRatAlgHom w.embedding.toRatAlgHom
    rw [InfinitePlace.isReal_iff]
    apply RingHom.ext
    intro x
    change star (w.embedding x) = _
    rw [← show i (σ x) = w.embedding x from hσ x]
    exact Complex.conj_ofReal _

lemma split {F : Type} [Field F] [NumberField F] (h : InTower F)
    (K : Type) [Field K] [CharZero K] (hs : ∀ p ∈ spots, IsSquare (p.val : K)) :
    Nonempty (F →+* K) := by
  let i : F →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  let j := algebraMap K (AlgebraicClosure K)
  have r (x : F) : i x ∈ j.fieldRange := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    apply fixed spots h.some i.toRingHom σ.toRingEquiv.toRingHom
    intro p hp y hy
    obtain ⟨a,ha⟩ := hs p hp
    have e : y^2 = (j a)^2 := by rw [hy, ← map_pow, sq, ← ha, map_natCast]
    change σ y = y
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl
    · exact σ.commutes a
    · rw [map_neg, σ.commutes]
  exact ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp (i.toRingHom.codRestrict j.fieldRange r)⟩

section
open scoped LocalNorm
variable (p : Nat.Primes)

local instance prime_fact : Fact p.val.Prime := ⟨p.prop⟩

lemma inertia_fixes {F : Type} [Field F] [Algebra ℚ F] (h : F →+* layer S)
    (hp : p ∉ S) (h2 : p.val ≠ 2) (i : F →+* Bar p.val)
    (σ : GalAbs ℚ_[p.val]) (hσ : σ ∈ localInertia ℚ_[p.val])
    (z : F) : σ (i z) = i z := by
  have norm (q : ℕ) (hq : q.Prime) (hne : p.val ≠ q) :
      ‖(q : Bar p.val)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] (Bar p.val)), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff, Nat.coprime_primes p.prop hq]
    exact hne
  apply fixed S h i σ.toRingEquiv.toRingHom
  intro q hq x hx
  rcases square_alt σ hx with e | e
  · exact e
  have nx : ‖x‖ = 1 := by
    have : ‖x‖^2 = 1 := by
      rw [← norm_pow,hx]
      exact norm _ q.prop (fun a => hp ((Subtype.ext a : p = q).symm ▸ hq))
    nlinarith [norm_nonneg x]
  have lt := hσ x nx.le
  have n2 : ‖(2 : Bar p.val)‖ = 1 := by simpa using norm _ Nat.prime_two h2
  rw [e, show -x-x = -(2*x) by ring, norm_neg, norm_mul, n2, nx, mul_one] at lt
  exact (lt_irrefl _ lt).elim

lemma not_square (hp : p ∉ S) (h2 : p.val ≠ 2) :
    ¬ IsSquare (p.val : layer S) := by
  rintro ⟨x,hx⟩
  let i : layer S →ₐ[ℚ] Bar p.val := IsAlgClosed.lift
  obtain ⟨y,hy⟩ := exists_norm_eq_of_inertia_fixed (i x)
    (fun σ hσ => inertia_fixes S p (RingHom.id _) hp h2 i.toRingHom σ hσ x)
  have gt : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have he : ‖y‖^2 = (p.val : ℝ)^(-1 : ℤ) := by
    rw [← hy, ← norm_pow, sq, ← map_mul, ← hx, map_natCast,
      ← map_natCast (algebraMap ℚ_[p.val] (Bar p.val)), norm_algebraMap',
      Padic.norm_p, zpow_neg_one]
  have ne : y ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by decide)] at he
    have : 0 < (p.val : ℝ)^(-1 : ℤ) := zpow_pos (by linarith) _
    linarith
  rw [Padic.norm_eq_zpow_neg_valuation ne, ← zpow_natCast, ← zpow_mul] at he
  have := (zpow_right_strictMono₀ gt).injective he
  omega

end

open Polynomial in
lemma finrank_hop {K L : Type} [Field K] [Field L] [Algebra K L]
    (s : Set L) (n : ℕ) (x : L) (hx : x^2 = n) (h : ¬ IsSquare (n : adjoin K s)) :
    Module.finrank K (adjoin K (insert x s)) = Module.finrank K (adjoin K s) * 2 := by
  let M := adjoin K s
  let f := X^2 - C (n : M)
  have hi : Irreducible f := by
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    exact fun b hb => h ⟨b,by rw [← sq,hb]⟩
  have he : aeval x f = 0 := by simp [f,hx]
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hr : Module.finrank M M⟮x⟯ = 2 := by
    rw [adjoin.finrank ⟨_,hm,he⟩, ← minpoly.eq_of_irreducible_of_monic hi he hm]
    exact natDegree_X_pow_sub_C
  rw [← Set.union_singleton, ← adjoin_adjoin_left, ← hr]
  exact (Module.finrank_mul_finrank K M M⟮x⟯).symm

def size {K L : Type} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) : ℕ :=
  Module.finrank K F

lemma size_bot {K L : Type} [Field K] [Field L] [Algebra K L] :
    size (⊥ : IntermediateField K L) = 1 := by simp [size]

lemma ne_two (p : Nat.Primes) (hp : p ∈ spots) : p.val ≠ 2 := by
  have := hp.1
  omega

lemma size_layer (s : Finset Nat.Primes) (hs : (s : Set Nat.Primes) ⊆ spots) :
    size (layer s) = 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp [layer,size_bot]
  | @insert p s hp ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    rw [Finset.card_insert_of_notMem hp, pow_succ, ← ih hs.2]
    unfold layer
    rw [Finset.coe_insert, Set.image_insert_eq]
    exact finrank_hop _ p.val _ (Real.sq_sqrt (by positivity))
      (not_square (s : Set Nat.Primes) p hp (ne_two _ hs.1))

lemma size_rat (F : IntermediateField ℚ ℝ) : Module.finrank ℚ F = size F := by
  unfold size
  congr

lemma hop (s : Finset Nat.Primes) (hs : (s : Set Nat.Primes) ⊆ spots) :
    NumberField (layer s) ∧ InTower (layer s) ∧ Module.finrank ℚ (layer s) = 2 ^ s.card := by
  have eq := (size_rat _).trans (size_layer s hs)
  have : FiniteDimensional ℚ (layer s) :=
    .of_finrank_pos (by rw [eq]; positivity)
  have le : layer s ≤ tower := adjoin.mono _ _ _ (Set.image_mono hs)
  exact ⟨⟨⟩, ⟨(inclusion le).toRingHom⟩, eq⟩

theorem narrative : Story where
  density := density
  first := first
  galois := galois ℚ
  layers m := by
    obtain ⟨s,hs,rfl⟩ := (density.infinite (by norm_num)).exists_subset_card_eq m
    exact ⟨_, inferInstance, (hop s hs).1, (hop s hs).2⟩
  demo := by
    let p : Nat.Primes := ⟨41, by decide⟩
    have hp : p ∈ spots := (first p (by decide)).mpr (Or.inl rfl)
    obtain ⟨n,h,e⟩ := hop {p} (by simpa)
    refine ⟨_, inferInstance, n,h, by simpa using e, ?_⟩
    have hm : p ∈ (({p} : Finset Nat.Primes) : Set Nat.Primes) := by simp
    exact ⟨radical _ hm, by simpa [p] using radical_sq _ hm⟩

lemma unram {F : Type} [Field F] [NumberField F] [Places F] [Algebra ℚ F]
    (h : InTower F) (p : Nat.Primes) (hp : p ∉ spots) (h2 : p.val ≠ 2)
    (w : FPlace F) (hw : w.below ℚ = ratPlace p) : w.ramificationIdx ℚ = 1 := by
  let v := ratPlace p
  obtain ⟨i,rfl⟩ := v.exists_over hw
  apply (v.inertia_le_fixingSubgroup_iff i).mp
  rintro _ ⟨σ,hσ,rfl⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨x,rfl⟩
  apply v.prolong.injective
  refine (v.loc_apply σ (i x)).trans ?_
  exact inertia_fixes spots p h.some hp h2 (v.prolong.comp i).toRingHom σ hσ x

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
