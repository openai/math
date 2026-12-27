module
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Algebra.Polynomial.Basis

/-!
# Tsen's theorem in multilinear form
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen

open Fintype (card)
open Module

/-- A multilinear-map zero property, on finite-dimensional "windows" even
in possibly infinite-dimensional spaces. -/
def Window (k : Type) [Field k] (D : Type) (bound : ℕ) : Prop :=
  ∀ ⦃V W : Type⦄ [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {I J : Type} [Fintype I] [Fintype J]
    (f : MultilinearMap k (fun _ : D => V) W) (v : I → V) (w : J → W)
    (_ : LinearIndependent k v)
    (_ : ∀ a : D → I, ∃ c : J → k, f (v ∘ a) = ∑ j, c j • w j)
    (_ : card J * bound < card I),
      ∃ x, x ≠ 0 ∧ f (fun _ => x) = 0

/-! ## Algebraically closed fields -/

section

variable {k I J : Type} [Field k] [IsAlgClosed k] [Fintype I] [Fintype J]

open MvPolynomial

lemma common_zero (p : J → MvPolynomial I k)
    (hp : ∀ j, aeval (0 : I → k) (p j) = 0)
    (less : card J < card I) :
    ∃ x : I → k, x ≠ 0 ∧ ∀ j, aeval x (p j) = 0 := by
  by_contra! bad
  have iff (x : I → k) : (∀ j, aeval x (p j) = 0) ↔ x = 0 := by
    by_cases h : x = 0
    · exact iff_of_true (h ▸ hp) h
    · obtain ⟨j, hj⟩ := bad x h
      exact iff_of_false (fun H => hj (H j)) h
  suffices ringKrullDim (MvPolynomial I k) ≤ card J by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ENat.card_eq_coe_fintype_card] at this
    have h := (le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial).trans this
    exact less.not_ge (by exact_mod_cast h)
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro m hm
  obtain ⟨x, hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
  let q (j : J) := aeval (fun i => X i - C (x i)) (p j)
  let s := Set.range q
  have hz : zeroLocus k (Ideal.span s) = {x} := by
    rw [zeroLocus_span]
    ext y
    have val (j : J) : aeval y (q j) = aeval (y - x) (p j) := by
      unfold q
      rw [← AlgHom.comp_apply, comp_aeval]
      congr
      ext
      simp
    simp only [_root_.Set.mem_ofPred_eq, s, Set.forall_mem_range, val, Set.mem_singleton_iff]
    exact (iff (y-x)).trans sub_eq_zero
  rw [← hz, vanishingIdeal_zeroLocus_eq_radical] at hx
  have hm' : m ∈ (Ideal.span s).minimalPrimes := by
    refine ⟨⟨hm.isPrime, hx ▸ Ideal.le_radical⟩, ?_⟩
    rintro _ ⟨h, hle⟩ -
    exact hx ▸ h.radical_le_iff.mpr hle
  have h := _root_.Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range q) hm'
  have h' : (Set.range q).ncard ≤ card J := by
    classical
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_range_le _
  have : m.height ≤ card J := h.trans (by exact_mod_cast h')
  exact_mod_cast this

end

lemma window_algClosed (k D : Type) [Field k] [IsAlgClosed k]
    [Fintype D] [Nonempty D] : Window k D 1 := by
  classical
  intro V W _ _ _ _ I J _ _ f v w ind coeff less
  choose c hc using coeff
  let p (j : J) : MvPolynomial I k :=
    ∑ a : D → I, (∏ d, MvPolynomial.X (a d)) * MvPolynomial.C (c a j)
  obtain ⟨x, hx, h⟩ := common_zero p (by simp [p]) (by simpa using less)
  refine ⟨∑ i, x i • v i, ?_, ?_⟩
  · exact fun eq => hx (funext (Fintype.linearIndependent_iff.mp ind _ eq))
  rw [f.map_sum (fun _ i => x i • v i)]
  simp_rw [MultilinearMap.map_smul_univ]
  simp only [Function.comp_def] at hc
  simp_rw [hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_smul]
  have H : ∑ a : D → I, (∏ d, x (a d)) * c a j = 0 := by
    simpa [p] using h j
  rw [H, zero_smul]

/-! ## Extension step

Take a finite set of coefficients S in K. Look for finite families
p, q of field elements so that:
* p is independent,
* q spans S times d-fold products from p,
* the q-family is not too big compared to p.

This lets us transfer the zero property from k to K. -/

variable {k K D : Type} [Field k] [Field K] [Algebra k K] [Fintype D] {n m : ℕ}

lemma window_extension (base : Window k D n)
    (scale : ∀ i j : ℕ, j * m < i → ∀ S : Finset K,
      ∃ (s t : ℕ) (p : Fin s → K) (q : Fin t → K),
        LinearIndependent k p ∧ j * t * n < i * s ∧
        ∀ x ∈ S, ∀ a : D → Fin s, ∃ z : Fin t → k,
          (∏ d, p (a d)) * x = ∑ b, z b • q b) :
    Window K D m := by
  classical
  intro V W _ _ _ _ I J _ _ f v w ind coeff less
  choose c hc using coeff
  let S := Finset.univ.image (fun u : (D → I) × J => c u.1 u.2)
  obtain ⟨s, t, p, q, hp, lt, hpq⟩ := scale _ _ less S
  let := Module.compHom V (algebraMap k K)
  let := Module.compHom W (algebraMap k K)
  have : IsScalarTower k K V := ⟨by simp [Algebra.smul_def, mul_smul]; intros; rfl⟩
  have : IsScalarTower k K W := ⟨by simp [Algebra.smul_def, mul_smul]; intros; rfl⟩
  apply base (f.restrictScalars k)
    (fun u : I × Fin s => p u.2 • v u.1) (fun u : J × Fin t => q u.2 • w u.1)
  · rw [Fintype.linearIndependent_iff] at ind hp ⊢
    intro g hg
    rw [Fintype.sum_prod_type] at hg
    simp_rw [← smul_assoc, ← Finset.sum_smul] at hg
    rintro ⟨i, a⟩
    exact hp _ (ind _ hg i) a
  · intro a
    let u := Prod.fst ∘ a
    let z := Prod.snd ∘ a
    have mem (j : J) : c u j ∈ S := Finset.mem_image.mpr ⟨(u, j), Finset.mem_univ _, rfl⟩
    choose g hg using fun j => hpq _ (mem j) z
    refine ⟨fun a => g a.1 a.2, ?_⟩
    change f (fun d => p (z d) • (v ∘ u) d) = _
    rw [f.map_smul_univ, hc, Finset.smul_sum, Fintype.sum_prod_type]
    simp_rw [smul_smul, hg, Finset.sum_smul, smul_assoc]
  · simpa using lt

/-! ### Algebraic extensions

Take a basis for a finite extension containing S; can use p = q. -/

open IntermediateField

lemma window_algebraic (base : Window k D n) [Algebra.IsAlgebraic k K] :
    Window K D n := by
  apply window_extension base
  intro i j less S
  let E := adjoin k (S : Set K)
  have : FiniteDimensional k E :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let b := finBasis k E
  let p := E.val ∘ b
  refine ⟨_, _, p, p, ?_, ?_, ?_⟩
  · exact b.linearIndependent.map' E.val.toLinearMap (LinearMap.ker_eq_bot.mpr E.val.injective)
  · rw [mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right less finrank_pos
  · intro x hx a
    let y : E := (∏ d, b (a d)) * ⟨x, subset_adjoin _ _ hx⟩
    refine ⟨b.repr y, ?_⟩
    have h := congrArg E.val (b.sum_repr y).symm
    rw [map_sum] at h
    simp_rw [map_smul] at h
    exact (show _ = E.val y by simp [y, p]).trans h

/-! ### Pure transcendental extension

Here p consists of successive powers, q similarly (up to a common denominator). -/

open Polynomial

lemma common_denominator {x : K} (gen : k⟮x⟯ = ⊤) (S : Finset K) :
    ∃ (r : K) (b : ℕ), r ≠ 0 ∧ ∀ y ∈ S, ∃ p : k[X],
      p.natDegree < b ∧ aeval x p = y * r := by
  classical
  let R := Algebra.adjoin k ({x} : Set K)
  obtain ⟨r, -, hr, sy⟩ : ∃ r ∈ R, r ≠ 0 ∧ ∀ y ∈ S, y * r ∈ R := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, R.one_mem, one_ne_zero, by simp⟩
    | @insert y S _ ih =>
      obtain ⟨r, rr, hr, sy⟩ := ih
      simp only [Finset.forall_mem_insert]
      obtain ⟨p, hp, q, hq, e⟩ := mem_adjoin_iff_div.mp (show y ∈ k⟮x⟯ by rw [gen]; trivial)
      by_cases h : q = 0
      · exact ⟨r, rr, hr, by simp [e, h], sy⟩
      refine ⟨r*q, R.mul_mem rr hq, mul_ne_zero hr h, ?_, fun z hz => ?_⟩
      · rw [mul_comm r q, ← mul_assoc, (eq_div_iff h).mp e]
        exact R.mul_mem hp rr
      · rw [← mul_assoc]
        exact R.mul_mem (sy z hz) hq
  unfold R at sy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at sy
  choose p hp using fun y : S => sy y y.2
  refine ⟨r, Finset.univ.sup (fun y => (p y).natDegree) + 1, hr,
    fun y hy => ⟨_, ?_, hp ⟨y, hy⟩⟩⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun y => (p y).natDegree) (Finset.mem_univ _))

lemma window_rational {x : K} (base : Window k D 1)
    (hx : Transcendental k x) (gen : k⟮x⟯ = ⊤) :
    Window K D (card D) := by
  apply window_extension base
  intro i j less S
  obtain ⟨r, b, hr, cleared⟩ := common_denominator gen S
  let s := j*b+1
  let t := card D * s + b
  refine ⟨s, t, (fun i => x^i.val), (fun i => x^i.val / r), ?_, ?_, ?_⟩
  · have ind := (basisMonomials k).linearIndependent.map' (aeval x).toLinearMap
      (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
    have pow : LinearIndependent k (fun i : ℕ => x^i) := by
      simpa [Function.comp_def, ← C_mul_X_pow_eq_monomial] using ind
    exact pow.comp Fin.val Fin.val_injective
  · unfold t
    rw [mul_one, mul_add, ← mul_assoc]
    calc
      _ < j * card D * s + s := Nat.add_lt_add_left (by unfold s; omega) _
      _ = (j * card D + 1) * s := by rw [add_mul, one_mul]
      _ ≤ i * s := Nat.mul_le_mul_right _ less
  · intro y hy a
    obtain ⟨p, hp, e⟩ := cleared y hy
    let N := ∑ d, (a d).val
    let f := X^N * p
    refine ⟨fun i => f.coeff i.val, ?_⟩
    have hN : N ≤ card D * s := by
      calc
        _ ≤ ∑ _ : D, s := Finset.sum_le_sum fun d _ => (a d).isLt.le
        _ = _ := by simp
    have deg : f.natDegree < t := by
      apply natDegree_mul_le.trans_lt
      rw [natDegree_X_pow]
      exact add_lt_add_of_le_of_lt hN hp
    rw [Finset.prod_pow_eq_pow_sum]
    apply mul_right_cancel₀ hr
    rw [mul_assoc, ← e, Finset.sum_mul]
    have e' : aeval x f = x^N * aeval x p := by simp [f]
    have z := congrArg (aeval x) (f.as_sum_range_C_mul_X_pow' deg)
    rw [e', Finset.sum_range, map_sum] at z
    simpa [Algebra.smul_def, mul_assoc, div_mul_cancel₀ _ hr] using z

/-! ## The C₁ property -/

lemma window_one [IsAlgClosed k] [Nonempty D] (le : Algebra.trdeg k K ≤ 1) :
    Window K D (card D) := by
  have base : Window k D 1 := window_algClosed k D
  by_cases alg : Algebra.IsAlgebraic k K
  · apply window_algebraic (k := k)
    intro V W _ _ _ _ I J _ _ f v w ind coeff less
    exact base f v w ind coeff ((Nat.mul_le_mul_left _ Fintype.card_pos).trans_lt less)
  obtain ⟨⟨x, hx⟩⟩ := Algebra.transcendental_iff_not_isAlgebraic.mpr alg
  let E := k⟮x⟯
  let t : E := AdjoinSimple.gen k x
  have ht : Transcendental k t := fun h => hx (h.algHom E.val)
  have : Algebra.IsAlgebraic E K := by
    rw [← trdeg_eq_zero_iff]
    by_contra h
    have lo : 1 ≤ Algebra.trdeg k E :=
      Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr ⟨t, ht⟩)
    have lo' : 1 ≤ Algebra.trdeg E K := Cardinal.one_le_iff_ne_zero.mpr h
    have lt : (1 : Cardinal.{0}) < 1+1 := by rw [one_add_one_eq_two]; exact Cardinal.one_lt_two
    exact lt.not_ge
      ((add_le_add lo lo').trans (trdeg_add_le.trans le))
  refine window_algebraic (window_rational base ht ?_)
  apply IntermediateField.map_injective E.val
  rw [adjoin_map, Set.image_singleton]
  change E = _
  ext y
  exact ⟨fun h => ⟨⟨y, h⟩, trivial, rfl⟩, by rintro ⟨z, _, rfl⟩; exact z.prop⟩

/-- A multilinear-map C₁ property. -/
@[expose] public def COne (K : Type) [Field K] : Prop :=
  ∀ ⦃D V W : Type⦄ [Fintype D] [Nonempty D]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : MultilinearMap K (fun _ : D => V) W)
    (_ : finrank K W * card D < finrank K V),
      ∃ x, x ≠ 0 ∧ f (fun _ => x) = 0

/-- Tsen: a field of transcendence degree at most one over an algebraically
closed field has the C₁ property. -/
public theorem c_one [IsAlgClosed k] (le : Algebra.trdeg k K ≤ 1) : COne K := by
  intro D V W _ _ _ _ _ _ _ _ f less
  let v := finBasis K V
  let w := finBasis K W
  exact window_one le f v w v.linearIndependent (fun _ => ⟨_, (w.sum_repr _).symm⟩)
    (by simpa using less)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen
