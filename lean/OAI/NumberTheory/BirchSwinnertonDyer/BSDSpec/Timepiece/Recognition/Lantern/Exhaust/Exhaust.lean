module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Wild exhaustion

A criterion in equal characteristic p. Let F be an algebraic extension of a
complete nontrivially valued ultrametric field. Suppose F has algebraically closed residue
field (we assume a section), divisible value group, and no
Artin–Schreier extension. Then F is separably closed.

Indeed any finite Galois extension M/F is immediate. Thus there's only
the wild part of inertia: if nontrivial, there must be a cyclic degree p
quotient. We see the additive character directly from a nontrivial
orbit's differences modulo smaller-than-diameter. Hilbert 90 now
gives the contradiction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Exhaust

open Polynomial Function

section Immediate

variable {k F M : Type*} [Field k] [IsAlgClosed k]
  [NormedField F] [NormedField M] [NormedAlgebra F M]
  [IsUltrametricDist M]
  (ι : k →+* F)

private lemma add_small {x y : M} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x+y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt a b)

private lemma sub_small {x y : M} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x-y‖ < 1 :=
  by rw [sub_eq_add_neg]; exact add_small a ((norm_neg y).trans_lt b)

private lemma sum_small {I : Type*} {s : Finset I} {f : I → M} (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_small (h _ (by simp)) (ih fun i hi => h _ (by simp [hi]))

omit [IsUltrametricDist M] in
lemma far (f : k →+* M) (hf : ∀ a, a ≠ 0 → ‖f a‖ = 1)
    (x : M) (h : ∀ a, 1 ≤ ‖x - f a‖) (P : k[X]) (hp : P ≠ 0) :
    1 ≤ ‖(P.map f).eval x‖ := by
  have s := IsAlgClosed.splits P
  rw [(s.map f).eval_eq_prod_roots, leadingCoeff_map, s.roots_map, norm_mul,
    hf _ (leadingCoeff_ne_zero.mpr hp), one_mul]
  generalize P.roots = l
  induction l using Multiset.induction with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a) ih

/-- No residue extension. Reduce a polynomial relation after scaling
one maximal coefficient to 1. -/
lemma residue (unit : ∀ a, a ≠ 0 → ‖ι a‖ = 1)
    (res : ∀ z : F, ‖z‖ ≤ 1 → ∃ a, ‖z - ι a‖ < 1)
    (x : M) (hx : ‖x‖ ≤ 1) (halg : IsAlgebraic F x) :
    ∃ a, ‖x - algebraMap F M (ι a)‖ < 1 := by
  by_contra! h
  obtain ⟨P,hp,hx0⟩ := halg
  let s := Finset.range (P.natDegree + 1)
  have top : P.natDegree ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨i,hi,max⟩ := s.exists_max_image (fun j => ‖P.coeff j‖) ⟨_,top⟩
  let y := P.coeff i
  have hy : 0 < ‖y‖ := (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)).trans_le (max _ top)
  choose! a ha using fun j hj => res (P.coeff j / y)
    (by rw [norm_div, div_le_one hy]; exact max j hj)
  have hne : a i ≠ 0 := by
    intro he
    have e := ha i hi
    rw [he, map_zero, sub_zero, div_self (norm_pos_iff.mp hy), norm_one] at e
    exact e.false
  let Q := ∑ j ∈ s, C (a j) * X ^ j
  have hq : Q ≠ 0 := by
    have e : Q.coeff i = a i := by simp [Q, finsetSum_coeff, hi]
    intro hz
    apply hne
    simp [← e, hz]

  apply not_lt.mpr (far ((algebraMap F M).comp ι)
    (fun a ha => (norm_algebraMap' ..).trans (unit a ha)) x h Q hq)
  simp only [Q, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
    RingHom.comp_apply, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C]
  rw [← norm_neg, ← zero_sub]
  have hzero : (0 : M) = (aeval x P) / algebraMap F M y := by simp [hx0]
  rw [hzero, aeval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply sum_small
  intro j hj
  rw [Algebra.smul_def, ← div_eq_mul_inv, mul_div_right_comm, ← map_div₀, ← sub_mul, ← map_sub,
    norm_mul, norm_algebraMap', norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans_lt (ha _ hj)

variable [IsGalois F M] [FiniteDimensional F M]
  (unit : ∀ a, a ≠ 0 → ‖ι a‖ = 1)
  (res : ∀ z : F, ‖z‖ ≤ 1 → ∃ a, ‖z - ι a‖ < 1)
  (dvd : ∀ (x : F) (n : ℕ), 0 < n → ∃ y : F, ‖y‖^n = ‖x‖)
  (iso : ∀ σ : Gal(M/F), ∀ y, ‖σ y‖ = ‖y‖)
include dvd iso

omit [IsUltrametricDist M] in
/-- No new values. -/
lemma value (z : M) : ∃ a : F, ‖algebraMap F M a‖ = ‖z‖ := by
  have pos : 0 < Fintype.card Gal(M/F) := Fintype.card_pos
  obtain ⟨a,h⟩ := dvd (Algebra.norm F z) _ pos
  refine ⟨a,(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) pos.ne').mp ?_⟩
  rw [norm_algebraMap', h, ← norm_algebraMap' M, Algebra.norm_eq_prod_automorphisms, norm_prod]
  simp [iso]

include unit res

/-- A nontrivial orbit gives a nonzero additive character to the
residue field. -/
lemma differences {z : M} {σ : Gal(M/F)} (hne : σ z ≠ z) :
    ∃ c : Gal(M/F) → k, (∀ s t, c (s*t) = c s + c t) ∧ ∃ s, c s ≠ 0 := by
  obtain ⟨t,-,max⟩ := Finset.univ.exists_max_image
    (fun s : Gal(M/F) => ‖s z - z‖) Finset.univ_nonempty
  have hp := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (max σ (Finset.mem_univ _))
  obtain ⟨a,ha⟩ := value dvd iso (t z - z)
  let y := z / algebraMap F M a
  have eq (s : Gal(M/F)) : ‖s y - y‖ = ‖s z - z‖ / ‖t z - z‖ := by
    rw [map_div₀, s.commutes, ← sub_div, norm_div, ha]
  choose c h using fun s : Gal(M/F) => residue ι unit res (s y - y)
    (by rw [eq, div_le_one hp]; exact max _ (Finset.mem_univ _))
    (Algebra.IsAlgebraic.isAlgebraic _)
  refine ⟨c,fun u v => ?_,t,?_⟩
  · by_contra hc
    have small := add_small (h u) (show ‖u _‖ < 1 from (iso u _).trans_lt (h v))
    have both := sub_small small (h (u*v))
    rw [map_sub,map_sub,u.commutes,AlgEquiv.mul_apply] at both
    apply both.ne
    conv_rhs => rw [← unit _ (sub_ne_zero.mpr hc), ← norm_algebraMap' M,
      map_sub, map_add, map_sub, map_add]
    congr 1
    abel
  · intro hc
    have ht := h t
    rw [hc, map_zero, map_zero, sub_zero, eq, div_self hp.ne'] at ht
    exact ht.false

end Immediate

section Character

variable {F M : Type*} [Field F] [Field M] [Algebra F M] [IsGalois F M] [FiniteDimensional F M]

/-- Additive Hilbert 90, special case of a character. -/
lemma translate (c : Gal(M/F) → F) (hc : ∀ s t, c (s*t) = c s + c t) :
    ∃ y : M, ∀ s : Gal(M/F), s y = y + algebraMap F M (c s) := by
  obtain ⟨x,hx⟩ := Algebra.trace_surjective F M 1
  have one : (1 : M) = ∑ s : Gal(M/F), s x := by
    rw [← trace_eq_sum_automorphisms, hx, map_one]
  refine ⟨∑ t : Gal(M/F), -algebraMap F M (c t) * t x, fun s => ?_⟩
  rw [map_sum]
  conv_rhs => rhs; rw [← mul_one (algebraMap F M _), one, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_equiv (Equiv.mulLeft s)
  intro t
  simp [hc, AlgEquiv.mul_apply]
  ring

lemma kill (p : ℕ) [Fact p.Prime] [CharP F p]
    (solutions : ∀ a : F, ∃ b, b^p-b = a)
    (c : Gal(M/F) → ZMod p) (hc : ∀ s t, c (s*t) = c s + c t) (σ) :
    c σ = 0 := by
  have : CharP M p := charP_of_injective_ringHom (algebraMap F M).injective p
  let f : ZMod p →+* F := ZMod.castHom dvd_rfl F
  obtain ⟨y,hy⟩ := translate (fun s => f (c s)) (by simp [hc])
  have fix (s : Gal(M/F)) : s (y^p-y) = y^p-y := by
    rw [map_sub, map_pow, hy, add_pow_char, ← map_pow, ← map_pow f, ZMod.pow_card]
    abel
  obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fix
  obtain ⟨b,hb⟩ := solutions a
  have delta : y - algebraMap F M b ∈ (⊥ : Subfield M) := by
    rw [Subfield.mem_bot_iff_pow_eq_self M p, sub_pow_char]
    rw [← hb,map_sub,map_pow] at ha
    linear_combination -ha
  have : y - algebraMap F M b ∈ (algebraMap F M).fieldRange :=
    (bot_le (a := (algebraMap F M).fieldRange)) delta
  obtain ⟨d,hd⟩ := this
  have eq : y = algebraMap F M (d+b) := by rw [map_add, hd, sub_add_cancel]
  have e : y = y + algebraMap F M (f (c σ)) := by rw [← hy,eq,σ.commutes]
  simpa using e.symm

end Character

variable (p : ℕ) [Fact p.Prime]
  (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {k F : Type*} [Field k] [IsAlgClosed k] [CharP k p]
  [NormedField F] [NormedAlgebra K F] [Algebra.IsAlgebraic K F]
  (ι : k →+* F)
  (unit : ∀ a, a ≠ 0 → ‖ι a‖ = 1)
  (res : ∀ z : F, ‖z‖ ≤ 1 → ∃ a, ‖z - ι a‖ < 1)
  (dvd : ∀ (x : F) (n : ℕ), 0 < n → ∃ y : F, ‖y‖^n = ‖x‖)
  (solutions : ∀ a : F, ∃ b, b^p-b = a)

include K unit res dvd solutions

lemma exhaust (M : Type*) [Field M] [Algebra F M] [IsGalois F M] [FiniteDimensional F M] :
    Surjective (algebraMap F M) := by
  let := ((algebraMap F M).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F M := .of_algebraMap_eq fun _ => rfl
  have := Algebra.IsAlgebraic.trans K F M
  let := spectralNorm.normedField K M
  let := spectralNorm.normedAlgebra' K F M
  have : IsUltrametricDist M := by
    apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    exact isNonarchimedean_spectralNorm (K := K)
  have iso (σ : Gal(M/F)) (y) : ‖σ y‖ = ‖y‖ :=
    (spectralNorm_eq_of_equiv (σ.restrictScalars K) y).symm
  intro z
  apply (IsGalois.mem_range_algebraMap_iff_fixed z).mpr
  intro σ
  by_contra hne
  obtain ⟨c,hc,s,hs⟩ := differences ι unit res dvd iso hne
  let : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod p) hs
  have : CharP F p := charP_of_injective_ringHom ι.injective p
  exact hf (kill p solutions (fun t => f (c t)) (by simp [hc]) s)

theorem criterion : IsSepClosed F := by
  constructor
  intro P hp
  have : IsGalois F P.SplittingField := IsGalois.of_separable_splitting_field hp
  exact Splits.of_splits_map _ (IsSplittingField.splits P.SplittingField P)
    fun x _ => exhaust p K ι unit res dvd solutions _ x

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition.Lantern.Exhaust
