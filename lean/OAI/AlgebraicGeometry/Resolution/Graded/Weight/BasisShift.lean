module

public import OAI.AlgebraicGeometry.Resolution.Graded.Weight.Motion
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Taylor
import OAI.RingTheory.Frobenius.Reindex

/-!
# Homogeneous p-bases and graded shifts

A p-independent homogeneous tuple is orthogonal for the degree valuation. Its Cartier
coefficients preserve homogeneity, so regular denominators can be chosen homogeneous.

An elementary shift in a homogeneous p-basis (translate one
coordinate by a homogeneous multiple of T) is itself graded: applied
to a homogeneous f, the coefficients of its action are homogeneous of
the expected weight unless zero.

For the proof, through orders below P (a power of p), we check this for
the leading forms of P-th powers and of coordinate monomials. By
orthogonality this suffices.
-/

open OAI.RingTheory
open OAI.RingTheory.Frobenius

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded.Weight

section HomogeneousBasis

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K} (W : Weight A)
  {ι : Type*} [Finite ι] {p : ℕ} [NeZero p] {y : ι → K}

-- At a degree bounding the p-monomial terms, weight coefficient extraction
-- retains exactly those terms meeting the bound, and takes leading terms.
private theorem coeff_pSum (hy : ∀ i, W.Homogeneous (y i))
    {c : (ι → Fin p) → K} {d : ValueField}
    (hc : ∀ e, W.valuation (c e ^ p * pMonomial y e) ≤ ↑d) :
    W.coeff d (pSum p y c) =
      pSum p y (fun e ↦ if W.valuation (c e ^ p * pMonomial y e) =
        ↑d then W.lead (c e) else 0) := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq, map_sum, pSum_eq]
  apply Finset.sum_congr rfl
  intro e _
  rw [W.coeff_of_le (hc e)]
  split
  · rw [map_mul, map_pow, map_pMonomial, funext (fun i ↦ (hy i).lead_eq)]
  · rw [zero_pow (NeZero.ne p), zero_mul]

/-- A p-independent tuple of homogeneous elements is p-orthogonal at
the degree valuation. -/
public theorem orthogonalPMonomials_of_homogeneous (hy : ∀ i, W.Homogeneous (y i))
    (hi : IsPIndependent p y) :
    W.valuation.OrthogonalPMonomials p y := by
  intro c e
  by_contra! lt
  obtain ⟨e', hmax⟩ := Finite.exists_max (fun e ↦ W.valuation (c e ^ p * pMonomial y e))
  have lt' := lt.trans_le (hmax e)
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (bot_lt_of_lt lt').ne'
  symm at hd
  rw [hd] at lt'
  have bound (i) : W.valuation (c i ^ p * pMonomial y i) ≤ ↑d := (hmax i).trans hd.le
  have h := W.coeff_of_lt lt'
  rw [W.coeff_pSum hy bound] at h
  have he := congrFun (hi.injective_pSum (h.trans (pSum_zero p y).symm)) e'
  rw [ite_eq_left hd, Pi.zero_apply, W.lead_eq_zero] at he
  simp [he, NeZero.ne p] at hd

/-- Cartier coefficients of homogeneous elements are homogeneous. -/
theorem homogeneous_cartier (hy : ∀ i, W.Homogeneous (y i)) (hb : IsPBasis p y)
    {f : K} (hf : W.Homogeneous f) (e) :
    W.Homogeneous (hb.coeff f e) := by
  have orth := W.orthogonalPMonomials_of_homogeneous hy hb.independent
  have h := W.coeff_pSum hy fun i ↦ (orth.coeff hb f i).trans (W.valuation.le_value f)
  rw [hb.pSum_coeff, W.coeff_value, hf.lead_eq] at h
  have he := congrFun ((hb.coeff_eq_iff _ _).mpr h) e
  rw [he]
  split
  · exact W.homogeneous_lead _
  · exact W.homogeneous_zero

/-- Every component of a denominator-clearing element still clears. -/
theorem isDenominator_coeff [IsFrobeniusExponent K p] (hy : ∀ i, W.Homogeneous (y i))
    {hb : IsPBasis p y} {a : K} (ha : Simultaneous.CartierFrame.IsDenominator A hb a) (d : ValueField) :
    Simultaneous.CartierFrame.IsDenominator A hb (W.coeff d a) := by
  intro f hf e
  obtain ⟨s, hs⟩ := W.exists_sum_coeff hf
  rw [← hs, hb.coeff_sum, Finset.sum_apply, Finset.mul_sum]
  refine sum_mem fun i _ ↦ ?_
  let c := hb.coeff (W.coeff i f) e
  change W.coeff d a * c ∈ A
  have h : c * a ∈ A := mul_comm a c ▸ ha (W.coeff_mem hf) e
  have hc : W.Homogeneous c := W.homogeneous_cartier hy hb (W.homogeneous_coeff hf) e
  have h' := W.coeff_mem (d := d + W.valuation.value c) h
  rwa [hc.coeff_mul, add_sub_cancel_right, mul_comm] at h'

/-- A denominator avoiding an ideal can be chosen homogeneous. -/
public theorem exists_homogeneous_denominator [IsFrobeniusExponent K p] (hy : ∀ i, W.Homogeneous (y i))
    {hb : IsPBasis p y} {a : A} (ha : Simultaneous.CartierFrame.IsDenominator A hb a)
    {q : Ideal A} (hq : a ∉ q) :
    ∃ a : A, W.Homogeneous a ∧ Simultaneous.CartierFrame.IsDenominator A hb a ∧ a ∉ q := by
  obtain ⟨s, hs⟩ := W.exists_sum_coeff a.prop
  let v (d : ValueField) : A := ⟨W.coeff d a, W.coeff_mem a.prop⟩
  have ha' : ∑ d ∈ s, v d = a := by
    apply Subtype.ext
    simpa [v] using hs
  by_contra! h
  apply hq
  rw [← ha']
  exact sum_mem fun d _ ↦ h (v d) (W.homogeneous_coeff a.prop) (W.isDenominator_coeff hy ha d)

end HomogeneousBasis

open Simultaneous Simultaneous.FormalMotion

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
variable {W : Weight A} {d e : ValueField} {f g : K}

-- Pure weight d, or zero.
private def HasWeight (W : Weight A) (d : ValueField) (f : K) :=
  f ≠ 0 → W.Homogeneous f ∧ W.valuation.value f = d

@[simp]
private theorem pure_zero : W.HasWeight d 0 := by simp [HasWeight]

private theorem HasWeight.mul (hf : W.HasWeight d f) (hg : W.HasWeight e g) :
    W.HasWeight (d + e) (f * g) := by
  intro h
  obtain ⟨hf', hg'⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hf₁, rfl⟩ := hf hf'
  obtain ⟨hg₁, rfl⟩ := hg hg'
  exact ⟨hf₁.mul hg₁, W.valuation.value_mul hf' hg'⟩

private theorem pure_sum {ι : Type*} {s : Finset ι} {t : ι → K}
    (h : ∀ i ∈ s, W.HasWeight d (t i)) : W.HasWeight d (∑ i ∈ s, t i) := by
  have hc (e) :
      W.coeff e (∑ i ∈ s, t i) = if (d : WithBot ValueField) = ↑e then ∑ i ∈ s, t i else 0 := by
    rw [map_sum, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h0 : t i = 0
    · simp [h0]
    rw [(h i hi h0).1.coeff, W.valuation.eq_value h0, (h i hi h0).2]
  obtain ⟨h₁, h₂⟩ := W.of_coeff_single hc
  exact fun h => ⟨h₁, W.valuation.value_eq (h₂ h)⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Finite ι]

/-- An elementary shift in homogeneous coordinates is graded at its natural degree. -/
public theorem gradedMotion_of_shift (W : Weight A)
    {σ : FormalMotion A} {x : ι → K} {i : ι} {q : K}
    (hb : IsPBasis p x) (hx : ∀ i, W.Homogeneous (x i))
    (hq : W.Homogeneous q) (shift : σ.IsShift x i q) :
    W.GradedMotion σ (W.valuation.value (x i) - W.valuation.value q) := by
  let c := W.valuation.value (x i) - W.valuation.value q
  intro n f hf
  change W.HasWeight (W.valuation.value f - n • c) (σ.taylor n f)

  -- Work through orders < P
  let P := p ^ n
  have hn : n < P := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  let OK (y) := ∀ j < P, W.HasWeight (W.valuation.value y - j • c) (σ.taylor j (W.lead y))

  -- P-th powers trivially OK
  have powers (y) : OK (y ^ P) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [σ.taylor_zero, zero_smul, sub_zero]
      exact fun _ => ⟨W.homogeneous_lead _, W.value_lead _⟩
    rw [map_pow, σ.taylor_char_pow_iterate, ite_eq_right (Nat.not_dvd_of_pos_of_lt h hj)]
    exact pure_zero

  -- OK is closed under multiplication by the Taylor product rule
  let S : Submonoid K := {
    carrier := {y | OK y}
    one_mem' := show OK 1 by simpa using powers 1
    mul_mem' := by
      intro y z hy hz j hj
      by_cases h : y * z = 0
      · simp [h]
      obtain ⟨hy', hz'⟩ := mul_ne_zero_iff.mp h
      rw [W.valuation.value_mul hy' hz', map_mul, σ.taylor_mul]
      apply pure_sum
      rintro ⟨a, b⟩ hab
      obtain rfl : a + b = j := Finset.mem_antidiagonal.mp hab
      rw [add_smul, add_sub_add_comm]
      exact (hy a (by omega)).mul (hz b (by omega)) }

  -- Coordinates OK explicitly
  have coords (k) : x k ∈ S := by
    intro j _
    rw [(hx k).lead_eq]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [σ.taylor_zero, zero_smul, sub_zero]
      exact fun _ => ⟨hx _, rfl⟩
    obtain rfl | hk := eq_or_ne k i
    · rw [shift.taylor_move h]
      split
      · rintro -
        exact ⟨hq, by subst j; simp [c]⟩
      · exact pure_zero
    rw [shift.taylor_fix hk h]
    exact pure_zero

  -- Expand f via P-basis and take leading terms
  have basis : IsPBasis P x := hb.pow n
  have : NeZero P := ⟨by omega⟩
  have orth := W.orthogonalPMonomials_of_homogeneous hx basis.independent
  let t e := basis.coeff f e ^ P * pMonomial x e
  classical
  let := Fintype.ofFinite ι
  have expand : ∑ e, t e = f := by simpa only [t, pSum_eq] using basis.pSum_coeff f
  have lead := W.lead_sum Finset.univ t fun e _ => by
    rw [expand]
    exact orth.coeff basis f e
  rw [expand, hf.lead_eq] at lead
  conv => rhs; rw [lead]
  rw [map_sum]
  refine pure_sum fun e _ => ?_
  split
  next he =>
    have hval : W.valuation.value (t e) =
      W.valuation.value f := by simp only [LogValuation.value, he]
    have ht : OK (t e) := S.mul_mem (powers _) (by
      rw [pMonomial_eq]
      exact prod_mem (fun k _ => pow_mem (coords k) _))
    rw [← hval]
    exact ht n hn
  next => simp

end OAI.AlgebraicGeometry.Resolution.Graded.Weight
