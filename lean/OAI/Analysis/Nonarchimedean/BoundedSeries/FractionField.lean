module

public import Mathlib.RingTheory.Algebraic.Integral
public import OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
public import OAI.RingTheory.Frobenius.OrthonormalBasis
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Field.Instances
import OAI.Analysis.Nonarchimedean.BoundedSeries.Evaluation
import OAI.Analysis.Nonarchimedean.ContractiveHom.Completion
import OAI.Analysis.Nonarchimedean.FieldExtensions
import OAI.RingTheory.Frobenius.Completion
import OAI.RingTheory.Frobenius.Reindex

/-!
# Orthonormal p-bases in the completed fraction field of bounded series

The formal variable extends an orthonormal p-basis of the coefficient field to
one of the completed fraction field. `exists_complete_extension_with_pBasis` also keeps
track of the orthogonality of the basis under a bounded motion.

In that extension, `approximateAdditiveRelation_of_algebraic` produces an
additive polynomial relation with controlled error for a series close to an
algebraic element.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

public section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

universe u

/-- An approximate relation for a series: an additive polynomial in it,
with polynomial-in-X coefficients of aggregate norm 1, has norm ≤ 1. -/
@[expose] def ApproximateAdditiveRelation {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (z : BoundedSeries K) : Prop :=
  ∃ (s : Finset ℕ) (P : ℕ → BoundedSeries K), (∀ j ∈ s, ‖P j‖ ≤ 1 ∧ (P j).IsPolynomial) ∧
    (∃ j ∈ s, ‖P j‖ = 1) ∧ ‖∑ j ∈ s, P j * z ^ (p ^ j)‖ ≤ 1

/-!
## p-bases and bounded series

An orthonormal p-basis remains an orthonormal p-basis in bounded
series after appending `X`. Follows by looking at individual
coefficients, including to control the norm (sup needn't be attained).

We also show orthonormality for a family of integral series given
orthonormality of their constant coefficients.
-/

section

variable {ι K : Type*} [Finite ι]
  [NormedField K] [IsUltrametricDist K]
  {p : ℕ} {b : ι → K}

private lemma coeff_pSum_C
    (d : (Option ι → Fin p) → K) (n : ℕ) :
    coeff n (pSum p (Option.elim' X (fun i => C (b i))) (fun e => C (d e)))
      = if h : n < p then
          pSum p b (fun e => d (Option.elim' (⟨n, h⟩ : Fin p) e))
        else 0 := by
  rw [pSum_option_elim', map_sum]
  have term (i : Fin p) :
      coeff n (pSum p (fun j => C (b j)) (fun e => C (d (Option.elim' i e))) * X ^ i.val)
        = if n = i.val then pSum p b (fun e => d (Option.elim' i e)) else 0 := by
    rw [← map_pSum C p b (fun e => d (Option.elim' i e))]
    exact PowerSeries.coeff_C_mul_X_pow ..
  split
  next hn =>
    rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin p)]
    · rw [term, ite_eq_left rfl]
    · intro i _ hi
      rw [term, ite_eq_right (fun h => hi (Fin.ext h.symm))]
    · simp
  next hn =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [term, ite_eq_right]
    exact (i.isLt.trans_le (le_of_not_gt hn)).ne'

variable [IsFrobeniusExponent (BoundedSeries K) p]

private lemma tail_pSum (x : ι → BoundedSeries K) (c : (ι → Fin p) → BoundedSeries K) :
    pSum p x c =
      X ^ p * pSum p x (fun e => tail (c e)) +
      pSum p x (fun e => C (coeff 0 (c e))) := by
  rw [← pSum_smul, ← pSum_add]
  congr 1
  funext e
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_zero_eq, ← eq_X_mul_tail_add_C]

private lemma coeff_X_pow_mul (f : BoundedSeries K) (n d : ℕ) :
    coeff d (X ^ n * f) = if n ≤ d then coeff (d - n) f else 0 :=
  PowerSeries.coeff_X_pow_mul' ..

/-- Coefficient formula for a p-expansion in bounded series. -/
lemma coeff_pSum
    (c : (Option ι → Fin p) → BoundedSeries K) (n : ℕ) (i : Fin p) :
    coeff (p * n + i.val) (pSum p (Option.elim' X (fun j => C (b j))) c)
      = pSum p b (fun e => coeff n (c (Option.elim' i e))) := by
  induction n generalizing c with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, tail_pSum, map_add,
      coeff_X_pow_mul, ite_eq_right (not_le.mpr i.isLt), zero_add,
      coeff_pSum_C (fun e => coeff 0 (c e)), dite_eq_left i.isLt]
  | succ n ih =>
    have h : p ≤ p * (n + 1) + i.val := by rw [Nat.mul_succ]; omega
    rw [tail_pSum, map_add, coeff_X_pow_mul, ite_eq_left h,
      coeff_pSum_C (fun e => coeff 0 (c e)), dite_eq_right (not_lt.mpr h), add_zero,
      show p * (n + 1) + i.val - p = p * n + i.val by rw [Nat.mul_succ]; omega, ih]
    simp only [coeff_tail]

omit [IsFrobeniusExponent (BoundedSeries K) p] in
private lemma pow_norm_le {f : BoundedSeries K} {r : ℝ}
    (h : ∀ n, ‖coeff n f‖ ^ p ≤ r) : ‖f‖ ^ p ≤ r := by
  have hsup : IsLUB (Set.range fun n => ‖coeff n f‖) ‖f‖ :=
    isLUB_iff_le_iff.mpr fun b => norm_le_iff.trans (by
      constructor
      · rintro h _ ⟨n, rfl⟩
        exact h n
      · exact fun h n => h ⟨n, rfl⟩)
  have hc : IsClosed {x : ℝ | x ^ p ≤ r} :=
    isClosed_le (continuous_id.pow p) continuous_const
  exact closure_minimal (by rintro _ ⟨n, rfl⟩; exact h n)
    hc (hsup.mem_closure (Set.range_nonempty _))

/-- Orthonormality estimate in bounded series. -/
lemma norm_pow_le_norm_pSum (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1)
    (c : (Option ι → Fin p) → BoundedSeries K) (e : Option ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p (Option.elim' X (fun i => C (b i))) c‖ := by
  apply pow_norm_le
  intro n
  refine le_trans ?_ (norm_coeff_le _ (p * n + (e none).val))
  rw [coeff_pSum]
  simpa only [Option.elim'_none_some] using
    le_norm_pSum hu hb (fun f => coeff n (c (Option.elim' (e none) f))) (e ∘ some)

/-- Adjoining X to an orthonormal p-basis. -/
lemma isPBasis_adjoin_X [NeZero p] (hx : IsPBasis p b)
    (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1) :
    IsPBasis p (Option.elim' X (fun i => C (b i))) := by
  refine ⟨(isPIndependent_iff _ _).mpr ?_, ?_⟩
  · intro c hc
    funext e
    change c e = 0
    by_contra h
    have hi := norm_pow_le_norm_pSum hb hu c e
    rw [hc, norm_zero] at hi
    exact (pow_pos (norm_pos_iff.mpr h) p).not_ge hi
  intro z
  let g (e : Option ι → Fin p) (n : ℕ) :=
    hx.coeff (coeff (p * n + (e none).val) z) (e ∘ some)
  have h (e : Option ι → Fin p) : ∃ r, ∀ n, ‖g e n‖ ≤ r := by
    refine ⟨max 1 ‖z‖, fun n => ?_⟩
    rcases le_total ‖g e n‖ 1 with h | h
    · exact le_max_of_le_left h
    have h' := le_norm_pSum hu hb (hx.coeff (coeff (p * n + (e none).val) z)) (e ∘ some)
    rw [hx.pSum_coeff] at h'
    exact le_max_of_le_right
      ((le_self_pow₀ h (NeZero.ne p)).trans (h'.trans (norm_coeff_le ..)))
  refine ⟨fun e => ofCoeff (g e) (h e), BoundedSeries.ext fun d => ?_⟩
  obtain ⟨n, i, rfl⟩ : ∃ (n : ℕ) (i : Fin p), d = p * n + i.val :=
    ⟨_, ⟨_, Nat.mod_lt d (NeZero.pos _)⟩, (Nat.div_add_mod ..).symm⟩
  simp only [coeff_pSum, coeff_ofCoeff]
  exact hx.pSum_coeff (coeff (p * n + i.val) z)

private lemma norm_le_mul_X_pow (f : BoundedSeries K) (k : ℕ) :
    ‖f‖ ≤ ‖X ^ k * f‖ := by simp [norm_mul, norm_pow]

/-- If a family of integral series forms an orthonormal family at degree
zero (for Frobenius), it also does in bounded series. -/
lemma norm_pow_le_norm_pSum_of_constantCoeff (hb : PMonomialBound p b 1) (hu : ∀ i, ‖b i‖ = 1)
    (x : ι → BoundedSeries K) (hx : ∀ i, constantCoeff (x i) = b i) (hx' : ∀ i, ‖x i‖ ≤ 1)
    (c : (ι → Fin p) → BoundedSeries K) (e : ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p x c‖ := by
  have hzero (c : (ι → Fin p) → BoundedSeries K) (e : ι → Fin p) :
      ‖coeff 0 (c e)‖ ^ p ≤ ‖pSum p x c‖ := by
    rw [coeff_zero_eq]
    refine le_trans ?_ (constantCoeff.norm_le (pSum p x c))
    rw [map_pSum, funext hx]
    exact le_norm_pSum hu hb (fun e => constantCoeff (c e)) e
  apply pow_norm_le
  intro n
  induction n generalizing c with
  | zero => exact hzero c e
  | succ n ih =>
    rw [← coeff_tail]
    refine ((ih (fun e => tail (c e))).trans (norm_le_mul_X_pow _ p)).trans ?_
    rw [eq_sub_iff_add_eq.mpr (tail_pSum x c).symm]
    refine Ultrametric.sub le_rfl ?_
    let := Fintype.ofFinite (ι → Fin p)
    rw [pSum_eq]
    apply Ultrametric.sum (norm_nonneg _)
    intro e' _
    rw [← map_pow, ← mul_one ‖pSum p x c‖]
    apply Ultrametric.mul
    · exact (C.norm_le _).trans ((norm_pow _ _).trans_le (hzero c e'))
    · exact (norm_pMonomial_le (r := 1) norm_one.le hx' e').trans_eq (pMonomial_one _)

end

/-!
## Complete fraction field of bounded series

If K has an orthonormal p-basis, then the complete fraction field of
its bounded series has such a basis given by adjoining X to that of K.
And the original basis remains orthonormal even after a contractive
deformation into bounded series.
-/

section

variable {ι : Type*} [Finite ι]

section

variable {R F : Type*} [CommRing R] [Field F] (f : R →+* F)

private lemma clear_one {x : F} (hx : ∃ a b, x = f a / f b) :
    ∃ a b, f b ≠ 0 ∧ f a = f b * x := by
  obtain ⟨a, b, rfl⟩ := hx
  by_cases hb : f b = 0
  · exact ⟨0, 1, by simp [hb]⟩
  · exact ⟨a, b, hb, (mul_div_cancel₀ _ hb).symm⟩

/-- Clear denominators simultaneously for a finite family of fractions. -/
private lemma exists_common_denominator (c : ι → F) (hc : ∀ i, ∃ a b, c i = f a / f b) :
    ∃ (b : R) (d : ι → R), f b ≠ 0 ∧ ∀ i, f (d i) = f b * c i := by
  let := Fintype.ofFinite ι
  choose a b hb ha using fun i => clear_one f (hc i)
  let t := ∏ i, b i
  have hd (i : ι) : ∃ d, f d = f t * c i := by
    obtain ⟨s, hs⟩ : b i ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [mul_comm] at hs
    exact ⟨s * a i, by rw [hs, map_mul, map_mul, mul_assoc, ha]⟩
  choose d hd using hd
  refine ⟨t, d, ?_, hd⟩
  unfold t
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i

end

variable {p : ℕ}

section

variable {R F : Type*} [NormedCommRing R] [NormedField F]
  {x : ι → R} (f : R →+* F)
  (hdiv : ∀ z : F, ∃ a b, z = f a / f b)
include hdiv

private lemma spanning_frac [NeZero p] (hs : IsPSpanning p x) :
    IsPSpanning p (fun i => f (x i)) := by
  intro z
  obtain ⟨a, b, hb, ha⟩ := clear_one f (hdiv z)
  obtain ⟨c, hc⟩ := hs (b ^ (p - 1) * a)
  refine ⟨(f b)⁻¹ • (fun e => f (c e)), ?_⟩
  rw [pSum_smul, ← map_pSum, hc, map_mul, map_pow, ha, ← mul_assoc _ (f b),
    ← pow_succ, Nat.sub_add_cancel (NeZero.pos p), inv_pow, inv_mul_cancel_left₀]
  exact pow_ne_zero p hb

private lemma bound_frac (hf : ∀ a, ‖f a‖ = ‖a‖) (hu : ∀ i, ‖x i‖ = 1)
    (hb : ∀ c e, ‖c e‖ ^ p ≤ ‖pSum p x c‖) :
    PMonomialBound p (fun i => f (x i)) 1 := by
  intro c e
  have hunit : (fun i => ‖f (x i)‖) = 1 := funext fun i => (hf _).trans (hu i)
  rw [one_mul, norm_mul, norm_pow, norm_pMonomial, hunit, pMonomial_one, mul_one]
  obtain ⟨b, d, hb0, hd⟩ := exists_common_denominator f c (fun i => hdiv _)
  have h := hb d e
  rw [← hf, hd, norm_mul, mul_pow, ← hf (pSum ..), map_pSum] at h
  rw [show (fun e => f (d e)) = f b • c from funext hd,
    pSum_smul, norm_mul, norm_pow] at h
  exact le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr hb0) p)

end

open UniformSpace
open scoped NNReal

private lemma exists_dense_isometric_embedding (F : Type u) [NormedField F] [IsUltrametricDist F] :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M) (_ : CompleteSpace M)
      (g : F →+* M), (∀ a, ‖g a‖ = ‖a‖) ∧ DenseRange g :=
  ⟨Completion F, inferInstance, inferInstance, inferInstance,
    Completion.coeRingHom, Completion.norm_coe, Completion.denseRange_coe⟩

/-- Isometrically embed bounded series in a complete field. Adjoining the
variable to the constant p-basis gives an orthonormal p-basis there, and
the images of the basis through `τ` remain orthonormal. -/
theorem exists_complete_extension_with_pBasis
    [Fact p.Prime] {K : Type u} [NormedField K] [IsUltrametricDist K] [CharP K p]
    {b : ι → K} (hx : IsOrthonormalPBasis p b)
    (τ : K →+*₁ BoundedSeries K) (hτ : ∀ x, constantCoeff (τ x) = x) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M)
      (_ : CharP M p) (_ : CompleteSpace M) (j : BoundedSeries K →+*₁ M),
      let y := fun i => j (Option.elim' X (fun i => C (b i)) i)
      (∀ f, ‖j f‖ = ‖f‖) ∧ IsOrthonormalPBasis p y ∧
        PMonomialBound p (fun i => j (τ (b i))) 1 := by
  have hb := hx.bound
  have hu := hx.unit
  -- Fraction field.
  let v : Valuation (BoundedSeries K) ℝ≥0 :=
    { nnnormHom with
      map_zero' := nnnorm_zero
      map_add_le_max' := IsUltrametricDist.isNonarchimedean_nnnorm }
  obtain ⟨F, _, _, f, hf, hdiv⟩ := exists_normedField_of_valuation v
  change ∀ x, ‖f x‖ = ‖x‖ at hf
  let x := Option.elim' X (fun i => C (b i))
  have xu (i) : ‖x i‖ = 1 := by
    cases i with
    | none => exact norm_X
    | some i => exact (C.norm_map (b i)).trans (hu i)
  have xb := bound_frac f hdiv hf xu (norm_pow_le_norm_pSum hb hu)
  have xs := spanning_frac f hdiv (isPBasis_adjoin_X hx.pBasis hb hu).spanning
  have τu (i) : ‖τ (b i)‖ = 1 := (τ.norm_map _).trans (hu i)
  have τb := bound_frac f hdiv hf (x := fun i => τ (b i)) τu
    (norm_pow_le_norm_pSum_of_constantCoeff hb hu _ (fun i => hτ (b i)) (fun i => (τu i).le))
  -- Completion.
  obtain ⟨M, _, _, _, g, hg, hd⟩ := exists_dense_isometric_embedding F
  have hj (x) : ‖(g.comp f) x‖ = ‖x‖ := (hg _).trans (hf x)
  let j : BoundedSeries K →+*₁ M := ⟨g.comp f, fun x => (hj x).le⟩
  have : CharP M p :=
    charP_of_injective_ringHom (j.comp τ).toRingHom.injective p
  refine ⟨M, _, inferInstance, this, inferInstance, j, hj,
    ⟨?_, xb.map g hg hd, fun i => (hj _).trans (xu i)⟩, τb.map g hg hd⟩
  refine ⟨(xb.map g hg hd).independent ?_, xs.map_of_denseRange g hd⟩
  intro i
  exact norm_pos_iff.mp (zero_lt_one.trans_eq ((hj _).trans (xu i)).symm)

end

/-!
## Approximate additive relations

Algebraicity yields an additive relation by linear dependence. Here we
clear denominators, normalize by a scalar and pass to the ball of radius 1.
-/

section

variable {p : ℕ} {M : Type*} [NormedField M] {H : Subfield M}

private lemma powers_dep (p : ℕ) {z : M} (hz : IsAlgebraic H z) :
    ¬ LinearIndependent H (fun i : ℕ => z ^ (p ^ i)) := by
  intro h
  obtain ⟨s, hs⟩ := hz.isIntegral.fg_adjoin_singleton
  refine @not_finite ℕ _ (h.finite_of_le_span_finite _ (s : Set M) ?_)
  rintro _ ⟨i, rfl⟩
  rw [hs]
  exact (Algebra.adjoin H ({z} : Set M)).pow_mem (Algebra.subset_adjoin rfl) _

private lemma normalized_relation (p : ℕ) {R : Type*} [CommRing R] (f : R →+* M)
    (hH : H ≤ Subfield.closure (Set.range f))
    (hrad : ∀ r : ℝ, 0 < r → ∃ a, ‖f a‖ = r)
    {z : M} (hz : IsAlgebraic H z) :
    ∃ (s : Finset ℕ) (d : ℕ → R), (∀ i ∈ s, ‖f (d i)‖ ≤ 1) ∧
      (∃ i ∈ s, ‖f (d i)‖ = 1) ∧ ∑ i ∈ s, f (d i) * z ^ (p ^ i) = 0 := by
  obtain ⟨s, c, hc, i, hi, hi'⟩ := not_linearIndependent_iff.mp (powers_dep (H := H) (z := z) p hz)
  have hd (j : ℕ) : ∃ a b, (c j : M) = f a / f b := by
    obtain ⟨_, ha, _, hb, e⟩ := Subfield.mem_closure_iff.mp (hH (c j).property)
    have le : Subring.closure (Set.range f) ≤ f.range :=
      Subring.closure_le.mpr Set.Subset.rfl
    obtain ⟨a, rfl⟩ := le ha
    obtain ⟨b, rfl⟩ := le hb
    exact ⟨_, _, e.symm⟩
  obtain ⟨b, d, hb, hd⟩ := exists_common_denominator f
    (fun j : s => (c j : M)) (fun j => hd j)
  obtain ⟨j, hj, hj'⟩ := s.exists_max_image (fun i => ‖f b * c i‖) ⟨i, hi⟩
  have hpos : 0 < ‖f b * c j‖ := lt_of_lt_of_le
    (norm_pos_iff.mpr (mul_ne_zero hb (by exact_mod_cast hi'))) (hj' i hi)
  obtain ⟨a, ha⟩ := hrad _ (inv_pos.mpr hpos)
  let d' (k : ℕ) := if hk : k ∈ s then a * d ⟨k, hk⟩ else 0
  have hd' (k) (hk : k ∈ s) : f (d' k) = f a * (f b * c k) := by
    unfold d'
    rw [dite_eq_left hk, map_mul, hd]
  refine ⟨s, d', ?_, ⟨j, hj, ?_⟩, ?_⟩
  · intro k hk
    rw [hd' k hk, norm_mul, ha]
    exact (inv_mul_le_one₀ hpos).mpr (hj' k hk)
  · rw [hd' j hj, norm_mul, ha, inv_mul_cancel₀ hpos.ne']
  · calc
      _ = (f a * f b) * ∑ k ∈ s, c k • z ^ (p ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hd' k hk, ← mul_assoc (f a), mul_assoc]
        rfl
      _ = 0 := by rw [hc, mul_zero]

/-- A bounded series near an algebraic element of an extension field
satisfies an approximate relation. -/
theorem approximateAdditiveRelation_of_algebraic
    [Fact p.Prime] [IsUltrametricDist M] [CharP M p]
    {K : Type*} [NormedField K] [IsUltrametricDist K] [AllRadii K]
    (j : BoundedSeries K →+*₁ M) (hj : ∀ g, ‖j g‖ = ‖g‖)
    (hH : H ≤ Subfield.closure (Set.range (j.toRingHom.comp polynomialSubring.subtype)))
    {z : BoundedSeries K} {w : M} (hw : IsAlgebraic H w) (hz : ‖j z - w‖ ≤ 1) :
    ApproximateAdditiveRelation p z := by
  let f := j.toRingHom.comp polynomialSubring.subtype
  have hrad (r : ℝ) (hr : 0 < r) : ∃ a, ‖f a‖ = r := by
    obtain ⟨c, hc⟩ : ∃ c : K, ‖c‖ = r := AllRadii.exists_norm_eq _ hr
    exact ⟨⟨C c, isPolynomial_C _⟩, (hj _).trans ((norm_C _).trans hc)⟩
  obtain ⟨s, d, hd, ⟨i, hi, hi'⟩, h⟩ := normalized_relation p f hH hrad hw
  refine ⟨s, fun i => (d i : BoundedSeries K), fun k hk => ⟨(hj _).symm.trans_le (hd k hk), (d k).2⟩,
    ⟨i, hi, (hj _).symm.trans hi'⟩, ?_⟩
  rw [← hj, map_sum]
  simp only [map_mul, map_pow]
  change ‖∑ k ∈ s, f (d k) * j z ^ (p ^ k)‖ ≤ 1
  rw [← sub_zero (∑ k ∈ s, f (d k) * j z ^ (p ^ k)), ← h,
    ← Finset.sum_sub_distrib]
  refine Ultrametric.sum zero_le_one fun k hk => ?_
  rw [← mul_sub, ← sub_pow_char_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hd k hk)).trans
    (pow_le_one₀ (norm_nonneg _) hz)

end

end OAI.Analysis.Nonarchimedean.BoundedSeries
