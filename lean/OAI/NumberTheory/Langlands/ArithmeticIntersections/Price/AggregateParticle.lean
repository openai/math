module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateRow

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeRows
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.NumberTheory.Langlands.FinPlace.Row

/-!
# Single-character Artin trace

On a Hermitian character test, rewriting the prime terms as contact terms.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Filter Function Real _root_.NumberField
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

local notation "G" => Gal(K/ℚ)

omit [IsGalois ℚ K] in
/-- If a sum is fixed for any section of the places, each fiber is fixed separately. -/
private lemma fiber_const {A : FinPlace K → ℝ} {s}
    (h : ∀ w : Nat.Primes → FinPlace K, (∀ p, (w p).p = p) → HasSum (fun p => A (w p)) s)
    (w : Nat.Primes → FinPlace K) (hw : ∀ p, (w p).p = p)
    (v : FinPlace K) : A v = A (w v.p) := by
  let u := Function.update w v.p v
  have hu : ∀ p, (u p).p = p := by
    intro p
    by_cases hp : p = v.p <;> simp [u,hp,hw]
  have d := ((h u hu).sub (h w hw)).tsum_eq
  rw [sub_self,tsum_eq_single v.p] at d
  · simpa [u, sub_eq_zero] using d
  · intro p ne
    simp [u,ne]


omit [IsGalois ℚ K] in
private lemma as_section {A : FinPlace K → ℝ} {s t}
    (h : ∀ w : Nat.Primes → FinPlace K, (∀ p, (w p).p = p) → HasSum (fun p => A (w p)) s)
    (h' : HasSum (fun v => v.toPlace.weight * A v) t) :
    s = t := by
  have hn (p) : Nonempty (AbovePrime K p) := by
    by_contra! he
    simpa using FinPlace.sum_weight_abovePrime K p
  let w (p) := (hn p).some.val
  have hw (p) : (w p).p = p := (hn p).some.2
  let e : (Σ p, AbovePrime K p) ≃ FinPlace K := Equiv.sigmaFiberEquiv FinPlace.p
  apply (h w hw).unique
  refine (e.hasSum_iff.mpr h').sigma (fun p => ?_)
  convert! hasSum_fintype _ using 1
  symm
  change (∑ v : AbovePrime K p, v.val.toPlace.weight * A v.val) = _
  have he (v : AbovePrime K p) : A v.val = A (w p) := by
    simpa only [v.2] using fiber_const h w hw v.val
  simp_rw [he]
  rw [← Finset.sum_mul,FinPlace.sum_weight_abovePrime,one_mul]

variable {χ : Gal(K/ℚ) → ℂ} {D : ExplicitData} (h : IsArtinExplicit χ D)
  {f : ℝ → ℂ} (v : FinPlace K)

include h in
lemma aggRow_pos_character (k : ℕ+) :
    aggRow v (fun g x => χ g * f x) k.val = (D.primeTerm f (v.p,k)).re := by
  classical
  let t := primeTime (v.p,k)
  let F := v.arFrob ℚ ^ k.val
  have ht : (k.val : ℤ) * logPrime v.p = t := by simp [t,primeTime]
  dsimp only [aggRow]
  rw [ht, ExplicitData.primeTerm,h.coeff v rfl, artinCoeff,finsum_eq_sum_of_fintype,
    v.card_inertia ℚ, Finset.sum_div,Finset.mul_sum,Finset.sum_mul, Complex.re_sum]
  symm
  refine Fintype.sum_of_injective (fun σ : v.inertia ℚ => σ.val * F) (fun _ _ e => Subtype.ext (mul_right_cancel e))
    _ _ ?_ ?_
  · intro g hg
    rw [coeff_off, zero_mul,zero_mul]
    intro hm
    apply hg
    refine ⟨⟨g * F⁻¹, by simpa [Matched] using hm⟩, inv_mul_cancel_right g F⟩
  · intro σ
    have hm : Matched v k.val 1 (σ.val * F) := by simp [Matched,F]
    rw [hm.coeff_pos_shift (by exact_mod_cast k.2)]
    simp only [primeWeight, Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.div_natCast_re,Complex.div_natCast_im,t,F]
    ring

lemma aggRow_zero_character :
    aggRow v (fun g x => χ g * f x) 0 -
        (∑ g, v.contact g) * (χ 1 * f 0).re =
      - (artinCharge χ v * f 0).re := by
  rw [aggRow_zero,Finset.sum_mul, ← Finset.sum_sub_distrib, artinCharge,
    Finset.sum_mul, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp
  ring

include h in
private lemma row_section
    (hχ : ∀ g, χ (g⁻¹) = conj (χ g)) (hh : ∀ x, f (-x) = conj (f x))
    (hf : HasCompactSupport f)
    (w : Nat.Primes → FinPlace K) (hw : ∀ p, (w p).p = p) :
    HasSum (fun p =>
      (∑' j, aggRow (w p) (fun g x => χ g * f x) j)
        - (∑ g, (w p).contact g) * (χ 1 * f 0).re)
      (2 * (∑' m, D.primeTerm f m).re - (D.logQ * f 0 : ℂ).re) := by
  have ha g : HasCompactSupport (fun x => χ g * f x) := hf.mul_left
  have hh' g x : χ (g⁻¹) * f (-x) = conj (χ g * f x) := by rw [hχ,hh,map_mul]
  have hs := (Complex.hasSum_re (D.summable_primeTerm hf).hasSum).mul_left (2 : ℝ)
  have hp p := hasSum_pitches (summable_rows (w p) ha).hasSum
  have he (p) := aggRow_pos_character h (f := f) (w p)
  simp only [aggRow_neg _ (fun g x => χ g * f x) hh', ← two_mul, he,hw] at hp
  replace hs := hs.prod_fiberwise hp
  refine (hs.sub (Complex.hasSum_re ((h.logQ w hw).mul_right (f 0)))).congr_fun fun p => ?_
  have e := aggRow_zero_character (χ := χ) (f := f) (w p)
  linarith


private lemma trace_calc (p d f x y A B : ℂ) (L S : ℝ)
    (e : 2 * p.re - (d * f).re = S - L * (x * f).re) :
    let t := p - d / 2 * f + ((x+y)/2*A + (x-y)/2*B)
    t + conj t = ↑((x*(A+B)).re + (y*(A-B)).re - L*(x*f).re + S : ℝ) := by
  have r : (x+y)/2*A + (x-y)/2*B = (x*(A+B) + y*(A-B))/2 := by ring
  dsimp only
  rw [r,div_mul_eq_mul_div]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.sub_re,Complex.conj_re, Complex.div_ofNat_re,Complex.ofReal_re]
    linarith
  · rw [Complex.add_im,Complex.conj_im,Complex.ofReal_im,add_neg_cancel]

include h in
lemma trace_particle
    (hχ : ∀ g, χ (g⁻¹) = conj (χ g)) (hh : ∀ x, f (-x) = conj (f x))
    (hf : HasCompactSupport f)
    {φ : K →+* ℂ} {c : G} (hc : ComplexEmbedding.IsConj φ c)
    {L : ℝ} (hL : HasSum (fun v : FinPlace K => v.toPlace.weight * ∑ g, v.contact g) L) :
    D.trace f =
      ↑(((χ 1 * (archDist 0 f + archDist 1 f)).re +
        (χ c * (archDist 0 f - archDist 1 f)).re) -
        L * (χ 1 * f 0).re + overAll (fun g x => χ g * f x) : ℝ) := by
  have ha g : HasCompactSupport (fun x => χ g * f x) := hf.mul_left
  have e := (summable_weight_rowSum ha).hasSum.sub (hL.mul_right (χ 1 * f 0).re)

  have r : (fun x => conj (f (-x))) = f := funext fun x => by rw [hh, starRingEnd_self_apply]
  simp only [ExplicitData.trace, r]
  simp only [ExplicitData.half, h.shiftSum hc, overAll]
  apply trace_calc
  apply as_section (A := fun v => (∑' j, aggRow v (fun g x => χ g * f x) j) -
    (∑ g, v.contact g) * (χ 1 * f 0).re) (row_section h hχ hh hf)
  exact e.congr_fun fun v => by rw [mul_sub, mul_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
