module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.TateSubring
public import OAI.RingTheory.Frobenius.NormedLift
import OAI.RingTheory.Frobenius.ExtendBasis
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Perturbing motions in the Tate algebra

Small changes of the images of a finite p-basis extend to a nearby motion
with the same constant term. If the coefficients can be approximated in another
ring, we obtain such a motion by lifting polynomials over that ring.
-/

public section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

open OAI.RingTheory OAI.RingTheory.Frobenius Filter

variable {F M : Type*} [NormedField F] [NormedField M]
variable [IsUltrametricDist M] [CompleteSpace M]
variable {p : ℕ} [Fact p.Prime] [CharP F p] {ι : Type*} [Finite ι]
variable {x : ι → F} {a d : ℝ}

/-- A perturbation of the p-basis images in the Tate algebra that preserves their
constant terms and has relative error at most `d` extends to a perturbation of
operator distance at most `a * d`, provided `a ^ 2 * d < 1`. -/
theorem exists_tate_perturbation
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd₀ : 0 ≤ d) (hd : a ^ 2 * d < 1)
    {f : F →+*₁ BoundedSeries M} (ht : ∀ z, IsTate (f z)) (Y : ι → BoundedSeries M)
    (hY : ∀ i, ‖Y i - f (x i)‖ ≤ d * ‖x i‖) (hYt : ∀ i, IsTate (Y i))
    (hYc : ∀ i, constantCoeff (Y i) = constantCoeff (f (x i))) :
    ∃ g : F →+*₁ BoundedSeries M, (∀ z, constantCoeff (g z) = constantCoeff (f z)) ∧
      (∀ i, g (x i) = Y i) ∧ (∀ z, IsTate (g z)) ∧ dist f g ≤ a * d ∧ dist f g < 1 := by
  have : CompleteSpace (tateSubring (R := M)) := isClosed_tateSubring.completeSpace_coe
  let f' := f.codRestrict tateSubring ht
  let j := ContractiveHom.subtype (tateSubring (R := M))
  obtain ⟨g, hc, he, hd₁, -, hd₂⟩ := hx.exists_contractive_perturbation_over ha f'
    (fun i => ⟨Y i, hYt i⟩) hY hd₀ hd (constantCoeff.comp j) hYc
  have hd' : dist f (j.comp g) ≤ dist g f' :=
    (dist_comm ..).trans_le (j.dist_postcomp_le g f')
  exact ⟨j.comp g, hc, fun i => congrArg Subtype.val (he i),
    fun z => (g z).property, hd'.trans hd₁, hd'.trans_lt hd₂⟩

/-- If the coefficients of the p-basis images can be approximated through `h`, a
nearby Tate motion lifts to a formal motion over `A` that is polynomial on the p-basis. -/
theorem exists_polynomial_tate_lift
    {A : Type*} [CommRing A] (j : F →+* A) (h : A →+* M)
    {f : F →+*₁ BoundedSeries M} (ht : ∀ z, IsTate (f z))
    (hc : ∀ z, constantCoeff (f z) = h (j z))
    (hx : IsPBasis p x) (ha : PMonomialBound p x a) (hd₀ : 0 < d) (hd : a ^ 2 * d < 1)
    (happrox : ∀ i n, ∃ y, ‖h y - coeff n (f (x i))‖ ≤ d * ‖x i‖) :
    ∃ (g : F →+*₁ BoundedSeries M) (α : F →+* PowerSeries A),
      (∀ z, constantCoeff (g z) = h (j z)) ∧ (∀ z, IsTate (g z)) ∧
      (∀ z, PowerSeries.constantCoeff (α z) = j z) ∧
      (∀ z, PowerSeries.map h (α z) = toPowerSeries (g z)) ∧
      (∀ i, PowerSeries.IsPolynomial (α (x i))) ∧ dist f g ≤ a * d ∧ dist f g < 1 := by
  have (i : ι) : ∃ y : Polynomial A, y.coeff 0 = j (x i) ∧
      ‖ofPolynomial (y.map h) - f (x i)‖ ≤ d * ‖x i‖ := by
    have hdx := mul_pos hd₀ (norm_pos_iff.mpr (hx.ne_zero i))
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((isTate_iff_norm.mp (ht (x i))).eventually_lt_const hdx)
    choose y hy using happrox i
    refine ⟨PowerSeries.trunc (N+1)
      (PowerSeries.mk fun n => if n = 0 then j (x i) else y n),
      by simp [PowerSeries.coeff_trunc], norm_le_iff.mpr fun n => ?_⟩
    rw [map_sub, coeff_ofPolynomial, Polynomial.coeff_map, PowerSeries.coeff_trunc,
      PowerSeries.coeff_mk]
    split
    · split
      · next h => simpa [h, coeff_zero_eq, hc] using hdx.le
      · exact hy n
    · rw [map_zero, zero_sub, norm_neg]
      exact (hN n (by omega)).le
  choose y hy hy' using this
  obtain ⟨α, hα, hαy⟩ := (hx.existsUnique_powerSeriesLift j (fun i => ↑(y i)) (by simpa)).exists
  obtain ⟨g, hgc, hgy, hgt, hg, hg'⟩ :=
    exists_tate_perturbation hx ha hd₀.le hd ht _ hy' (fun _ => isTate_ofPolynomial _)
      (fun i => by rw [constantCoeff_ofPolynomial, Polynomial.coeff_map, hy, hc])
  simp only [hc] at hgc
  have he : (PowerSeries.map h).comp α = toPowerSeries.comp g.toRingHom := by
    apply hx.spanning.powerSeries_ext
    · intro z; simp [hgc, PowerSeries.constantCoeff_map_series, hα]
    · intro i; ext n; simp [hαy, hgy]
  exact ⟨g, α, hgc, hgt, hα, fun z => DFunLike.congr_fun he z,
    fun i => by rw [hαy]; exact PowerSeries.isPolynomial_coe _, hg, hg'⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
