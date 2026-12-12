module

public import OAI.NumberTheory.ABC.HeightPrice.Spec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.ABC.HeightPrice.Height
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Price bound for local choices

Application of `height` by expansion to powers as in the manuscript.
We simplify numerical dependence by using the power operation with
uniform threshold and a crude price summation bound throughout (our
price toll is linear, rather than logarithmic, in the reciprocal of
the saving fraction).
-/

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

private theorem bound_entries {v : Place K} {T : X → K} {a e : ℝ}
    (h : ∀ x, v.abv (T x) ≤ exp a)
    (he : 0 ≤ e) (hcard : log (Nat.card X) ≤ e) :
    Bound v T (a + Gauge.arch v e) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact h
  | inf w =>
    rw [ga_inf]
    have hN : (Nat.card X : ℝ) ≤ (exp e) ^ 2 := by
      rw [← exp_nat_mul]
      exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast; linarith))
    let := Fintype.ofFinite X
    rw [Bound, archEu, finsum_eq_sum_of_fintype]
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [add_comm, exp_add, mul_pow]
    calc
      _ ≤ ∑ _x : X, (exp a) ^ 2 := Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (w.val.nonneg _) (by
          simpa only [InfinitePlace.coe_apply, Place.abv_inf] using h x) _
      _ = Nat.card X * (exp a) ^ 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (sq_nonneg _)

private theorem gap_test {H : ColdPrice K} (ho : ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {p g θ : ℝ} {a b : Place K → ℝ} {μ : ℝ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hb : ∀ v, Bound v T (b v))
    (hy : ∀ v, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T - Y) (a v))
    (hθ : θ ∈ Set.Ioc 0 1)
    (hg : 2 * toll s + 1 ≤ θ * g)
    (hm : HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ : μ < 0) :
    H.val L T ≤ ↑(p + g) := by
  by_contra! hc
  have hT : T ≠ 0 := fun he => by simp [he] at hc
  have hp := H.val_eq_real L hT
  rw [hp, WithBot.coe_lt_coe] at hc
  -- Expand to a high power and invoke the height obstruction.
  obtain ⟨n, hn⟩ := (height ho hs hL hi hp hm hμ (zero_lt_one' ℝ)).exists
  apply hn
  intro v
  rw [mul_one]
  rcases le_total (a v) (b v) with hv | hv
  · obtain ⟨Y, hcheap, hsmall⟩ := hy v
    refine ⟨cut T Y n θ, cut_fee hs hL hp.le ?_ hθ.1 hg n,
      cut_bound hsmall (hb v) hv hθ.2 n⟩
    exact hcheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hc]))
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero]
    refine ((hb v).pow n).mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    unfold blend
    have hc' : 0 ≤ Gauge.arch v 2 := by unfold Gauge.arch; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ.2), hc']

/-- Menu follows for a price satisfying the purely archimedean obstruction. -/
public theorem menu {H : ColdPrice K} (ho : ArchOnly H) : Menu H := by
  intro X _ s L T ζ h p a hs hL hz hz' hh hcard ha hmean hT hy
  have he : 0 ≤ ζ * h / 8 := by linarith only [hh]
  -- Pay for the Euclidean norm at infinity; amplify with threshold ζ/100.
  refine gap_test ho hs hL (fun x => ?_) (fun v => bound_entries (hT v) he hcard)
    (fun v => ?_) ?_ ?_
    (blend_mean (ha.hasMean.add (hasMean_arch (ζ * h / 8)))
      ((hasMean_arch (10 * h)).add (hasMean_arch (ζ * h / 8))) (ζ / 100)) ?_
  · exact (FinPlace.isIntegral_iff _).mpr fun v => by simpa [ga_fin] using hT (.fin v) x
  · obtain ⟨Y, hy₁, hy₂⟩ := hy v
    exact ⟨Y, hy₁, bound_entries hy₂ he hcard⟩
  · constructor <;> linarith only [hz, hz']
  · rw [show ζ / 100 * ((Flat.width s + 1) * 300 / ζ) = 3 * (Flat.width s + 1) by
      field_simp; ring]
    have hw := H.width_nonneg s hs
    unfold toll
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hw, hw]
  · linarith only [mul_le_mul_of_nonneg_left hmean (by linarith only [hz'] : 0 ≤ 1 - ζ / 100),
      mul_le_mul_of_nonneg_right hz' (by linarith only [hh] : 0 ≤ ζ * h), hh]

end OAI.NumberTheory.ABC.HeightPrice
