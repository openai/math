module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Uniform disks, tiny budgets

Specialization of market comparison with fixed uniform disk data
(all complex embeddings, all letters). The resulting "tiny" lemma
uses only the sizes of the letters.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Real MeasureTheory
open scoped RealInnerProductSpace

lemma charge_constant_le {L : Type} {H : ℝ} (h : 0 ≤ H) :
    Psi.charge (fun _ : L => H) (fun _ => 0) ≤ H := by
  unfold Psi.charge Psi.env
  cases isEmpty_or_nonempty L with
  | inl _ => simpa
  | inr _ =>
    simp only [sub_zero, ciSup_const]
    have moment : ∫ z in Set.Ioi (0 : ℝ), z * exp (-z) = 1 := by
      simpa [Gamma_add_one one_ne_zero] using
        integral_rpow_mul_exp_neg_mul_Ioi (add_pos zero_lt_one zero_lt_one) zero_lt_one
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z => z * exp (-z) * H),
      integral_mul_const, moment, one_mul]
    intro z hz
    dsimp
    rw [max_eq_right (mul_nonneg (le_of_lt hz) h)]
    ring

variable {N I J L K : Type}

lemma inner_le_roof {w : Finset Plane} {z : Plane} (hz : z ∈ w) (q : Plane) :
    ⟪z, q⟫ ≤ roof w q :=
  le_ciSup (f := fun v : w => ⟪(v : Plane), q⟫) (Set.finite_range _).bddAbove (⟨z, hz⟩ : w)

lemma Receiver.Valid.g_nonneg {r : Receiver I J} (h : r.Valid) (q : Plane) : 0 ≤ r.g q := by
  simpa [Receiver.g] using inner_le_roof h.zero_mem q

@[bound] lemma Receiver.aperture_nonneg (r : Receiver I J) (i : I) : 0 ≤ r.aperture i :=
  measureReal_nonneg

@[bound] lemma Receiver.exposure_nonneg (r : Receiver I J) (i : I) : 0 ≤ r.exposure i :=
  measureReal_nonneg

lemma Gauge.valid_trivial [Field K] (r : Receiver I J) (E γ) :
    (Gauge.trivial : Gauge I K).Valid r E γ where
  monic _ := Polynomial.monic_X
  integral i n := by
    simp only [trivial, Polynomial.coeff_X]
    split <;> simp [isIntegral_one, isIntegral_zero]
  degree _ := by simp [trivial, n]
  tilt := by simp [trivial]
  small := by simp [trivial]
  root_margin := by simp [trivial, exp_pos]

variable [Nontrivial N] [VerticalSystem] {B : Samples N} (M : Market B) [M.Law]
variable [Finite I] [Finite L]

/-- Same radius and disk bound at every archimedean embedding, every letter.
No levy. -/
theorem Market.compare_uniform [Finite J] [Nonempty J] (F : GField) (a : Apt N)
    {r : Receiver I J} {E : Finset Nat.Primes} {γ : Nat.Primes → ℝ} {u : ℝ}
    {y : I → L → F} (d : I → ℝ) {g : Gauge I F} {t : I → Tariff J} {D H : I → ℝ}
    (hy : ∀ i l, IsIntegral ℤ (y i l)) (hr : r.Valid)
    (hu : 0 < u) (hγ : ∀ p ∈ E, 0 ≤ γ p) (hs : ∑ p ∈ E, γ p = E.card * u)
    (hg : g.Valid r E γ) (ht : ∀ i, (t i).Valid r i) (hH : ∀ i, 0 ≤ H i)
    (disk : ∀ (σ : F →+* ℂ) (l : L) (z : I → ℂ),
      (∀ i, ‖z i - σ (y i l)‖ ≤ (t i).factor * exp (D i)) →
      ∀ i, ‖(g.map σ).eval r.root i z‖ ≤ exp (g.n i * (D i + H i))) :
    M.Compare E (fun δ => B.sensor a (includeY F y) r u (fun i => -δ * d i))
      (B.mix fun p => B.sensor a (includeY F y) r (γ p) 0)
      (∑ᶠ i, ((t i).charge r i + r.aperture i * H i + r.exposure i * (D i - d i)⁺)) := by
  let o : Offer I J L F :=
    ⟨g, t, d, r.aperture, fun i _ => D i, fun i _ _ => H i, fun _ _ _ => 0⟩
  have ho : o.Valid r y E γ :=
    ⟨hg, ht, fun _ => le_rfl, fun _ _ _ => hH _, fun _ _ _ => le_rfl, disk⟩
  apply (M.compare_sensor F a hy hr ho hu hγ hs).mono _ (fun _ _ => le_rfl)
  · let := Fintype.ofFinite I
    rw [Offer.fee, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    apply Finset.sum_le_sum
    intro i _
    simp only [Offer.feeAt, o, Meters.favg_const]
    gcongr
    · exact r.aperture_nonneg i
    · exact charge_constant_le (hH i)
  · refine Filter.Eventually.of_forall fun δ => ?_
    simp only [Offer.levy, o, Meters.favg_const, mul_zero, finsum_zero]
    exact B.sensor_mul_record _ _ hr.zero_mem ..

theorem Market.compare_tiny (F : GField) (a : Apt N)
    (E : Finset Nat.Primes) {r : Receiver I Unit}
    {y : I → L → F} (hy : ∀ i l, IsIntegral ℤ (y i l)) (hr : r.Valid)
    {W : I → ℝ} (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i l (σ : F →+* ℂ), ‖σ (y i l)‖ ≤ exp (W i)) :
    let x := B.sensor a (includeY F y) r 1 0
    M.Compare E (fun _ => x) x
      (∑ᶠ i, (r.aperture i * 10 + r.exposure i * W i)) := by
  let t : Tariff Unit := ⟨1, true, ()⟩
  have ht (i) : t.Valid r i := ⟨by simp [t], by simp [t]⟩
  have aux := M.compare_uniform F a (E := E) (D := W) (H := fun _ => 10)
    (fun _ => 0) hy hr zero_lt_one (γ := fun _ => 1) (by simp) (by simp)
    (Gauge.valid_trivial ..) ht (by norm_num)
  simp [Gauge.trivial_eval, t, Tariff.factor, Tariff.charge, posPart_eq_self.mpr (hW _)] at aux
  apply aux
  intro σ l z hz i
  have hn := norm_le_norm_sub_add (z i) (σ (y i l))
  simp [Gauge.n, Gauge.trivial]
  rw [exp_add]
  nlinarith [hz i, h i l σ, add_one_le_exp 10, exp_pos (W i)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
