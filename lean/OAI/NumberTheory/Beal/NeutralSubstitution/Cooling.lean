module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Auxiliary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Spectral Gauge

/-- Scale if the prime occurs as denominator. -/
def cooling (I : Band) (δ : ℝ) (p : Nat.Primes) : ℝ :=
  (2 / (I.lo * δ)) * (log p.val / p.val)

variable {I D : Band} {δ : ℝ} {p : Nat.Primes}

lemma cooling_pos (hδ : 0 < δ) : 0 < cooling I δ p :=
  mul_pos (div_pos zero_lt_two (mul_pos I.pos hδ))
    (div_pos (prime_log_pos _) (prime_pos _))

lemma cooling_budget (hδ : 0 < δ) (hp : p ∈ denominators I D) {u : ℝ} (hu : u ∈ D) :
    2 * log p.val / u ≤ cooling I δ p * δ := by
  have hlo := I.pos
  have hpp := prime_pos p
  calc
    _ ≤ 2 * log p.val / (p.val * I.lo) :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (prime_log_pos p).le)
        (by positivity) ((mem_denominators.mp hp).1.trans hu.1)
    _ = _ := by unfold cooling; field_simp

private lemma cooling_sum_band (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ D : Band, B ≤ D.lo →
      ∀ V : Finset (FinPlace K),
        ∑ v ∈ V, v.place.weight *
          (if v.resPrime ∈ denominators I D then cooling I δ v.resPrime else 0) ≤ C := by
  obtain ⟨C, hC, B, h⟩ := denominators_sum_bound hpnt I
  have ha : 0 < 2 / (I.lo * δ) := div_pos zero_lt_two (mul_pos I.pos hδ)
  refine ⟨_, mul_pos ha hC, B, fun D hD V => ?_⟩
  refine ((finitePart_mean V _).le
    (primePart_mean K (denominators I D) (cooling I δ)) ?_).trans ?_
  · rintro (v | v)
    · exact le_rfl
    · rw [finitePart, primePart]
      split
      · exact le_rfl
      · split
        · exact (cooling_pos hδ).le
        · exact le_rfl
  · unfold cooling
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h D hD) ha.le

/-- Cooling plan for a family of auxiliary bands, with cost bound `M`.
-/
structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop)
    {m : ℕ} (D : Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v i) : v.resPrime ∈ denominators I (D i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M

lemma cooling_plan (hpnt : PrimeEstimate.Result) (I : Band) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∃ C > (0 : ℝ), ∃ B : ℝ, ∀ (m : ℕ) (D : Fin m → Band), (∀ i, B ≤ (D i).lo) →
      Nonempty (Plan I δ G D (m * C)) := by
  obtain ⟨C, hC, B, hB⟩ := cooling_sum_band (K := K) hpnt I hδ
  obtain ⟨A, hA⟩ := denominators_eventually I hG
  obtain ⟨pmin, hpmin⟩ := eventually_atTop.mp
    ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 / (I.lo * δ))).eventually_le_const
      (show 2 / (I.lo * δ) * 0 < 1 by simp))
  obtain ⟨R, hR⟩ := denominators_large I pmin
  refine ⟨C, hC, max B (max A R), fun m D hD => ?_⟩
  let hit (v : FinPlace K) := ∃ i, v.resPrime ∈ denominators I (D i)
  refine ⟨⟨fun v => if hit v then cooling I δ v.resPrime else 0, ?_, ?_, ?_⟩⟩
  · intro v
    split
    · rename_i hv
      obtain ⟨i, hi⟩ := hv
      exact ⟨(cooling_pos hδ).le, hpmin _ (hR (D i)
        (le_trans (le_trans (le_max_right ..) (le_max_right ..)) (hD i)) _ hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro v i hi
    exact ⟨hA (D i) (le_trans (le_trans (le_max_left ..) (le_max_right ..)) (hD i)) v hi,
      ite_eq_left (show hit v from ⟨i, hi⟩)⟩
  · intro V
    calc
      _ ≤ ∑ v ∈ V, v.place.weight *
          (∑ i, if v.resPrime ∈ denominators I (D i) then cooling I δ v.resPrime else 0) := by
        refine Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
        have hpos i : 0 ≤ if v.resPrime ∈ denominators I (D i)
            then cooling I δ v.resPrime else 0 :=
          ite_nonneg (cooling_pos hδ).le le_rfl
        split
        · rename_i hv
          obtain ⟨i, hi⟩ := hv
          exact le_trans (by rw [ite_eq_left hi])
            (Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun i _ => hpos i
      _ ≤ ∑ _i : Fin m, C := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun i _ => hB (D i) (le_trans (le_max_left ..) (hD i)) V
      _ = m * C := by simp

end OAI.NumberTheory.Beal.NeutralSubstitution
