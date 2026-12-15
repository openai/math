module

public import OAI.NumberTheory.Beal.Calibration.TaperReserve
import OAI.NumberTheory.Beal.WindowPrice.Standard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K}
  {H : ℝ}

/-- Total normalized rebate minus charge, conservatively. -/
def gain (H t : ℝ) : ℝ :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.band (Module.finrank ℚ K) H S.top q

variable [Nonempty A]

private theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (t : ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2) -
    (∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)
    ≤ S.denom * (- gain S H t) := by
  let e : ℝ := Module.finrank ℚ K
  have eq : - gain S H t = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t))) := by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp only [waste, State.band, Band.len_scale, e, Finset.expect_const Finset.univ_nonempty]
    rw [neg_sub, sub_sub]
  rw [eq, ← S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) (S.d x + t))
    S.P.angle.omega_pos.le

variable [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}

omit [Fintype A] [Nonempty A] in
private theorem pack (L : ScaledModel v (H * S.κ)) (h : 0 < H) (hv : Aux s v y)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack S.P.angle S.band H N) := by
  have hk := mul_pos h S.κ_pos
  refine JetAPI.taper L hk hv.unram S.P.angle S.band ?_ H h ?_ N hN
  · rw [State.band, Band.hi_scale, Band.lo_scale, mul_left_comm (v.resPrime.val : ℝ)]
    exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
  · rw [State.band, Band.hi_scale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v (H * S.κ)) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  intro a
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  let R := (S.oldMarks + S.taps a).read L
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    ((tint_ub S L H).sup_left _)).sup_left R |>.mono le_rfl ?_).weaken ?_
  · simp only [State.marks, Test.read_add, R]
    exact sup_le
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · rw [← map_add, Asymptotic.const_le, sub_add, mul_sub]
    linear_combination total S h hq hm t

end OAI.NumberTheory.Beal.Calibration.Taper
