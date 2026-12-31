module

public import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler
public import OAI.NumberTheory.Langlands.ExplicitData.Witness
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
import OAI.NumberTheory.Langlands.LFuncLogDeriv
import OAI.NumberTheory.Langlands.LFunctionContinuation
public import OAI.NumberTheory.Langlands.MerLogDeriv

/-!
# Euler data satisfy the analytic condition
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


section Witness

/-- Negative log derivative, centered. -/
def MerUnits.centeredNeg (Λ : MerUnits) : ℂ → ℂ :=
  -logDeriv (Λ.translate (1/2))

lemma MerUnits.centeredNeg_apply (Λ : MerUnits) (z : ℂ) :
    Λ.centeredNeg z = -logDeriv Λ (1/2+z) := by
  rw [centeredNeg, Pi.neg_apply, logDeriv_translate, add_comm]

end Witness

namespace ExplicitData

variable (D : ExplicitData)

/-- Completion hypotheses of P1 `uni:recurrence` (no shift bounds required in this
normalization). Meromorphic units mean non-identically-zero meromorphic functions,
normalized at removable singularities, zero pole-values by convention. The finite-part
logarithmic derivative is the given prime series far to the right, where it converges
absolutely and (as implicit in this hypothesis) the function is nonzero and holomorphic. -/
structure HasCompletion (L Λ : MerUnits) : Prop where
  right : ∀ᶠ z in comap Complex.re atTop, L (1/2+z) ≠ 0 ∧
    HasSum (D.primeExp z) (-logDeriv L (1/2+z))
  product : Λ * MerUnits.ofShifts D.neg =
    MerUnits.expLinear (D.logQ/2) * MerUnits.ofShifts D.pos * L
  fe : ∃ ε : ℂˣ, Λ = MerUnits.const ε * MerUnits.conjugate (Λ.reflect 1)

lemma primeExp_eq (z : ℂ) (p : Nat.Primes) (j : ℕ+) :
    D.primeExp z (p,j) = logPrime p * D.coeff (p,j) * (p.val : ℂ) ^ (-j.val*(1/2+z)) := by
  unfold primeExp primeTerm primeWeight primeTime
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  push_cast
  rw [cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    show log (p.val : ℂ) = logPrime p by simp [logPrime],
    show logPrime p * (-j.val*(1/2+z)) = -(j.val * (logPrime p : ℂ))/2 +
      -z*(j.val*logPrime p) by ring, exp_add]
  ring

variable {D} {L Λ : MerUnits}

open MerUnits

private lemma right_shifts (s : Multiset ℂ) :
    ∀ᶠ z in comap Complex.re atTop, ofShifts s (1/2+z) ≠ 0 := by
  have h : ∀ᶠ z in comap Complex.re atTop, ∀ μ ∈ s, 0 < (1/2+z).re + μ.re := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons μ s ih =>
      filter_upwards [ih, tendsto_comap.eventually (eventually_gt_atTop (-μ.re))]
        with z hz hz' a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · norm_num; linarith
      exact hz a ha
  exact h.mono fun _ hz ↦ (ord_eq_zero_iff ..).mp (ord_ofShifts_eq_zero hz)

lemma HasCompletion.witness (h : D.HasCompletion L Λ) :
    D.Witness Λ.centeredNeg := by
  refine ⟨(Λ.translate _).meromorphic.logDeriv.neg, fun z ↦ ?_, fun z ↦ ?_, ?_⟩
  · obtain ⟨ε, he⟩ := h.fe
    rw [centeredNeg_apply, centeredNeg_apply]
    conv_lhs => rw [he]
    rw [MerUnits.logDeriv_const_mul, logDeriv_conjugate, logDeriv_reflect,
      show 1 - conj (1/2 + -conj z) = 1/2+z by simp [map_ofNat]; ring]
  · unfold centeredNeg
    rw [← meromorphicOrderAt_neg]
    exact (Λ.translate _).logDeriv_simple z
  filter_upwards [h.right, right_shifts D.pos, right_shifts D.neg]
    with z ⟨hl, hz⟩ hp hn
  refine ⟨hz.summable, ?_⟩
  have hc := expLinear_ne_zero (D.logQ/2) (1/2+z)
  have tcp : (expLinear (D.logQ/2) * ofShifts D.pos : MerUnits) (1/2+z) ≠ 0 :=
    (mul_apply_left hc _).trans_ne (mul_ne_zero hc hp)
  have hΛ : Λ (1/2+z) ≠ 0 := by
    suffices Λ (1/2+z) * ofShifts D.neg (1/2+z) ≠ 0 from left_ne_zero_of_mul this
    rw [← mul_apply_right _ hn, h.product, mul_apply_left tcp]
    exact mul_ne_zero tcp hl
  have e := MerUnits.logDeriv_mul hΛ hn
  rw [h.product, MerUnits.logDeriv_mul tcp hl, MerUnits.logDeriv_mul hc hp,
    logDeriv_ofShifts hp, logDeriv_ofShifts hn, logDeriv_expLinear] at e
  rw [logLaw, centeredNeg_apply, hz.tsum_eq, shiftSum]
  linear_combination -e

lemma HasCompletion.isAnalytic (h : D.HasCompletion L Λ) : D.IsAnalytic :=
  h.witness.isAnalytic

end ExplicitData

namespace EulerData

variable {K : Type} [Field K] [NumberField K]
  {D : EulerData K} {a : ℝ} {z : ℂ}

lemma HasContinuation.hasSum_explicit_primeExp (hc : D.HasContinuation)
    (hg : D.HasGrowth a) (hz : a+1 < (1/2+z).re) :
    HasSum (D.explicit.primeExp z) (-logDeriv D.L (1/2+z)) := by
  have e : D.vonMangoldtTerm (1/2+z) = D.primeTerm (fun x ↦ exp (-z*x)) := by
    funext r
    unfold vonMangoldtTerm primeTerm primeWeightK
    push_cast
    rw [show -(1/2+z)*↑(primeTimeK r) =
      -↑(primeTimeK r)/2 + -z*↑(primeTimeK r) by ring, exp_add]
    ring
  apply D.explicit_hasSum
  rw [← e]
  exact hc.hasSum_neg_logDeriv_L hg hz

lemma HasContinuation.explicit_logLaw (hc : D.HasContinuation)
    (hg : D.HasGrowth a) (hz : a+1 < (1/2+z).re) (ha : D.archFactor (1/2+z) ≠ 0) :
    D.explicit.logLaw z = -logDeriv D.completed (1/2+z) := by
  rw [ExplicitData.logLaw, (hc.hasSum_explicit_primeExp hg hz).tsum_eq,
    logDeriv_completed ha (hc.L_ne_zero hg hz), explicit_shiftSum]
  unfold explicit
  dsimp only
  ring

lemma HasContinuation.explicit_right (hc : D.HasContinuation) :
    ∀ᶠ z in comap Complex.re atTop,
      Summable (D.explicit.primeExp z) ∧
      D.explicit.logLaw z = -logDeriv D.completed (1/2+z) ∧
      ∀ μ ∈ D.shifts, 0 < (1/2+(μ+z)).re := by
  obtain ⟨a, hg⟩ := hc.exists_growth
  have ht : Tendsto (fun z : ℂ ↦ 1/2+z) (comap Complex.re atTop)
      (comap Complex.re atTop) := by
    refine tendsto_comap_iff.mpr (tendsto_atTop.2 fun b ↦ ?_)
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop b)] with z hz
    simpa [Function.comp_def] using (by linarith : b ≤ 1/2 + z.re)
  filter_upwards [ht.eventually (tendsto_comap.eventually (eventually_gt_atTop (a+1))),
    ht.eventually D.eventually_pos_shifts] with z hz ha
  refine ⟨(hc.hasSum_explicit_primeExp hg hz).summable,
    hc.explicit_logLaw hg hz (D.archFactor_ne_zero ha), fun μ hμ ↦ ?_⟩
  rw [add_comm μ, ← add_assoc, add_re]
  exact ha μ hμ

lemma HasContinuation.explicit_hasCompletion (hc : D.HasContinuation)
    {ε : ℂˣ} (he : D.HasFE ε) :
    D.explicit.HasCompletion D.L D.completed := by
  refine ⟨?_, ?_, _, he.eq_mer⟩
  · obtain ⟨a,hg⟩ := hc.exists_growth
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (a+1))] with z hz
    have hz' : a+1 < (1/2+z).re := by norm_num; linarith
    exact ⟨hc.L_ne_zero hg hz', hc.hasSum_explicit_primeExp hg hz'⟩
  · simp [explicit, completed, conductorFactor, archFactor]

lemma HasContinuation.explicit_isAnalytic (hc : D.HasContinuation)
    {ε : ℂˣ} (he : D.HasFE ε) :
    D.explicit.IsAnalytic :=
  (hc.explicit_hasCompletion he).isAnalytic

end EulerData
end OAI.NumberTheory.Langlands
