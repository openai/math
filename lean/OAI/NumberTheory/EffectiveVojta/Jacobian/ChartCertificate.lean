module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.JacobianPolynomial
import all OAI.NumberTheory.Vojta.Geometry.WittTransition.RationalChart
import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCoordinates
import OAI.NumberTheory.EffectiveVojta.Jacobian.WittLengthThreshold
import OAI.NumberTheory.EffectiveVojta.Jacobian.ChartComplexity
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

-- Parameters for atScale_explicit: B = n^8, K = exp^[3] n.
lemma tower_room {x : ℝ} (hx : 10 ≤ x) : exp (x ^ 64) ≤ exp^[3] x := by
  change _ ≤ exp (exp (exp x))
  scl only [hx]

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

lemma L_le (hn : 10 ≤ n) : generatorBound ⌊n⌋₊ ≤ n ^ 8 := by
  scl unfold [generatorBound] only [hn]

lemma clearing_le (hn : 10 ≤ n) :
    ((generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊ : ℕ) : ℝ) ≤ exp (n ^ 8) := by
  scl unfold [fractionDegreeBound] only [hn, L_le hn]

lemma margins (hn : 10 ≤ n) (hi : Fintype.card I ≤ n) (hK : exp (n ^ 64) ≤ K) :
    let ε := 1 / K
    let d := ((generatorBound ⌊n⌋₊ * fractionDegreeBound ⌊n⌋₊ : ℕ) : ℝ)
    0 < ε ∧ ε ≤ 1 / n ^ 6 ∧ d * ε ≤ 1 / n ^ 6 ∧ (d + Fintype.card I) * ε ≤ 1 := by
  scl only [hn, hi, hK, clearing_le hn]

lemma census (hn : 10 ≤ n) (hi : Fintype.card I ≤ n)
    (hm : exp^[6] n ≤ m) (p : ℕ) (hp : 0 < p) :
    AtScale I m p ((m ^ 3 * p ^ m : ℕ) : ℝ) (generatorBound ⌊n⌋₊)
      (moveCost (n + 1)) (1 / exp^[3] n) := by
  have hK := tower_room hn
  have hK' : 10 ≤ exp^[3] n := by scl only [hn, hK]
  have hm' : exp ((exp^[3] n) ^ 64) ≤ m := (tower_room hK').trans hm
  push_cast
  refine atScale_explicit ?_ ?_ (L_le hn) ?_ ?_ ?_ ?_ hp
  · scl only [hn]
  · scl only [hn, hi]
  · unfold moveCost
    have : 0 < n := by linarith only [hn]
    positivity
  · scl unfold [moveCost] only [hn]
  · rw [← pow_mul]
    exact hK
  · exact le_trans (exp_le_exp.mpr (pow_le_pow_right₀ (by linarith only [hK']) (by decide))) hm'

variable [DecidableEq I] {A : Type} [Fintype A]

/-- With bounded chart degrees, get the simultaneous Witt representative
with error n⁻⁶ in length m+1 at scale m³ pᵐ. -/
public theorem exists_chart_polynomial
    (hn : 10 ≤ n) (hi : Fintype.card I ≤ n) (ha : Fintype.card A ≤ n)
    {Z : MvPolynomial I ℤ} {N : A → I → MvPolynomial I ℤ}
    (dz : Z.totalDegree ≤ n) (dn : ∀ a i, (N a i).totalDegree ≤ n)
    (hz : Z ≠ 0) (hj : ∀ a, clearedJacobian Z (N a) ≠ 0)
    (hm : exp^[6] n ≤ m) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasChartPoly Z N (1 / n ^ 6) m (m ^ 3 * p ^ m) p := by
  have hb : 1 ≤ n + 1 := by linarith only [hn]
  have hd a i : (equations Z (N a) i).totalDegree ≤ n + 1 := by
    unfold equations
    refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    apply max_le
    · refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
      rw [totalDegree_X, Nat.cast_add, Nat.cast_one]
      exact add_le_add ((Nat.cast_le.mpr (totalDegree_rename_le ..)).trans dz) le_rfl
    · exact ((Nat.cast_le.mpr (totalDegree_rename_le ..)).trans (dn a i)).trans
        (le_add_of_nonneg_right zero_le_one)
  have hA : Fintype.card A ≤ generatorBound ⌊n⌋₊ := by
    refine (Nat.le_floor ha).trans (le_trans ?_ (square_le_generatorBound _))
    rw [sq]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h := exists_common_chart_generators (Nat.le_floor hi) (Nat.le_floor ha)
    (Nat.le_floor dz) (fun a i => Nat.le_floor (dn a i)) hz hj hb
  filter_upwards [h] with p hp
  intro inst
  let R := FractionRing (MvPolynomial I (ZMod p))
  let u := IsScalarTower.toAlgHom (ZMod p) (MvPolynomial I (ZMod p)) R
  have hu : Function.Injective u := IsFractionRing.injective _ _
  obtain ⟨G, hG, hclear, hc⟩ := hp R u hu
  choose l hl hcharts using hc
  obtain ⟨he, he1, he2, he3⟩ := margins hn hi (tower_room hn)
  exact certificate Z N _ hb hd _ _ _ he he1 he2 he3 u hu l hclear hcharts _
    hG hA hl implicitWittTransition (census hn hi hm p inst.out.pos)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
