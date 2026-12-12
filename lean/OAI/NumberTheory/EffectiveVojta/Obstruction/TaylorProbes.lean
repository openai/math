module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeScales
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

/-- Loss affordable at several separate stages. -/
def margin : ℝ := 1 / (4 * g.C)

/-- Low degree per `K` in the glued agreement. -/
def low : ℝ := g.d - 1 / g.C

lemma margin_pos : 0 < g.margin := by unfold margin; have := g.C_pos; positivity

lemma low_nn : 0 ≤ g.low := sub_nonneg.mpr g.hd

lemma low_plus : g.low + 4 * g.margin = g.d := by
  unfold low margin
  rw [show 1 / (4 * g.C) = 1 / 4 * (1 / g.C) by rw [one_div_mul_one_div]]
  ring

/-- Residual weight-degree budget per `K`, allowing amplification on the low side
(`false`). -/
def rate : Bool → ℝ
  | false => g.low + g.margin
  | true => g.C

lemma rate_nn (a : Bool) : 0 ≤ g.rate a := by
  cases a
  · exact add_nonneg g.low_nn g.margin_pos.le
  · exact g.C_pos.le

lemma rate_le (a : Bool) : g.rate a ≤ g.C := by
  cases a
  · refine le_trans ?_ g.hd'
    rw [← g.low_plus, rate]
    apply add_le_add le_rfl
    exact le_mul_of_one_le_left g.margin_pos.le (by norm_num)
  · exact le_rfl

/-- There are just two multipliers (`1` and `m₀`). -/
def plan : Plan g.σ Bool where
  q := fun
    | false => 1
    | true => g.m₀
  K a := g.rate a * g.K
  K_nn a := mul_nonneg (g.rate_nn a) g.K_pos.le

lemma rho_pos : 0 < g.scale.rho := by
  unfold OAI.NumberTheory.ABC.Scale.rho; rw [g.scale_S]; have := g.C_pos; positivity

lemma rho_small : g.scale.rho ≤ 1 / 100 := by
  unfold OAI.NumberTheory.ABC.Scale.rho; rw [g.scale_S]; scl only [g.hC]

lemma q_deg (a : Bool) : ((g.plan.q a).totalDegree : ℝ) ≤ g.C * g.K := by
  cases a
  · change ((1 : MvPolynomial g.σ ℤ).totalDegree : ℝ) ≤ _
    rw [MvPolynomial.totalDegree_one, Nat.cast_zero]
    exact mul_nonneg g.C_pos.le g.K_pos.le
  · exact g.degree

variable (T : ℕ)

/-- Full Taylor depth. -/
def depth : ℕ := J g.scale.rho T

/-- Output Taylor depth. -/
def shallow : ℕ := ⌊g.scale.rho * T⌋₊

abbrev Row := g.plan.Row T (g.depth T)
abbrev Col := Mon g.σ (g.shallow T)
abbrev Deep := Mon g.σ (g.depth T)

/-- Full probes with deeper columns to be used in the simulation. -/
def full (z : g.σ → ℤ) (a : Bool) : Matrix (g.Row T) (g.Deep T) ℤ :=
  g.plan.S T (g.depth T) z a

lemma shallow_le : g.shallow T ≤ g.depth T := by
  apply Nat.floor_mono
  have := g.rho_pos
  gcongr
  exact le_mul_of_one_le_left this.le (by norm_num)

/-- Restricted columns include in deep ones. -/
def inc (c : g.Col T) : g.Deep T := ⟨c.val, c.le.trans (g.shallow_le T)⟩

lemma inc_inj : Function.Injective (g.inc T) :=
  fun _ _ h ↦ Mon.ext (congrArg (fun c : g.Deep T ↦ c.val) h)

lemma depth_le : (g.depth T : ℝ) ≤ 2 * g.scale.rho * T :=
  OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.J_le g.rho_pos.le T

lemma three_depth_le : 3 * g.depth T ≤ T :=
  OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.three_J_le_nat g.rho_pos.le g.rho_small T

/-- Row degree cutoffs. The cost beyond the main rate is bounded by
half the margin. -/
lemma L_le (hT : 0 < T) (a : Bool) :
    (g.plan.L T (g.depth T) a : ℝ) ≤ (g.rate a + g.margin / 2) * g.K * T := by
  let j := g.depth T
  have hcast : (1 : ℝ) ≤ T := by exact_mod_cast hT
  rw [Plan.L, Nat.cast_add]
  have hk : 0 ≤ g.plan.K a := g.plan.K_nn a
  refine le_trans (add_le_add (Nat.ceil_lt_add_one (by positivity)).le le_rfl) ?_
  have htail : 2 * (j : ℝ) * (g.plan.q a).totalDegree + 1 + j ≤ g.margin / 2 * g.K * T := by
    scl unfold [margin, OAI.NumberTheory.ABC.Scale.rho, j] only [g.depth_le T, g.q_deg a,
      g.scale_S, g.hC, g.K_big, hcast]
  change g.rate a * g.K * _ + _ + _ + _ ≤ _
  unfold j at htail
  linear_combination htail

lemma L_bound (hT : 0 < T) (a : Bool) :
    (g.plan.L T (g.depth T) a : ℝ) ≤ g.K ^ 2 * T := by
  refine (g.L_le T hT a).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ g.K_pos.le
  scl unfold [margin] only [g.rate_le a, g.hC, g.K_big]

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
