module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Scenario
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import OAI.Analysis.AsymptoticField.SlackFactors
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Attr

/-!
# Costs in the layer regime

We introduce a soft margin, M. Typeclass `Rich p M` expresses a basic
set of scale comparisons at a particular point in the sequence. In
its presence the rules here let tropical automation solve many budget
inequalities.

We also give a tool for paying higher derivatives of an error by
interpolation from its size (retaining a comparison gain).
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer
open Analysis.AsymptoticField

/-- Used locally with a particular choice of margin `M` (the out-parameter
annotation helps automation finding scale inequalities). -/
class Rich (p : Param) (M : outParam ℝ) : Prop where
  G : 2 ≤ p.G ^ (1e-30 : ℝ)
  logV : Real.log p.V ≤ p.G ^ (1e-30 : ℝ)
  κ : p.G ≤ p.κ ^ (1e-30 : ℝ)
  M_one : 1 ≤ M
  P : p.P ≤ M ^ (1e-30 : ℝ)
  Rf : M ≤ p.Rf ^ (1e-30 : ℝ)
  S : p.Rf ≤ p.S ^ (1e-30 : ℝ)
  A : p.A ≤ p.S ^ (1e-30 : ℝ)

namespace Scales

variable [Scale] {p : RepresentativeSequence Param}

open Filter in
lemma huge_G_pow (hp : Scales p) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    Ev i, C ≤ (p i).G ^ a :=
  ((tendsto_rpow_atTop ha).comp (tendsto_atTop.2 hp.huge_G)).eventually (eventually_ge_atTop C)

lemma G_pow (hp : Scales p) (a : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Ev i, ((p i).G ^ a)^n ≤ (p i).κ ^ b := by
  let q := max (a * n) 1
  have hq : 0 < q := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [hp.G_κ (b/q) (div_pos hb hq)] with i hg
  rw [← Real.rpow_mul_natCast (p i).G_pos.le]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le
    (le_trans (by norm_num) (p i).two_G) (le_max_left _ 1)) ?_
  exact (Real.rpow_le_rpow (p i).G_pos.le hg hq.le).trans_eq (by
    rw [← Real.rpow_mul (p i).κ_pos.le, div_mul_cancel₀ _ hq.ne'])

lemma rich_pow (hp : Scales p) (a : ℝ) (ha : 0 < a) : Ev i, Rich (p i) (scalePower a i) := by
  let d : ℝ := 1e-30
  have hd : 0 < d := by unfold d; norm_num
  filter_upwards [hp.huge_G_pow hd 2, hp.logV_G d hd, hp.G_κ d hd,
    SoftCost.le hp.P (mul_pos ha hd),
    hp.n_Rf (d / a) (div_pos hd ha), hp.Rf_S d hd, hp.A_S d hd] with i hg hv hk hp hr hs hA
  refine ⟨hg, hv, hk, one_le_scalePower ha.le _, ?_, ?_, hs, hA⟩
  · exact hp.trans_eq (Real.rpow_mul (Scale.pos i).le a d)
  · have := Real.rpow_le_rpow (Scale.pos i).le hr ha.le
    rwa [← Real.rpow_mul (p i).Rf_pos.le, div_mul_cancel₀ d ha.ne'] at this

lemma rich (hp : Scales p) : Ev i, Rich (p i) (Scale.n i : ℝ) := by
  simpa only [scalePower_one] using hp.rich_pow 1 zero_lt_one

/-- Having incurred some soft costs, one can introduce an additional soft
margin to witness all the needed scale separations. -/
lemma wallet (hp : Scales p) {K : RepresentativeSequence ℝ} (h : K ≼ 1) :
    ∃ M : RepresentativeSequence ℝ, M ≼ 1 ∧ Ev i, Rich (p i) (M i) ∧ |K i| ≤ M i ^ (1e-30 : ℝ) := by
  obtain ⟨M, hm, hd⟩ := exists_slack (fun i m => Rich (p i) m ∧ |K i| ≤ m ^ (1e-30 : ℝ))
    (fun e he => by
      filter_upwards [hp.rich_pow e he,
        SoftCost.abs_le h (mul_pos he (by norm_num : (0:ℝ) < 1e-30))] with i hr hk
      exact ⟨hr, hk.trans_eq (Real.rpow_mul (Scale.pos i).le _ _)⟩)
  exact ⟨M, hm.growth, hd⟩

lemma eps_pow (hp : Scales p) {a b : ℝ} (h : a < b) (c : ℝ) :
    Ev i, (p i).eps b ≤ (p i).eps a ^ c := by
  filter_upwards [hp.huge_G_pow (sub_pos.mpr h) c] with i hg
  rw [Real.rpow_sub (p i).G_pos] at hg
  rw [Param.eps, Param.eps, ← Real.exp_mul, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact (le_div_iff₀' (by positivity)).mp hg

end Scales

namespace Rich

variable (p : Param) {M : ℝ} [r : Rich p M]

include r

private lemma gain {a b : ℝ} (h : a + 0.001 ≤ b) :
    p.G ^ a ≤ 1e-30 * p.G ^ b := by
  rw [← div_le_iff₀' (show (0:ℝ) < 1e-30 by norm_num), div_eq_mul_inv]
  calc
    p.G ^ a * (1e-30:ℝ)⁻¹ ≤ p.G ^ a * (p.G ^ (1e-30 : ℝ)) ^ 100 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) r.G 100)
    _ = p.G ^ (a + (1e-30 : ℝ) * ↑(100:ℕ)) := by
      rw [Real.rpow_add p.G_pos, Real.rpow_mul_natCast p.G_pos.le]
    _ ≤ p.G ^ b := Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) p.two_G)
      (le_trans (add_le_add le_rfl (by norm_num)) h)

lemma eps_one : p.eps 1 ^ (1e-30 : ℝ) ≤ p.V⁻¹ := by
  rw [← Real.exp_log p.V_pos, ← Real.exp_neg, Param.eps, ← Real.exp_mul, neg_mul, Real.exp_le_exp,
    neg_le_neg_iff, mul_comm]
  exact r.logV.trans (gain p (by norm_num))

lemma eps_gap {a b : ℝ} (h : a + 0.001 ≤ b) : p.eps b ^ (1e-30 : ℝ) ≤ p.eps a := by
  unfold Param.eps
  rw [← Real.exp_mul, neg_mul, Real.exp_le_exp, neg_le_neg_iff, mul_comm]
  exact gain p h

end Rich

/-! ## Pointwise, for tropical automation -/

open Trop

namespace Rich

variable (p : Param) {M : ℝ} [r : Rich p M]
include r

@[trop_rule]
lemma cost_G : Trigger p.G (0 < p.G ∧ 2 ≤ p.G ^ (1e-30 : ℝ)) :=
  ⟨p.G_pos, r.G⟩

@[trop_rule]
lemma cost_κ : Trigger p.κ (0 < p.κ ∧ p.G ≤ p.κ ^ (1e-30 : ℝ)) :=
  ⟨p.κ_pos, r.κ⟩

@[trop_rule]
lemma cash : Trigger p.P (p.κ ≤ p.P ∧ 0 < M ∧ p.P ≤ M ^ (1e-30 : ℝ)) :=
  ⟨p.κ_P, zero_lt_one.trans_le r.M_one, r.P⟩

@[trop_rule]
lemma cost_Rf : Trigger p.Rf
    (0 < p.Rf ∧ M ≤ p.Rf ^ (1e-30 : ℝ) ∧ p.P ≤ p.Rf) :=
  ⟨p.Rf_pos, r.Rf, p.P_Rf⟩

@[trop_rule]
lemma cost_S : Trigger p.S (0 < p.S ∧ p.Rf ≤ p.S ^ (1e-30 : ℝ)) :=
  ⟨p.S_pos, r.S⟩

@[trop_rule]
lemma cost_A : Trigger p.A (1 ≤ p.A ∧ p.A ≤ p.S ^ (1e-30 : ℝ)) :=
  ⟨p.one_A, r.A⟩

omit r in
@[trop_rule]
lemma cost_V : Trigger p.V (0 < p.V ∧ p.S ≤ p.V ^ (0.0001 : ℝ)) :=
  ⟨p.V_pos, p.S_Vpow⟩

@[trop_rule]
lemma cost_logV : Trigger (Real.log p.V) (0 < Real.log p.V ∧ Real.log p.V ≤ p.G ^ (1e-30 : ℝ)) :=
  ⟨Real.log_pos (lt_of_lt_of_le (by norm_num) p.two_V), r.logV⟩

omit r in
@[trop_rule]
lemma cost_gamma : Trigger p.gamma (0 < p.gamma ∧ p.gamma ≤ Real.log p.V) := by
  refine ⟨p.gamma_pos, ?_⟩
  apply (sub_le_self _ (Real.log_nonneg (le_trans (by norm_num) p.two_Rf))).trans
  exact mul_le_of_le_one_left (Real.log_nonneg (le_trans (by norm_num) p.two_V)) (by norm_num)

@[trop_rule]
lemma eps₁ : Trigger (p.eps 1) (p.eps 1 ^ (1e-30 : ℝ) ≤ p.V⁻¹) := eps_one p

end Rich

namespace Rich

-- Error thresholds in decreasing order: each very small compared
-- with the previous. Give individual rules for automation.
local macro "threshold " name:ident a:num b:num : command =>
  `(@[trop_rule] lemma $name (p : Param) {M : ℝ} [Rich p M] :
      Trigger (p.eps $b) (p.eps $b ^ (1e-30 : ℝ) ≤ p.eps $a) :=
    eps_gap p (by norm_num))

threshold step2 1 2
threshold step3 2 3
threshold step4 3 4
threshold step5 4 5
threshold step6 5 6
threshold step7 6 7
threshold step8 7 8
threshold step9 8 9
threshold step10 9 10
threshold step12 10 12
threshold step15 12 15
threshold step20 15 20
threshold step25 20 25
threshold step30 25 30
threshold step40 30 40

end Rich

namespace Param
variable (p : Param)

@[trop_rule]
lemma cost_eps (a : ℝ) : Trigger (p.eps a) (0 < p.eps a) := p.eps_pos _

/-- Cite this (or an analogous fact) to activate the rule for the margin M
when only lower scales are involved. -/
lemma cash {M} [h : Rich p M] : p.P ≤ M ^ (1e-30 : ℝ) := h.P

@[trop_rule]
lemma geom_eq : p.geom = p.G ^ (0.001 : ℝ) := rfl

@[trop_rule]
lemma cap_eq : p.cap = p.G ^ (10 : ℝ) := rfl

@[trop_rule]
lemma factor_eq : p.factor = (p.eps 5)⁻¹ := rfl

@[trop_rule]
lemma step_true : p.step true = p.eps 5 := rfl

@[trop_rule]
lemma d_euler (t : ℝ) : p.d .euler t = p.V ^ (-0.5 : ℝ) := rfl

@[trop_rule]
lemma d_visc (t : ℝ) : p.d .visc t = (p.V * p.R t ^ 2)⁻¹ := rfl

@[trop_rule]
lemma nu_visc : p.nu .visc = (p.V ^ 2)⁻¹ := rfl

@[trop_rule]
lemma eps_cap : p.eps 10 = Real.exp (-p.cap) := rfl

attribute [trop_rule] R_zero R_one R_ts

lemma range {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    p.Rf ≤ p.R t ∧ p.R t ≤ p.V ^ (0.68 : ℝ) :=
  ⟨p.Rf_R ht.2, p.R_Vi ht.1⟩

lemma rangeI {f : Fluid} {t : ℝ} (ht : t ∈ p.I f) :
    p.Rf ≤ p.R t ∧ p.R t ≤ p.V ^ (0.68 : ℝ) :=
  p.range (p.I_subset _ ht)

lemma early {t : ℝ} (ht : t ∈ Set.Icc 0 p.ts) :
    p.S ≤ p.R t ∧ p.R t ≤ p.V ^ (0.68 : ℝ) :=
  ⟨p.S_R ht.2, p.R_Vi ht.1⟩

lemma late {t : ℝ} (ht : t ∈ Set.Icc p.ts 1) :
    p.Rf ≤ p.R t ∧ p.R t ≤ p.S :=
  ⟨p.Rf_R ht.2, p.R_S ht.1⟩

end Param

/-!
## Trading one derivative for endpoint errors

Two kinds of accuracy:
* on the actual graph fields we want gains at power-law scale;
* in their local spectral description we have exponentially tiny tails.

For both, we can interpolate from the sup norm, keeping a small fraction
of accuracy, and losing just one derivative. We use a fraction ≤ 1/100
so in comparing wave coefficients we can simultaneously retain
the requested fraction 0.96 *of the amplitude weighting*.
-/

open Metric

lemma interpShare_pos (k : ℕ) : 0 < interpShare k := by
  unfold interpShare
  positivity

private lemma share_le (k : ℕ) : interpShare k ≤ 0.01 :=
  div_le_self (by norm_num) (by linarith [(k.cast_nonneg (α := ℝ))])

lemma carrier_fraction (k : ℕ) : 0.96 ≤ 1 - interpShare k := by
  linarith [share_le k]

/-- Use `k+1` derivatives and a sup approximation. -/
lemma interp_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {r : ℝ} {f : E → F} {x : E} {A ε : ℝ}
    (hf : JetBoundOn (k+1) 1 r f (closedBall x r) A) (hr : 0 < r)
    (h : ∀ y ∈ closedBall x r, ‖f y‖ ≤ ε) :
    JetBoundAt k 1 r f x (interpCost 1 ^ (k+1) *
      (ε ^ interpShare k * A ^ (1 - interpShare k))) := by
  have hi : (k : ℝ) ≤ (1 - interpShare k) * ↑(k+1 : ℕ) := by
    push_cast
    rw [sub_mul, interpShare, div_mul_cancel₀ _ (by positivity)]
    linarith
  simpa only [sub_sub_cancel] using hf.interp hr h
    ((by norm_num : (0:ℝ) ≤ 0.96).trans (carrier_fraction k))
    (sub_le_self _ (interpShare_pos k).le) hi

/-- Cost in the scaled jets with buffer 1/10. -/
def tradeCost (k : ℕ) : ℝ := 10 ^ k * interpCost 1 ^ (k+1)

lemma tradeCost_nonneg (k : ℕ) : 0 ≤ tradeCost k := by
  have := interpCost_pos 1
  unfold tradeCost
  positivity

lemma DJetOn.trade {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {d : ℝ} {f : R3 → E} {s : Set R3} {A ε : ℝ} {x : R3}
    (h : DJetOn (k+1) d f s A) (he : 0 ≤ ε)
    (hs : ∀ y ∈ s, ‖f y‖ ≤ ε * A)
    (hx : ∀ y, ‖y‖ ≤ 0.1 → x + vertScale d y ∈ s) :
    DJetAt k d f x (tradeCost k * A * ε ^ interpShare k) := by
  have hj : JetBoundOn (k+1) 1 0.1 (fun y => f (x + vertScale d y)) (closedBall 0 0.1) A :=
    fun y hy => ((h _ (hx y (mem_closedBall_zero_iff.mp hy))).center).shrink (by norm_num)
  have hi := interp_one hj (by norm_num) (fun y hy => hs _ (hx y (mem_closedBall_zero_iff.mp hy)))
  have hA := (hj _ (mem_closedBall_self (by norm_num))).nonneg
  rw [Real.mul_rpow he hA, mul_assoc (_ ^ interpShare k),
    ← Real.rpow_add_of_nonneg hA (interpShare_pos k).le (by linarith [share_le k]),
    add_sub_cancel, Real.rpow_one, mul_comm _ A] at hi
  rw [tradeCost, mul_assoc, mul_assoc]
  exact (hi.scale (by norm_num)).shrink (by norm_num)

/-- Tiny errors are still tiny after the interpolation. -/
lemma Scales.traded [Scale] {p : RepresentativeSequence Param} (hp : Scales p) (k : ℕ)
    {a b : ℝ} (hab : a < b) :
    Ev i, (p i).eps b ^ interpShare k ≤ (p i).eps a := by
  have h := interpShare_pos k
  filter_upwards [hp.eps_pow hab (interpShare k)⁻¹] with i hi
  refine (Real.rpow_le_rpow ((p i).eps_pos _).le hi h.le).trans_eq ?_
  rw [← Real.rpow_mul ((p i).eps_pos _).le, inv_mul_cancel₀ h.ne', Real.rpow_one]

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
