module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.LateArith
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.CommonQuantitative
import OAI.MathematicalPhysics.NewtonianGravity.NC.Det
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cheap calculus

Two nonlinear operations used throughout the predictor constructions:

* Differentiate by finite differences. `Cheap.fderiv` uses an analytic estimate
  with safe radius and moderate weight; `Cheap.fderiv_cEst` only needs two
  derivatives. The function must already be cheap on cheap inputs near the
  point of interest (an arbitrarily small power-size neighborhood suffices).
* Invert a linear map, given invertibility and a moderate bound on the inverse.

Also, `Late.aEst_of_fiber` transfers fiberwise analytic estimates to the joint
filter, with arbitrarily small power losses on radius and weight.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology Asymptotics FastNormed

variable {κ α : Type} {S : Late κ α}

namespace Late

/-! ## Bounds -/

theorem Moderate.of_isBigO {E F : Type} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {x : α → E} {y : α → F}
    (hy : S.Moderate y) (h : x =O[S.l] y) : S.Moderate x := by
  obtain ⟨C, hC⟩ := h.bound
  exact ((const C).mul hy.norm).of_le hC

theorem Moderate.div {r w : α → ℝ}
    (hw : S.Moderate w) (hr : S.Safe r) :
    S.Moderate (fun a => w a / r a) :=
  (hw.mul hr.moderate_inv).congr (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)

theorem Near.lt_safe {E : Type} [PseudoMetricSpace E] {x y : α → E}
    (h : S.Near x y) {f : α → ℝ} (hf : S.Safe f) :
    ∀ᶠ a in S.l, dist (x a) (y a) < f a :=
  ((h.le_safe ((Safe.const (half_pos zero_lt_one)).mul hf)).and hf.pos).mono fun _ z =>
    z.1.trans_lt (mul_lt_of_lt_one_left z.2 one_half_lt_one)

/-- A sufficiently high negative power beats any fixed power margins. -/
theorem Moderate.eventually_pow {w r : α → ℝ}
    (hw : S.Moderate w) (hr : S.Safe r) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ a in S.l, w a * (S.L a ^ n)⁻¹ < r a := by
  obtain ⟨d, hd⟩ := hw
  obtain ⟨c, hc⟩ := hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (d - c))]
    with n hn
  filter_upwards [hd, hc, S.tendsto_L.eventually (eventually_gt_atTop 1)]
    with a ha hca hone
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha)
    (inv_nonneg.mpr (_root_.pow_pos (S.L_pos a) n).le)).trans_lt ?_
  rw [← Real.rpow_natCast, ← Real.rpow_neg (S.L_pos a).le, ← Real.rpow_add (S.L_pos a)]
  exact (Real.rpow_lt_rpow_of_exponent_lt hone (sub_lt_comm.mp hn)).trans_le hca

/-! ## Analytic and smooth estimates -/

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y : α → E} {f : α → E → F} {r w : α → ℝ}

/-- Joint analytic estimate from fiberwise estimates with slack. The
constants in the fiberwise estimates need not be uniform. -/
theorem aEst_of_fiber {s v : α → ℝ}
    (h : ∀ᶠ k in S.outer, AEst (S.fiber k) x r f w)
    (hs : ∀ᶠ a in S.l, 0 < s a)
    (hr : ∀ᶠ k in S.outer, s =o[S.fiber k] r)
    (hw : ∀ᶠ k in S.outer, w =o[S.fiber k] v) :
    AEst S.l x s f v := by
  refine ⟨hs, 1, zero_lt_one, 1, zero_lt_one, S.eventually_l.mpr ?_⟩
  filter_upwards [h, hr, hw] with k he hr' hw'
  obtain ⟨d, hd, C, hC, hb⟩ := he.bound
  filter_upwards [hb, hr'.bound hd, hw'.bound (inv_pos.mpr hC), he.pos]
    with a hba hra hwa hp
  rw [one_mul, one_mul]
  rw [Real.norm_of_nonneg hp.le] at hra
  exact (hba.shrink ((le_abs_self _).trans hra)).mono ((le_inv_mul_iff₀ hC).mp hwa)

theorem isLittleO_pow_fiber (S : Late κ α) (k : κ) {a b : ℝ} (h : a < b) :
    (fun z => S.L z ^ a) =o[S.fiber k] (fun z => S.L z ^ b) := by
  apply Asymptotics.isLittleO_of_tendsto (fun z hz => ((S.pow_pos z b).ne' hz).elim)
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (S.tendsto_L_fiber k)).congr ?_
  intro z
  rw [Function.comp_apply, neg_sub, Real.rpow_sub (S.L_pos z)]

theorem aEst_of_fiber_pow {d d' m m' : ℝ}
    (h : ∀ᶠ k in S.outer,
      AEst (S.fiber k) x (fun a => S.L a ^ d) f (fun a => S.L a ^ m))
    (hd : d' < d) (hm : m < m') :
    AEst S.l x (fun a => S.L a ^ d') f (fun a => S.L a ^ m') :=
  aEst_of_fiber h (Eventually.of_forall fun a => S.pow_pos a d')
    (Eventually.of_forall fun k => S.isLittleO_pow_fiber k hd)
    (Eventually.of_forall fun k => S.isLittleO_pow_fiber k hm)

/-- Agreement up to arbitrary power precision persists under smooth maps
with adequate bounds. -/
theorem Near.cMov (h : S.Near x y) {k : ℕ}
    (he : CMov k S.l x r f w) (hk : 1 ≤ k) (hr : S.Safe r) (hw : S.Moderate w) :
    S.Near (fun a => f a (x a)) (fun a => f a (y a)) := by
  obtain ⟨d, hd, C, _, hb⟩ := he.lip hk
  refine h.of_le_mul (((Moderate.const C).mul hw.norm).div hr) ?_
  filter_upwards [hb, h.symm.lt_safe ((Safe.const hd).mul hr)] with a hba ha
  exact hba _ (Metric.mem_ball_self (dist_nonneg.trans_lt ha)) _ ha

theorem Near.aEst (h : S.Near x y)
    (he : AEst S.l x r f w) (hr : S.Safe r) (hw : S.Moderate w) :
    S.Near (fun a => f a (x a)) (fun a => f a (y a)) :=
  h.cMov (he.cEst 1).mov le_rfl hr hw

/-- Quadratic remainder on a safe radius. -/
theorem quadratic_of_cEst (he : CEst 2 S.l x r f w) (hr : S.Safe r) (hw : S.Moderate w) :
    ∃ s M, S.Safe s ∧ S.Moderate M ∧ ∀ᶠ a in S.l, ∀ v, ‖v‖ < s a →
      ‖f a (x a + v) - f a (x a) - fderiv ℝ (f a) (x a) v‖ ≤ M a * ‖v‖ ^ 2 := by
  obtain ⟨d, hd, C, _, hb⟩ := he.bound_ball
  refine ⟨_, _, (Safe.const hd).mul hr,
    ((Moderate.const C).mul hw.norm).div (hr.mul hr), ?_⟩
  filter_upwards [hb, hr.pos] with a ha hp v hv
  refine norm_sub_linear_le (fun y hy => ⟨(ha y hy).contDiffAt,
    (le_div_iff₀ (mul_pos hp hp)).mpr ?_⟩) hv
  have h := (ha y hy).bound 2 le_rfl
  rw [abs_of_pos hp, sq] at h
  exact h

/-- Stability of inversion even if the map itself is not moderate; the
inverse must be moderate. -/
theorem Near.clm_inverse [CompleteSpace E] {A B : α → E →L[ℝ] F}
    (h : S.Near A B) (hi : ∀ᶠ a in S.l, (A a).IsInvertible)
    (hm : S.Moderate (fun a => (A a).inverse)) :
    (∀ᶠ a in S.l, (B a).IsInvertible) ∧
    S.Near (fun a => (A a).inverse) (fun a => (B a).inverse) := by
  have hs := (h.tiny.mul_left hm.norm).le_safe (Safe.const (half_pos zero_lt_one))
  have hj := (hi.and hs).mono fun a z =>
    inverse_bound z.1 le_rfl ((le_abs_self _).trans z.2)
  refine ⟨hj.mono fun _ z => z.1,
    h.of_le_mul ((Moderate.const (2 : ℝ)).mul (hm.norm.mul hm.norm)) (hj.mono ?_)⟩
  intro a ha
  rw [← sq]
  exact ha.2.2

end Late

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
  {x : α → E} {f : α → E → F} {r w : α → ℝ}

namespace Cheap

/-! ## Differentiation -/

/-- Jacobian computation given just a quadratic remainder estimate.

Use finite differences with step a sufficiently high negative power
of L (depending on target precision but independent of late choices). -/
theorem jac (hx : Cheap S x) {A : α → E →L[ℝ] F}
    (he : ∀ᶠ a in S.l, ∀ v, ‖v‖ < r a →
      ‖f a (x a + v) - f a (x a) - A a v‖ ≤ w a * ‖v‖ ^ 2)
    (hr : S.Safe r) (hw : S.Moderate w)
    (d : ℝ) (h : ∀ y, Cheap S y →
      (∀ᶠ a in S.l, dist (y a) (x a) ≤ S.L a ^ d) → Cheap S (fun a => f a (y a))) :
    Cheap S A := by
  refine clm fun z hz => of_approx fun p => ?_
  have hm := hz.moderate.norm
  obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := (((hm.eventually_pow hr).and
    (hm.eventually_pow (.rpow d))).and
    ((hw.mul (hm.mul hm)).eventually_pow (.rpow (-p)))).exists
  let t := fun a => (S.L a ^ n)⁻¹
  have ht (a) : 0 < t a := inv_pos.mpr (pow_pos (S.L_pos a) n)
  have nv (a) : ‖t a • z a‖ = ‖z a‖ * (S.L a ^ n)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (ht a).le, mul_comm]
  have ct : Cheap S t := (L.pow n).inv <|
    (Late.Safe.const zero_lt_one).mono (Eventually.of_forall fun a =>
      (one_le_pow₀ (S.one_le_L a)).trans (le_abs_self _))
  have c₀ := h _ hx (Eventually.of_forall fun a =>
    (dist_self _).trans_le (S.pow_pos a d).le)
  have c₁ := h _ (hx.add (ct.smul hz)) (h₂.mono fun a ha =>
    ((dist_self_add_left ..).trans (nv a)).trans_le ha.le)
  refine ⟨_, (L.pow n).smul (c₁.sub c₀), ?_⟩
  filter_upwards [he, h₁, h₃] with a hea ha hb
  have hq := dist_slope_le (hea _ ((nv a).trans_lt ha)) (ht a)
  dsimp only [t] at hq
  rw [inv_inv, sq] at hq
  exact hq.trans hb.le

theorem fderiv_cEst (hx : Cheap S x)
    (he : CEst 2 S.l x r f w) (hr : S.Safe r) (hw : S.Moderate w)
    (d : ℝ) (h : ∀ y, Cheap S y →
      (∀ᶠ a in S.l, dist (y a) (x a) ≤ S.L a ^ d) → Cheap S (fun a => f a (y a))) :
    Cheap S (fun a => fderiv ℝ (f a) (x a)) := by
  obtain ⟨_, _, hs, hm, hq⟩ := Late.quadratic_of_cEst he hr hw
  exact hx.jac hq hs hm d h

protected theorem fderiv (hx : Cheap S x)
    (he : AEst S.l x r f w) (hr : S.Safe r) (hw : S.Moderate w)
    (d : ℝ) (h : ∀ y, Cheap S y →
      (∀ᶠ a in S.l, dist (y a) (x a) ≤ S.L a ^ d) → Cheap S (fun a => f a (y a))) :
    Cheap S (fun a => fderiv ℝ (f a) (x a)) :=
  hx.fderiv_cEst (he.cEst 2) hr hw d h

/-! ## Inverse -/

@[nc] theorem clm_inverse {A : α → E →L[ℝ] F} (hA : Cheap S A)
    (hi : ∀ᶠ a in S.l, (A a).IsInvertible)
    (hm : S.Moderate (fun a => (A a).inverse)) :
    Cheap S (fun a => (A a).inverse) := by
  obtain ⟨B, hB, he⟩ := hA.shadow
  have := Coord.finiteDimensional E
  have := FiniteDimensional.complete ℝ E
  obtain ⟨hb, he'⟩ := he.clm_inverse hi hm
  refine of_shadow hm (fun p hp => ?_) he'
  filter_upwards [hB p hp, S.eventually_l.mp hb, (hm.near he').norm.fiber]
    with k hk hik hmk using hk.inverse hik hmk

@[nc 1100] theorem clm_inverse_const {A : E →L[ℝ] F}
    (hA : Cheap S (fun _ => A)) : Cheap S (fun _ => A.inverse) := by
  by_cases hi : A.IsInvertible
  · exact hA.clm_inverse (Eventually.of_forall fun _ => hi) (.const _)
  · rw [ContinuousLinearMap.inverse_of_not_isInvertible hi]
    exact zero

@[nc] theorem cle_symm {A : α → E ≃L[ℝ] F}
    (hA : Cheap S (fun a => (A a).toContinuousLinearMap))
    (hm : S.Moderate (fun a => (A a).symm.toContinuousLinearMap)) :
    Cheap S (fun a => (A a).symm.toContinuousLinearMap) := by
  have he := Eventually.of_forall (f := S.l)
    (fun a => ContinuousLinearMap.inverse_equiv (A a))
  exact (hA.clm_inverse (Eventually.of_forall fun _ => ⟨_, rfl⟩)
    (hm.congr (EventuallyEq.symm he))).congr he

/-! ## Determinants -/

private theorem prod_aux {ι : Type} {s : Finset ι} {f : α → ι → ℝ}
    (h : ∀ i, Cheap S (fun a => f a i)) :
    Cheap S (fun a => ∏ i ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one.congr (Eventually.of_forall fun _ => Finset.prod_empty.symm)
  | @insert i s hi ih =>
    exact ((h i).mul ih).congr (Eventually.of_forall fun _ => (Finset.prod_insert hi).symm)

@[nc] theorem det {A : α → E →L[ℝ] E} (hA : Cheap S A) :
    Cheap S (fun a => (A a).det) := by
  let b := Coord.basis E
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply',
    LinearMap.toMatrix_apply]
  refine sum fun σ _ => mul (intCast (Free.const _) (.const _)) (prod_aux fun i => ?_)
  refine ((hA.clm_apply (basis i)).coord (σ i)).congr (Eventually.of_forall fun a => ?_)
  rfl

end Cheap
end OAI.MathematicalPhysics.NewtonianGravity.NC
