module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JBound.JBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral

/-!
# Jet calculations in power coordinates
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching

open Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Some quantitative calculus

An integral bound on a compact interval, and estimating the jet from a
horizontal jet and the jet of a vertical derivative.
-/

section

open Filter
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {k : ℕ} {A B c : ℝ} {x : E} {g : F → G}

lemma jb_linear (L : E →L[ℝ] F) (h : JBound k g (L x) A)
    (hc : 1 ≤ c) (hL : ∀ z, ‖L z‖ ≤ c * ‖z‖) :
    JBound k (fun z => g (L z)) x (c^k * A) :=
  have h0 : 0 ≤ c := zero_le_one.trans hc
  ⟨h.cd.comp x L.contDiff.contDiffAt, (jnorm_comp_clm L h.cd).trans
    (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..))
      (max_le hc (L.opNorm_le_bound h0 hL)) k) h.bound (jnorm_nonneg ..) (pow_nonneg h0 k))⟩

lemma jb_affine {y : F} (L : E →L[ℝ] F) (h : JBound k g y A)
    (hc : 1 ≤ c) (hL : ∀ z, ‖L z‖ ≤ c * ‖z‖) :
    JBound k (fun z => g (L (z - x) + y)) x (c^k * A) := by
  let t := y - L x
  have h' : JBound k g (L x + t) A := by rwa [add_sub_cancel]
  have hj : JBound k (fun z => g (z + t)) (L x) A :=
    ⟨h'.cd.comp (f := fun z => z + t) (L x) (contDiffAt_id.add contDiffAt_const),
      (jnorm_comp_add_right ..).le.trans h'.bound⟩
  refine (jb_linear L hj hc hL).congr (.of_forall fun z => ?_)
  beta_reduce
  rw [map_sub, sub_add_eq_add_sub, add_sub_assoc]

lemma jb_affine_one {y : F} (L : E →L[ℝ] F) (h : JBound k g y A)
    (hL : ∀ z, ‖L z‖ ≤ ‖z‖) :
    JBound k (fun z => g (L (z - x) + y)) x A :=
  (jb_affine L h le_rfl (fun z => (hL z).trans (one_mul _).ge)).mono (by rw [one_pow, one_mul])

lemma jb_linear_one (L : E →L[ℝ] F) (h : JBound k g (L x) A)
    (hL : ∀ z, ‖L z‖ ≤ ‖z‖) :
    JBound k (fun z => g (L z)) x A :=
  (jb_linear L h le_rfl (fun z => (hL z).trans (one_mul _).ge)).mono (by rw [one_pow, one_mul])

lemma jb_smul {f : E → ℝ} {g : E → F} (hf : JBound k f x A) (hg : JBound k g x B) :
    JBound k (fun z => f z • g z) x (2^k * A * B) :=
  ⟨hf.cd.smul hg.cd, (jnorm_smul hf.cd hg.cd).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hf.bound (by positivity)) hg.bound
      (jnorm_nonneg ..) (mul_nonneg (by positivity) hf.nonneg))⟩

lemma jb_scale (c : ℝ) {f : E → F} (h : JBound k f x A) :
    JBound k (fun z => c • f z) x (|c| * A) :=
  ⟨h.cd.const_smul c, (jnorm_const_smul c h.cd).le.trans
    (mul_le_mul_of_nonneg_left h.bound (abs_nonneg c))⟩

open MeasureTheory

lemma jb_interval {a b : ℝ} {g : E → ℝ → F} {M : ℝ → ℝ}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ k (Function.uncurry g) (x, t))
    (hM : ∀ t ∈ uIcc a b, jnorm k (fun z => g z t) x ≤ M t)
    (hi : IntegrableOn M (uIcc a b)) :
    JBound k (fun z => ∫ t in a..b, g z t) x (∫ t in uIcc a b, M t) := by
  have H : JBound k (fun z => ∫ t in uIcc a b, g z t) x (∫ t in uIcc a b, M t) := by
    refine ⟨contDiffAt_setIntegral_compact isCompact_uIcc h (by simp),
      jnorm_le_iff.mpr fun j hj => ?_⟩
    rw [iteratedFDeriv_setIntegral_compact isCompact_uIcc
      (fun t ht => (h t ht).of_le (Nat.cast_le.mpr hj))]
    exact norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_uIcc).mono fun t ht =>
      (iteratedFDeriv_le_jnorm hj).trans (hM t ht))
  rcases le_total a b with hab|hab
  · refine H.congr (.of_forall fun z => ?_)
    beta_reduce
    rw [intervalIntegral.integral_of_le hab, uIcc_of_le hab, integral_Icc_eq_integral_Ioc]
  · refine H.neg.congr (.of_forall fun z => ?_)
    beta_reduce
    rw [intervalIntegral.integral_of_ge hab, uIcc_of_ge hab, integral_Icc_eq_integral_Ioc]

lemma jb_interval_unit {g : E → ℝ → F}
    (h : ∀ t ∈ Icc 0 1, ContDiffAt ℝ k (Function.uncurry g) (x, t))
    (hM : ∀ t ∈ Icc 0 1, jnorm k (fun z => g z t) x ≤ A) :
    JBound k (fun z => ∫ t in (0:ℝ)..1, g z t) x A :=
  (jb_interval (M := fun _ => A) (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])
    (continuousOn_const.integrableOn_compact isCompact_uIcc)).mono
      (by rw [uIcc_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const, sub_zero, one_smul])

/-- Scale the vertical variable. -/
def dyadic (r : ℝ) : ℝ × E →L[ℝ] ℝ × E :=
  (r • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ..)

lemma dyadic_apply (r : ℝ) (z : ℝ × E) :
    dyadic r z = (r * z.1, z.2) := rfl

lemma dyadic_bound {r : ℝ} (hc : 1 ≤ c) (h : |r| ≤ c) (z : ℝ × E) :
    ‖dyadic r z‖ ≤ c * ‖z‖ := by
  rw [dyadic_apply, Prod.norm_mk, norm_mul]
  exact max_le (mul_le_mul h (norm_fst_le z) (norm_nonneg _) (zero_le_one.trans hc))
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) hc))

lemma dyadic_one {r : ℝ} (h : |r| ≤ 1) (z : ℝ × E) : ‖dyadic r z‖ ≤ ‖z‖ :=
  (dyadic_bound le_rfl h z).trans (one_mul _).le

/-- Two jet bounds at a point suffice to bound the full jet: freeze the
vertical variable and control also the vertical derivative `g`. For the
integral formula we use lines `t ↦ L (w,t)` starting on the slice and
ending at the test point `w`; at base point `z` the segment collapses. -/
lemma jb_vertical [CompleteSpace F] {f g : ℝ × E → F} {z : ℝ × E}
    (h : ∀ᶠ w in 𝓝 z, HasDerivAt (fun s => f (s, w.2)) (g w) w.1)
    (hf : JBound k (fun w : ℝ × E => f (z.1, w.2)) z A)
    (hg : JBound k g z B) :
    JBound k f z (A + 2^k * B) := by
  let L (q : (ℝ × E) × ℝ) := (q.2 * (q.1.1 - z.1) + z.1, q.1.2)
  have hL (t : ℝ) : ContDiffAt ℝ k L (z, t) :=
    ((contDiffAt_snd.mul (contDiffAt_fst.fst.sub contDiffAt_const)).add
      contDiffAt_const).prodMk contDiffAt_fst.snd
  have eL (t : ℝ) : L (z, t) = z := by simp only [L, sub_self, mul_zero, zero_add, Prod.mk.eta]
  let I (w : ℝ × E) t := (w.1 - z.1) • g (L (w, t))
  have hi (t) : ContDiffAt ℝ k (Function.uncurry I) (z, t) := by
    have hgc : ContDiffAt ℝ k g (L (z, t)) := by rw [eL]; exact hg.cd
    exact (contDiffAt_fst.fst.sub contDiffAt_const).smul (hgc.comp (z, t) (hL t))
  have hj : JBound k (fun w => ∫ t in (0:ℝ)..1, I w t) z (2^k * B) := by
    refine jb_interval_unit (fun t _ => hi t) (fun t ht => ?_)
    have hb : JBound k (fun w => g (L (w, t))) z B := by
      refine (jb_affine_one (x := z) (dyadic (E := E) t) hg
        (dyadic_one (r := t) (E := E) ((abs_of_nonneg ht.1).trans_le ht.2))).congr
          (.of_forall fun w => congrArg g (Prod.ext rfl (sub_add_cancel w.2 z.2).symm))
    exact (jb_smul JBound.subtract.fst hb).bound.trans (by rw [mul_one])
  refine (hf.add hj).congr ?_
  have he : ∀ᶠ w in 𝓝 z, ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s => f (s, w.2)) (g (L (w, t))) (L (w, t)).1 ∧
      ContinuousAt (Function.uncurry I) (w, t) := by
    refine isCompact_uIcc.eventually_forall_of_forall_eventually (fun t _ => ?_)
    have hl := (hL t).continuousAt.tendsto
    rw [eL] at hl
    exact (hl.eventually h).and (((hi t).eventually (by simp)).mono fun _ hx => hx.continuousAt)
  filter_upwards [he] with w hw
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (L (w, t)))]
  · simp only [L, one_mul, zero_mul, sub_add_cancel, zero_add, Prod.mk.eta, add_sub_cancel]
  · intro t ht
    have hd : HasDerivAt (fun r => (L (w, r)).1) (w.1 - z.1) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (w.1-z.1)).add_const z.1)
    exact (hw t ht).1.scomp t hd
  · exact ContinuousOn.intervalIntegrable fun t ht =>
      ((hw t ht).2.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

end

/-!
## Regularization by a power: pointwise estimate

Given a function on `0 < x` controlled in the dyadic Cᵏ norm,
and its vertical derivative with a loss `x^(-α)`, we pull back
by `x = y^M` for large even M. Not just the values and tangential jets
but full Cᵏ jets are then controlled.
-/

section

open Filter
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k M : ℕ} {α A y : ℝ} {f g : ℝ × E → F} {v : E}

structure PowerOK (k M : ℕ) (α : ℝ) : Prop where
  large : 1 < M
  even : Even M
  nonneg : 0 ≤ α
  gap : (k : ℝ) + 3 ≤ M * (1 - α)

/-- Data at a point of positive depth. `g` represents vertical derivative. -/
structure DyadicJet (k : ℕ) (α : ℝ) (f g : ℝ × E → F) (z : ℝ × E) (A : ℝ) : Prop where
  fn : JBound k (f ∘ dyadic z.1) (1, z.2) A
  grad : JBound k (g ∘ dyadic z.1) (1, z.2) (z.1 ^ (-α) * A)
  deriv : ∀ᶠ w in 𝓝 z, HasDerivAt (fun x => f (x, w.2)) (g w) w.1

lemma PowerOK.pos (h : PowerOK k M α) : 0 < M := Nat.lt_trans Nat.zero_lt_one h.large

lemma PowerOK.root_le (h : PowerOK k M α) (hy : y^M ≤ 1) : |y| ≤ 1 :=
  (pow_le_pow_iff_left₀ (abs_nonneg _) zero_le_one h.pos.ne').mp
    ((h.even.pow_abs y).trans_le (hy.trans (one_pow _).ge))

lemma PowerOK.pays (h : PowerOK k M α) (hy : y^M ≤ 1) (hy' : y ≠ 0) :
    |y|⁻¹ ^ k * |y| ^ (M-1) * (y^M)^(-α) ≤ |y|^2 := by
  have hp := abs_pos.mpr hy'
  rw [← h.even.pow_abs y, ← Real.rpow_natCast_mul hp.le,
    inv_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_neg hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp,
    Nat.cast_sub h.large.le, Nat.cast_one, Nat.cast_ofNat]
  exact Real.rpow_le_rpow_of_exponent_ge hp (h.root_le hy) (by linarith only [h.gap])

def squash (M : ℕ) (z : ℝ × E) : ℝ × E := (z.1 ^ M, z.2)

lemma squash_c {n : ℕ∞ω} : ContDiff ℝ n (squash (E := E) M) :=
  (contDiff_fst.pow _).prodMk contDiff_snd

/-- Vertical derivative after the pullback. -/
def drop (M : ℕ) (g : ℝ × E → F) (z : ℝ × E) : F :=
  ((M : ℝ) * z.1 ^ (M-1)) • g (squash M z)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma squash_deriv {z : ℝ × E}
    (h : HasDerivAt (fun x => f (x, z.2)) (g (squash M z)) (z.1 ^ M)) :
    HasDerivAt (fun y => (f ∘ squash M) (y, z.2)) (drop M g z) z.1 :=
  h.scomp z.1 (hasDerivAt_pow M z.1)

def polyCost (k : ℕ) (p : ℝ → ℝ) : ℝ := max 1 (jnorm k p 1)

lemma polyCost_one (k : ℕ) (p : ℝ → ℝ) : 1 ≤ polyCost k p := le_max_left ..

lemma polyBound {p : ℝ → ℝ} (hp : ContDiffAt ℝ k p 1) (v : E) :
    JBound k (fun z : ℝ × E => p z.1) (1, v) (polyCost k p) :=
  jb_linear_one (x := (1, v)) (g := p) (ContinuousLinearMap.fst ℝ ℝ E) ⟨hp, le_max_right ..⟩ norm_fst_le

lemma squash_comp (M : ℕ) (h : JBound k g (1, v) A) :
    JBound k (g ∘ squash M) (1, v) (jetFactor k (polyCost k (· ^ M)) * A) := by
  refine JBound.comp_center (f := squash M) (g := g) ?_ (0, v) ?_
  · rwa [squash, one_pow]
  · exact ((polyBound (p := (· ^ M)) (contDiffAt_id.pow _) v).prodMk
      (JBound.subtract.snd.mono (polyCost_one ..))).congr (.of_forall fun z => Prod.ext (sub_zero _) rfl)

def dropCost (k M : ℕ) : ℝ :=
  2^k * polyCost k (fun s => (M : ℝ) * s ^ (M-1)) * jetFactor k (polyCost k (· ^ M))

lemma dropCost_nonneg (k M : ℕ) : 0 ≤ dropCost k M :=
  mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans (polyCost_one ..)))
    (jetFactor_pos ..).le

lemma drop_bound_scaled (h : JBound k (g ∘ dyadic (y^M)) (1, v) A) :
    JBound k (drop M g ∘ dyadic y) (1, v) (|y|^(M-1) * (dropCost k M * A)) := by
  have hp := polyBound (k := k) (p := fun s => (M : ℝ) * s ^ (M-1))
    (contDiffAt_const.mul (contDiffAt_id.pow _)) v
  rw [← abs_pow, dropCost, mul_assoc _ (jetFactor _ _)]
  refine (jb_scale _ (jb_smul hp (squash_comp M h))).congr (.of_forall fun z => ?_)
  simp only [Function.comp_apply, drop, squash, dyadic_apply, mul_pow,
    ← smul_assoc, smul_eq_mul]
  rw [mul_left_comm]

lemma DyadicJet.drop_bound (h : DyadicJet k α f g (y^M, v) A)
    (hp : PowerOK k M α) (hy : y^M ≤ 1) (hy' : y ≠ 0) :
    JBound k (drop M g) (y, v) (|y|^2 * (dropCost k M * A)) := by
  have hc := (one_le_inv₀ (abs_pos.mpr hy')).mpr (hp.root_le hy)
  have hs := drop_bound_scaled (y := y) (M := M) h.grad
  rw [← show dyadic y⁻¹ (y, v) = (1, v) from Prod.ext (inv_mul_cancel₀ hy') rfl] at hs
  refine ((jb_linear _ hs hc (dyadic_bound hc (abs_inv _).le)).mono ?_).congr (.of_forall fun z => ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp.pays hy hy')
      (mul_nonneg (dropCost_nonneg ..) h.fn.nonneg))
    dsimp only
    rw [mul_left_comm (dropCost k M) ((y^M)^(-α)), ← mul_assoc, ← mul_assoc]
  · simp only [Function.comp_apply, dyadic_apply, mul_inv_cancel_left₀ hy', Prod.mk.eta]

def liftCost (k M : ℕ) : ℝ := 1 + 2^k * dropCost k M

lemma liftCost_pos (k M : ℕ) : 0 < liftCost k M :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) (dropCost_nonneg ..))

lemma DyadicJet.bound [CompleteSpace F] (h : DyadicJet k α f g (y^M, v) A)
    (hp : PowerOK k M α) (hy : y^M ≤ 1) (hy' : y ≠ 0) :
    JBound k (f ∘ squash M) (y, v) (liftCost k M * A) := by
  rw [liftCost, add_mul, one_mul, mul_assoc]
  refine jb_vertical (g := drop M g) ?_ ?_ ((h.drop_bound hp hy hy').mono
    (mul_le_of_le_one_left (mul_nonneg (dropCost_nonneg ..) h.fn.nonneg)
      (pow_le_one₀ (abs_nonneg _) (hp.root_le hy))))
  · have ht : ContinuousAt (squash M) (y, v) :=
      (squash_c (n := 0)).continuous.continuousAt
    exact (ht.eventually h.deriv).mono fun _ hw => squash_deriv hw
  · refine (jb_affine_one (x := (y, v)) (dyadic (E := E) 0) h.fn
      (dyadic_one (r := 0) (E := E) (by simp))).congr (.of_forall fun z => ?_)
    exact congrArg f (Prod.ext (by
      change y^M = y^M * (0 * _ + 1)
      rw [zero_mul, zero_add, mul_one]) (sub_add_cancel z.2 v).symm)

end

/-!
## Regularization by a power: extension

With uniform dyadic bounds, there is a local Cᵏ extension of the pullback
(on power coordinates of both signs).
-/

section
open SmoothBranching.Extensions

open _root_.Filter
open scoped Topology _root_.ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k M : ℕ} {α A y : ℝ} {f g : ℝ × E → F} {v : E}

structure FadesAt (k : ℕ) (f : ℝ × E → F) (z : ℝ × E) (A : ℝ) : Prop where
  off : z.1 ≠ 0 → JBound k f z (|z.1|^2 * A)
  tip : z.1 = 0 → f z = 0

variable {z : ℝ × E}

lemma FadesAt.val (h : FadesAt k f z A) : ‖f z‖ ≤ |z.1|^2 * A := by
  by_cases hz : z.1 = 0
  · simp [h.tip hz, hz]
  · exact (h.off hz).val

lemma fades_deriv (h : ∀ᶠ w in 𝓝 z, FadesAt k f w A) (hz : z.1 = 0) :
    HasFDerivAt f (0 : _ →L[ℝ] _) z := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  have hm : |z.1| * A < c := by simpa [hz]
  filter_upwards [h, (continuous_fst.abs.mul continuous_const).continuousAt.eventually
    (ge_mem_nhds hm)] with w hw hw'
  rw [h.self_of_nhds.tip hz, zero_apply, sub_zero, sub_zero]
  refine hw.val.trans ?_
  rw [pow_two, mul_right_comm]
  exact mul_le_mul hw' (by simpa only [Prod.fst_sub, hz, sub_zero, Real.norm_eq_abs] using norm_fst_le (w-z))
    (abs_nonneg _) hc.le

lemma fades_smooth (h : ∀ᶠ w in 𝓝 z, FadesAt k f w A) :
    ContDiffAt ℝ k f z := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨_, h.eventually_nhds, fun w hw => ContinuousAt.continuousWithinAt ?_⟩
    change ∀ᶠ w' in 𝓝 w, FadesAt 0 f w' A at hw
    by_cases he : w.1 = 0
    · exact (fades_deriv hw he).continuousAt
    · exact (hw.self_of_nhds.off he).cd.continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fderiv ℝ f, ⟨_, h.eventually_nhds, fun w hw => ?_⟩, ih ?_⟩
    · change ∀ᶠ w' in 𝓝 w, FadesAt (k+1) f w' A at hw
      apply DifferentiableAt.hasFDerivAt
      by_cases he : w.1 = 0
      · exact (fades_deriv hw he).differentiableAt
      · exact (hw.self_of_nhds.off he).cd.differentiableAt (by simp)
    · exact h.eventually_nhds.mono fun w hw =>
        ⟨fun he => (hw.self_of_nhds.off he).der, fun he => (fades_deriv hw he).fderiv⟩

open MeasureTheory

private lemma tip_primitive [CompleteSpace F]
    (hg : ContDiffAt ℝ k g (0, v))
    (hf : ∀ᶠ w in 𝓝 ((0:ℝ), v), 0 < w.1 →
      ContDiffAt ℝ k f w ∧ HasDerivAt (fun y => f (y, w.2)) (g w) w.1)
    (he : ∀ y w, f (|y|, w) = f (y, w))
    (ho : ∀ y w, g (-y, w) = -g (y, w)) :
    ∃ p : ℝ × E → F, ContDiffAt ℝ k p (0, v) ∧
      ∀ᶠ w in 𝓝 ((0:ℝ), v), w.1 ≠ 0 → p w = f w := by
  obtain ⟨s, hs, t, ht, sub⟩ := mem_nhds_prod_iff.mp ((hg.eventually (by simp)).and hf)
  obtain ⟨c, hc, hcs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  have hsub {y : ℝ} {w : E} (hy : y ∈ Icc 0 c) (hw : w ∈ t) :
      ContDiffAt ℝ k g (y, w) ∧ (0 < y →
        ContDiffAt ℝ k f (y, w) ∧ HasDerivAt (fun r => f (r, w)) (g (y, w)) y) :=
    sub (show (y, w) ∈ s ×ˢ t from
      ⟨hcs (by simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hy.1] using hy.2),
       hw⟩)
  have hz : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc.le⟩
  have hc' : c ∈ Icc 0 c := ⟨hc.le, le_rfl⟩
  -- Substitute f on the slice at c, plus differences of P. This is Cᵏ
  -- and even. FTC to verify equality needed only away from zero.
  let P (z : ℝ × E) := ∫ y in (0:ℝ)..z.1, g (y, z.2)
  have hP {y} (hy : y ∈ Icc 0 c) : ContDiffAt ℝ k P (y, v) :=
    ContDiffAt.integral (r₀ := fun q => g (q.2, q.1.2)) contDiffAt_const contDiffAt_fst
      (fun r hr => (hsub (uIcc_subset_Icc hz hy hr) (mem_of_mem_nhds ht)).1.comp
        (f := fun q => (q.2, q.1.2)) ((y, v), r) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) (by simp)
  have hpabs (y w) : P (|y|, w) = P (y, w) := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]
    rw [abs_of_nonpos hy]
    have h := intervalIntegral.integral_comp_neg (a := y) (b := 0) (fun r => g (r, w))
    simp only [ho, neg_zero, intervalIntegral.integral_neg] at h
    exact h.symm.trans (intervalIntegral.integral_symm y 0).symm
  refine ⟨fun z => f (c, z.2) - (P (c, z.2) - P z), ?_, ?_⟩
  · have hh : ContDiffAt ℝ k (fun z : ℝ × E => (c, z.2)) (0, v) :=
      contDiffAt_const.prodMk contDiffAt_snd
    exact (((hsub hc' (mem_of_mem_nhds ht)).2 hc).1.comp
      (f := fun z => (c, z.2)) ((0:ℝ), v) hh).sub
        (((hP hc').comp (f := fun z => (c, z.2)) ((0:ℝ), v) hh).sub (hP hz))
  · have small : |((0:ℝ), v).1| < c := by simpa
    filter_upwards [continuous_fst.abs.continuousAt.eventually (ge_mem_nhds small),
      continuous_snd.continuousAt ht] with w hw hw' hw0
    have hi {a b} (ha : a ∈ Icc 0 c) (hb : b ∈ Icc 0 c) :
        IntervalIntegrable (fun r => g (r, w.2)) volume a b :=
      ContinuousOn.intervalIntegrable fun r hr =>
        ((hsub (uIcc_subset_Icc ha hb hr) hw').1.continuousAt.comp (f := fun r => (r, w.2))
          (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    have hy : |w.1| ∈ Icc 0 c := ⟨abs_nonneg _, hw⟩
    have e : P (c, w.2) - P (|w.1|, w.2) = f (c, w.2) - f (|w.1|, w.2) := by
      refine (intervalIntegral.integral_interval_sub_left (hi hz hc') (hi hz hy)).trans
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r => f (r, w.2)) (fun r hr => ?_) (hi hy hc'))
      have hr' := (hsub (uIcc_subset_Icc hy hc' hr) hw').2
      rw [uIcc_of_le hy.2] at hr
      exact (hr' ((abs_pos.mpr hw0).trans_le hr.1)).2
    rw [hpabs, he, Prod.mk.eta] at e
    rw [e, sub_sub_cancel]

lemma PowerOK.extension [CompleteSpace F] (hp : PowerOK k M α)
    (h : ∀ᶠ z in 𝓝 ((0:ℝ), v), 0 < z.1 → DyadicJet k α f g z A) :
    ∃ p : ℝ × E → F, ContDiffAt ℝ k p (0, v) ∧
      ∀ᶠ w in 𝓝 ((0:ℝ), v), w.1 ≠ 0 → p w = f (squash M w) := by
  have ht : Tendsto (squash M) (𝓝 (0, v)) (𝓝 (0, v)) := by
    have hc := (squash_c (n := 0) (M := M)).continuous.tendsto (0, v)
    rwa [squash, zero_pow hp.pos.ne'] at hc
  have he := ht.eventually (h.and (continuous_fst.continuousAt.eventually (ge_mem_nhds
    (show ((0:ℝ), v).1 < 1 from zero_lt_one))))
  refine tip_primitive (f := f ∘ squash M) (g := drop M g) ?_ ?_ ?_ ?_
  · apply fades_smooth (A := dropCost k M * A)
    exact he.mono fun w hw =>
      ⟨fun h0 => DyadicJet.drop_bound (hw.1 (hp.even.pow_pos h0)) hp hw.2 h0,
        fun h0 => by rw [drop, h0, zero_pow (Nat.sub_pos_of_lt hp.large).ne', mul_zero, zero_smul]⟩
  · refine he.mono fun w hw h0 => ?_
    have hd : DyadicJet k α f g (w.1^M, w.2) A := hw.1 (pow_pos h0 _)
    exact ⟨(hd.bound hp hw.2 h0.ne').cd, squash_deriv hd.deriv.self_of_nhds⟩
  · exact fun y w => congrArg f (Prod.ext (hp.even.pow_abs y) rfl)
  · intro y w
    have ho : Odd (M-1) := Nat.not_even_iff_odd.mp fun he' => by
      have := ((Nat.even_sub hp.pos).mp he').mp hp.even
      simp at this
    simp only [drop, squash, ho.neg_pow, hp.even.neg_pow, mul_neg, neg_smul]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
