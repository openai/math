module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical tests with radial derivative

The model obstruction in the crossing argument acts on continuous
compact probes with continuous radial derivative (`Test` in `Lab`);
the bound uses `L²` of the probe and this derivative (in fact
half-density derivative `D`).

Here we develop this class, including:

* `Functional.of_disjoint` and `Functional.cut`: vanishing criteria.
* Approximate smoothly (`Test.approx`). Both for this radial test
  class and its axial analogue needed after zoom: treat general
  derivative along a flow (`Motion`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open ER (Ten)
open scoped Accelerate

lemma Test.contD {ψ} (h : Test ψ) : Continuous (D ψ) :=
  h.contDer.add (h.cont.const_smul (3/2:ℝ))

lemma D_support (ψ : Probe) : Function.support (D ψ) ⊆ tsupport ψ := by
  intro x hx
  by_contra hn
  have hi : Tendsto (fun t => Real.exp t • x) (𝓝 0) (𝓝 x) := by
    simpa using! ((Real.continuous_exp.tendsto 0).smul (tendsto_const_nhds (x := x)))
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  have e : (fun t => ψ (Real.exp t • x)) =ᶠ[𝓝 0] (fun _ => 0) :=
    he.comp_tendsto hi
  apply hx
  simp [D, dilDer, e.deriv_eq, he.eq_of_nhds]

lemma Test.compactD {ψ} (h : Test ψ) : HasCompactSupport (D ψ) :=
  .of_support_subset_isCompact h.compact (D_support _)

lemma radialDeriv {ψ : Probe} {x : X 3} (h : DifferentiableAt ℝ ψ x) :
    HasDerivAt (fun t => ψ (Real.exp t • x)) (fderiv ℝ ψ x x) 0 := by
  simpa using! (show DifferentiableAt ℝ ψ (Real.exp 0 • x) by simpa using h)
    |>.hasFDerivAt.comp_hasDerivAt 0 ((Real.hasDerivAt_exp 0).smul_const x)

lemma dilDer_eq {ψ : Probe} {x} (h : DifferentiableAt ℝ ψ x) :
    dilDer ψ x = fderiv ℝ ψ x x := (radialDeriv h).deriv

lemma FineTest.diff {ψ} (h : FineTest ψ) (x) : DifferentiableAt ℝ ψ x :=
  (h.reg x trivial).differentiableAt (by decide)

lemma Test.of_C {ψ : Probe} (h : COn 1 ψ univ)
    (hc : HasCompactSupport ψ) (ho : (0 : X 3) ∉ tsupport ψ) : Test ψ := by
  have cd : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.mpr (fun x => h x trivial)
  have hd := cd.differentiable (by simp)
  exact
    { cont := cd.continuous
      compact := hc
      off := ho
      deriv x := by rw [dilDer_eq (hd x)]; exact radialDeriv (hd x)
      contDer := by
        rw [show dilDer ψ = (fun x => fderiv ℝ ψ x x) from funext fun x => dilDer_eq (hd x)]
        exact (cd.continuous_fderiv (by simp)).clm_apply continuous_id }

lemma FineTest.test {ψ} (h : FineTest ψ) : Test ψ :=
  Test.of_C (fun x hx => (h.reg x hx).of_le (by decide)) h.compact h.off

open MeasureTheory

/-! ## L² size -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : X 3 → E} {K : Set (X 3)}

lemma size_nonneg (f : X 3 → E) : 0 ≤ size f := Real.sqrt_nonneg _

lemma size_sq (f : X 3 → E) : size f ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

@[simp] lemma size_zero : size (0 : X 3 → E) = 0 := by simp [size]
lemma size_neg (f : X 3 → E) : size (-f) = size f := by simp [size]
lemma size_sub_comm (f g : X 3 → E) : size (f-g) = size (g-f) := by
  rw [← size_neg, neg_sub]

structure CC (f : X 3 → E) : Prop where
  cont : Continuous f
  compact : HasCompactSupport f

lemma Test.cc {ψ} (h : Test ψ) : CC ψ := ⟨h.cont, h.compact⟩
lemma Test.ccD {ψ} (h : Test ψ) : CC (D ψ) := ⟨h.contD, h.compactD⟩

namespace CC

lemma zero : CC (0 : X 3 → E) := ⟨continuous_const, HasCompactSupport.zero⟩

lemma add (hf : CC f) (hg : CC g) : CC (f+g) :=
  ⟨hf.cont.add hg.cont, hf.compact.add hg.compact⟩

lemma sub (hf : CC f) (hg : CC g) : CC (f-g) :=
  ⟨hf.cont.sub hg.cont, hf.compact.sub hg.compact⟩

lemma lp (hf : CC f) : MemLp f 2 :=
  hf.cont.memLp_of_hasCompactSupport hf.compact

lemma int_sq (hf : CC f) : Integrable (fun x => ‖f x‖ ^ 2) :=
  hf.lp.integrable_norm_pow (by norm_num)

lemma eLp (hf : CC f) : eLpNorm f 2 volume = ENNReal.ofReal (size f) := by
  rw [hf.lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp [size, Real.sqrt_eq_rpow]

lemma triangle (hf : CC f) (hg : CC g) : size (f+g) ≤ size f + size g := by
  have h := eLpNorm_add_le (f := f) (g := g) (μ := volume) (p := 2) (by simp)
  rw [(hf.add hg).eLp, hf.eLp, hg.eLp, ← ENNReal.ofReal_add (size_nonneg _) (size_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (size_nonneg _) (size_nonneg _))).mp h

lemma abs_sub (hf : CC f) (hg : CC g) : |size f - size g| ≤ size (f-g) := by
  have h := (hf.sub hg).triangle hg
  have h' := (hg.sub hf).triangle hf
  rw [sub_add_cancel] at h
  rw [sub_add_cancel, size_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma dom_ae {g : X 3 → F} (hg : CC g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ c * ‖g x‖) : size f ≤ c * size g := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (size_nonneg _))
  rw [mul_pow, size_sq, size_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hg.int_sq.const_mul _) ?_
  filter_upwards [h] with x hx
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

end CC

lemma size_sup (hK : IsCompact K) (hs : Function.support f ⊆ K)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ K, ‖f x‖ ≤ c) :
    size f ≤ c * Real.sqrt (volume.real K) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt measureReal_nonneg, size_sq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
  · refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro x hx
    simpa using pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2
  · intro x hx
    have : f x = 0 := by by_contra h; exact hx (hs h)
    simp [this]

lemma cv_size {u : ℋ (X 3 → E)} (hK : IsCompact K)
    (hs : Ev (Function.support u ⊆ K))
    (h : ∀ x₀ ∈ K, ∀ x : ℋ (X 3), Cv x x₀ → Cv (u x) 0) :
    Cv (size u) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / (Real.sqrt (volume.real K) + 1)
  have hc : 0 < c := by unfold c; positivity
  have e : Ev (∀ x ∈ K, ‖u x‖ ≤ c) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    obtain ⟨x₀, h₀, hx'⟩ := exists_cv_mem hK hx
    simpa using (h x₀ h₀ x hx').ev (Metric.closedBall_mem_nhds _ hc)
  change Ev (dist (size u) 0 < ε)
  evt [e, hs]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (size_nonneg _)]
  refine (size_sup hK hs hc.le e).trans_lt ?_
  unfold c
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [hε]

end

/-! ## Radial calculus

We often use the half-density convention in the derivative itself.
-/

def scan (ψ : Probe) (x : X 3) (t : ℝ) : Ten ℝ :=
  Real.exp (3/2*t) • ψ (Real.exp t • x)

lemma Test.has {ψ} (h : Test ψ) (x) : HasDerivAt (scan ψ x) (D ψ x) 0 := by
  have hs : HasDerivAt (fun t => Real.exp (3/2*t)) (3/2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (3/2)).exp
  simpa [scan, D, add_comm] using! hs.smul (h.deriv x)

lemma test_of_scan {ψ d : Probe} (h : CC ψ) (ho : (0 : X 3) ∉ tsupport ψ)
    (hd : Continuous d) (hder : ∀ x, HasDerivAt (scan ψ x) (d x) 0) :
    Test ψ ∧ D ψ = d := by
  have hs : HasDerivAt (fun t => Real.exp (-(3/2*t))) (-(3/2)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (3/2)).neg.exp
  have hh (x) : HasDerivAt (fun t => ψ (Real.exp t • x))
      (d x - (3/2:ℝ) • ψ x) 0 := by
    simpa [scan, smul_smul, ← Real.exp_add, sub_eq_add_neg, add_comm] using!
      hs.fun_smul (hder x)
  have e : dilDer ψ = fun x => d x - (3/2:ℝ) • ψ x := funext fun x => (hh x).deriv
  refine ⟨⟨h.cont, h.compact, ho, fun x => by rw [e]; exact hh x, ?_⟩, ?_⟩
  · rw [e]
    exact hd.sub (h.cont.const_smul (3/2:ℝ))
  · funext x
    simp [D, e]

namespace Test
variable {ψ φ : Probe}

lemma zero : Test 0 :=
  of_C (fun _ _ => contDiffAt_const) HasCompactSupport.zero (by simp)

private lemma add_aux (h : Test ψ) (g : Test φ) :
    Test (ψ+φ) ∧ D (ψ+φ) = D ψ + D φ := by
  refine test_of_scan (h.cc.add g.cc) ?_ (h.contD.add g.contD) (fun x => ?_)
  · exact fun hx => (tsupport_add ψ φ hx).elim h.off g.off
  · rw [show scan (ψ+φ) x = scan ψ x + scan φ x by funext t; simp [scan]]
    exact (h.has x).add (g.has x)

lemma add (h : Test ψ) (g : Test φ) : Test (ψ+φ) := (add_aux h g).1
lemma D_add (h : Test ψ) (g : Test φ) : D (ψ+φ) = D ψ + D φ := (add_aux h g).2

private lemma neg_aux (h : Test ψ) : Test (-ψ) ∧ D (-ψ) = -D ψ := by
  refine test_of_scan ⟨h.cont.neg, h.compact.neg⟩ ?_ h.contD.neg fun x => ?_
  · simpa using h.off
  · rw [show scan (-ψ) x = -scan ψ x by funext t; simp [scan]]
    exact (h.has x).neg

lemma neg (h : Test ψ) : Test (-ψ) := (neg_aux h).1
lemma D_neg (h : Test ψ) : D (-ψ) = -D ψ := (neg_aux h).2

lemma sub (h : Test ψ) (g : Test φ) : Test (ψ-φ) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma D_sub (h : Test ψ) (g : Test φ) : D (ψ-φ) = D ψ - D φ := by
  rw [sub_eq_add_neg, h.D_add g.neg, g.D_neg, ← sub_eq_add_neg]

lemma triangle (h : Test ψ) (g : Test φ) : bound (ψ+φ) ≤ bound ψ + bound φ := by
  unfold bound
  rw [h.D_add g, add_add_add_comm (size ψ)]
  exact add_le_add (h.cc.triangle g.cc) (h.ccD.triangle g.ccD)

lemma bound_sub_comm (h : Test ψ) (g : Test φ) : bound (ψ-φ) = bound (φ-ψ) := by
  unfold bound
  rw [h.D_sub g, g.D_sub h, size_sub_comm, size_sub_comm (D ψ)]

lemma abs_sub (h : Test ψ) (g : Test φ) : |bound ψ - bound φ| ≤ bound (ψ-φ) := by
  unfold bound
  rw [h.D_sub g, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h.cc.abs_sub g.cc) (h.ccD.abs_sub g.ccD))

end Test

@[simp] lemma D_zero : D 0 = 0 := by
  simpa using Test.zero.D_sub Test.zero

lemma size_le (ψ) : size ψ ≤ bound ψ := le_add_of_nonneg_right (size_nonneg _)
lemma bound_nonneg (ψ) : 0 ≤ bound ψ := (size_nonneg _).trans (size_le ψ)

namespace Functional
variable {W : Probe → ℂ} (h : Functional W)
include h

lemma sub {ψ φ} (hp : Test ψ) (hq : Test φ) :
    W (ψ-φ) = W ψ - W φ :=
  eq_sub_of_add_eq (by rw [← h.add (hp.sub hq) hq, sub_add_cancel])

lemma zero : W 0 = 0 := by simpa using h.sub Test.zero Test.zero

lemma cv {u : ℋ Probe} {ψ} (hu : Ev (Test u)) (hp : Test ψ)
    (hb : Cv (bound (u-ψ)) 0) : Cv (W u) (W ψ) := by
  obtain ⟨C, hC⟩ := h.bd
  have hc : Cv (C * bound (u-ψ)) 0 := by simpa using hb.const_mul C
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change Ev (dist (W u) (W ψ) < ε)
  evt [hu, hc.ev (gt_mem_nhds hε)] with hu hε'
  rw [dist_eq_norm, ← h.sub hu hp]
  exact lt_of_le_of_lt (hC _ (hu.sub hp)) hε'

end Functional

lemma cv_bound_of_uniform {u : ℋ Probe} {ψ K} (hu : Ev (Test u)) (hp : Test ψ)
    (hK : IsCompact K) (hs : Ev (Function.support u ⊆ K)) (hs' : Function.support ψ ⊆ K)
    (h : ∀ x₀ ∈ K, ∀ x : ℋ (X 3), Cv x x₀ → Cv (u x) (ψ x₀) ∧ Cv (D u x) (D ψ x₀)) :
    Cv (bound (u-ψ)) 0 := by
  have ht : Ev (Function.support (u-ψ) ⊆ K) :=
    hs.mono fun hs => (Function.support_sub u ψ).trans (union_subset hs hs')
  have a : Cv (size (u-ψ)) 0 := cv_size hK ht fun x₀ h₀ x hx => by
    simpa using! (h x₀ h₀ x hx).1.sub (hx.post hp.cont.continuousAt)
  have b : Cv (size (D (u-ψ))) 0 := by
    refine cv_size hK (ht.mono fun hs => (D_support _).trans
      (closure_minimal hs hK.isClosed)) fun x₀ h₀ x hx => ?_
    have H : Cv (D u x - D ψ x) 0 := by
      simpa using! (h x₀ h₀ x hx).2.sub (hx.post hp.contD.continuousAt)
    exact H.congr_ev (hu.mono fun hu => by rw [hu.D_sub hp]; rfl)
  simpa using! a.add b

/-! ## Two vanishing criteria for functionals

* Constant value on bounded sequence with disjoint supports ⇒ value zero
  (sum them; bound grows like square root).
* Can test away from finitely many directions (cut those out, commuting
  with radial derivative).

Also a useful constructor `test_local`.
-/

private def energy (ψ : Probe) := size ψ ^ 2 + size (D ψ) ^ 2

private lemma energy_bound (ψ) :
    energy ψ ≤ bound ψ ^ 2 ∧ bound ψ ^ 2 ≤ 2 * energy ψ := by
  unfold energy bound
  constructor
  · nlinarith [size_nonneg ψ, size_nonneg (D ψ)]
  · linarith [sq_nonneg (size ψ - size (D ψ))]

private lemma CC.disjoint {ψ φ : Probe} (h : CC ψ) (g : CC φ)
    (hd : Disjoint (Function.support ψ) (Function.support φ)) :
    size (ψ+φ)^2 = size ψ^2 + size φ^2 := by
  rw [size_sq, size_sq, size_sq, ← integral_add h.int_sq g.int_sq]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : ψ x = 0
  · simp [hx]
  · have : φ x = 0 := by by_contra h; exact disjoint_left.mp hd hx h
    simp [this]

private lemma energy_add {ψ φ} (h : Test ψ) (g : Test φ)
    (hd : Disjoint (tsupport ψ) (tsupport φ)) :
    energy (ψ+φ) = energy ψ + energy φ := by
  unfold energy
  rw [h.D_add g, h.cc.disjoint g.cc (hd.mono subset_closure subset_closure),
    h.ccD.disjoint g.ccD (hd.mono (D_support _) (D_support _))]
  exact add_add_add_comm ..

lemma Functional.of_disjoint {W : Probe → ℂ} (h : Functional W)
    {ψ : ℕ → Probe} (ht : ∀ n, Test (ψ n))
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (ψ i)) (tsupport (ψ j)))
    {B : ℝ} (hb : ∀ n, bound (ψ n) ≤ B)
    {z : ℂ} (hz : ∀ n, W (ψ n) = z) : z = 0 := by
  have aux (n : ℕ) : ∃ φ, Test φ ∧ energy φ ≤ n * B^2 ∧ W φ = n * z ∧
      ∀ i ≥ n, Disjoint (tsupport φ) (tsupport (ψ i)) := by
    induction n with
    | zero => exact ⟨0, Test.zero, by simp [energy], by simp [h.zero], by simp⟩
    | succ n ih =>
      obtain ⟨φ, hφ, he, hw, hs⟩ := ih
      refine ⟨φ + ψ n, hφ.add (ht _), ?_, ?_, fun i hi => ?_⟩
      · rw [energy_add hφ (ht _) (hs _ le_rfl), Nat.cast_succ, add_mul, one_mul]
        exact add_le_add he ((energy_bound _).1.trans
          (pow_le_pow_left₀ (bound_nonneg _) (hb n) _))
      · rw [h.add hφ (ht _), hw, hz, Nat.cast_succ, add_mul, one_mul]
      · exact ((hs i (by omega)).union_left (hd n i (by omega))).mono_left (tsupport_add ..)
  by_contra hz0
  obtain ⟨C, hC⟩ := h.bd
  obtain ⟨n, hn⟩ := exists_nat_gt (C^2 * 2 * B^2 / ‖z‖^2)
  have hn0 : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨φ, hφ, he, hw, _⟩ := aux n
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC φ hφ) 2
  rw [hw, norm_mul, Complex.norm_natCast, mul_pow, mul_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left ((energy_bound _).2.trans
    (mul_le_mul_of_nonneg_left he (by norm_num))) (sq_nonneg C))
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith only [h2, mul_lt_mul_of_pos_left hn hn0]

/-- Compact localization in the punctured space, and use the scan formula
to furnish radial test and derivative identity simultaneously. -/
lemma test_local {ψ d : Probe} {K : Set (X 3)}
    (hK : IsCompact K) (ho : (0 : X 3) ∉ K)
    (hs : Function.support ψ ⊆ K) (hs' : Function.support d ⊆ K)
    (hc : ∀ x, x ≠ 0 → ContinuousAt ψ x)
    (hd : ∀ x, x ≠ 0 → ContinuousAt d x)
    (hder : ∀ x, x ≠ 0 → HasDerivAt (scan ψ x) (d x) 0) :
    Test ψ ∧ D ψ = d := by
  have ts {f : Probe} (hf : Function.support f ⊆ K) : tsupport f ⊆ K :=
    closure_minimal hf hK.isClosed
  refine test_of_scan ⟨continuous_of_tsupport (fun x hx =>
      hc x (ne_of_mem_of_not_mem (ts hs hx) ho)), .of_support_subset_isCompact hK hs⟩
    (fun hx => ho (ts hs hx)) (continuous_of_tsupport fun x hx =>
      hd x (ne_of_mem_of_not_mem (ts hs' hx) ho)) fun x => ?_
  obtain rfl | hx := eq_or_ne x 0
  · have a : ψ 0 = 0 := by_contra fun hn => ho (hs hn)
    have b : d 0 = 0 := by_contra fun hn => ho (hs' hn)
    unfold scan
    simpa [a, b] using hasDerivAt_const (0:ℝ) (0 : Ten ℝ)
  exact hder _ hx

/-- Zeroth-order, homogeneous continuous multipliers off the origin
preserve tests and commute through D. -/
lemma Test.multiplier {ψ : Probe} (h : Test ψ)
    {g : X 3 → Ten ℝ →L[ℝ] Ten ℝ} (hc : ∀ x, x ≠ 0 → ContinuousAt g x)
    (hg : ∀ t x, g (Real.exp t • x) = g x) :
    Test (fun x => g x (ψ x)) ∧ D (fun x => g x (ψ x)) = fun x => g x (D ψ x) := by
  have sup (v : Probe) : Function.support (fun x => g x (v x)) ⊆ Function.support v :=
    fun x hx hn => hx (by simp [hn])
  refine test_local h.compact h.off ((sup ψ).trans subset_closure)
    ((sup _).trans (D_support _)) (fun x hx => (hc x hx).clm_apply h.cont.continuousAt)
    (fun x hx => (hc x hx).clm_apply h.contD.continuousAt) fun x _ => ?_
  refine ((g x).hasFDerivAt.comp_hasDerivAt 0 (h.has x)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  simp [scan, hg]

section

private lemma ae_ne_ang (y : X 3) : ∀ᵐ x ∂volume, ang x ≠ y := by
  have hf : Module.finrank ℝ (ℝ ∙ y) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({y} : Set (X 3))
  have hn : ℝ ∙ y ≠ ⊤ := by
    intro h
    rw [h, finrank_top] at hf
    simp [X] at hf
  refine ae_iff.mpr (measure_mono_null ?_ (volume.addHaar_submodule _ hn))
  intro x hx
  exact Submodule.mem_span_singleton.mpr ⟨len x, by rw [← not_ne_iff.mp hx, len_smul_ang]⟩

private def near (s : Set (X 3)) (n : ℕ) (ψ : Probe) : Probe :=
  fun x => Real.smoothTransition (2 - n * Metric.infDist (ang x) s) • ψ x

private lemma near_tends {s : Set (X 3)} (hs : s.Finite) (hne : s.Nonempty)
    {ψ} (h : CC ψ) (hc : ∀ n, CC (near s n ψ)) :
    Tendsto (fun n => size (near s n ψ)) atTop (𝓝 0) := by
  have off : ∀ᵐ x ∂volume, 0 < Metric.infDist (ang x) s := by
    filter_upwards [hs.eventually_all.mpr fun y _ => ae_ne_ang y] with x hx
    exact (hs.isClosed.notMem_iff_infDist_pos hne).mp fun e => hx _ e rfl
  have hi : Tendsto (fun n => ∫ x, ‖near s n ψ x‖ ^ 2) atTop
      (𝓝 (∫ _ : X 3, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖^2)
      (fun n => (hc n).int_sq.aestronglyMeasurable) h.int_sq
      (fun n => .of_forall fun x => ?_) ?_
    · simp only [near, norm_smul, Real.norm_eq_abs, abs_pow, abs_mul, abs_norm,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact pow_le_pow_left₀ (mul_nonneg (Real.smoothTransition.nonneg _) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)) _
    · filter_upwards [off] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hx).eventually
        (eventually_ge_atTop 2)] with n hn
      simp [near, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn)]
  simpa [size] using hi.sqrt

end

/-- Can test vanishing away from finitely many directions. -/
lemma Functional.cut {W : Probe → ℂ} (h : Functional W)
    {s : Set (X 3)} (hs : s.Finite)
    (hv : ∀ ψ, Test ψ → (∀ x ∈ tsupport ψ, ang x ∉ s) → W ψ = 0) :
    ∀ ψ, Test ψ → W ψ = 0 := by
  intro ψ hp
  obtain rfl | hne := s.eq_empty_or_nonempty
  · exact hv ψ hp (by simp)
  have hc (n : ℕ) (x : X 3) (hx : x ≠ 0) :
      ContinuousAt (fun x => 2 - n * Metric.infDist (ang x) s) x :=
    continuousAt_const.sub (continuousAt_const.mul
      ((Metric.continuous_infDist_pt s).continuousAt.comp (continuousAt_ang hx)))
  have hcut (n) : Test (near s n ψ) ∧ D (near s n ψ) = near s n (D ψ) :=
    hp.multiplier (fun x hx => (ContinuousLinearMap.lsmul ℝ ℝ).continuous.continuousAt.comp
      (Real.smoothTransition.continuous.continuousAt.comp (hc n x hx))) (by
        intros; simp only [Function.comp_apply, ang_smul (Real.exp_pos _)])
  obtain ⟨C, hC⟩ := h.bd
  have hlim : Tendsto (fun n => C * bound (near s n ψ)) atTop (𝓝 0) := by
    simpa only [bound, fun n => (hcut n).2, add_zero, mul_zero] using
      ((near_tends hs hne hp.cc (fun n => (hcut n).1.cc)).add
        (near_tends hs hne hp.ccD fun n => (hcut n).2 ▸ (hcut n).1.ccD)).const_mul C
  refine norm_le_zero_iff.mp (ge_of_tendsto' hlim fun n => ?_)
  have ht := (hcut n).1
  have e : W ψ = W (near s n ψ) := by
    rw [← sub_eq_zero, ← h.sub hp ht]
    refine hv _ (hp.sub ht) fun x hx hy => (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have hx0 := ne_of_mem_of_not_mem hx (hp.sub ht).off
    filter_upwards [(hc n x hx0).eventually
      (le_mem_nhds (a := 1) (by simp [Metric.infDist_zero_of_mem hy]))] with z hz
    simp [near, Real.smoothTransition.one_of_one_le hz]
  rw [e]
  exact hC _ ht

/-! ## Smoothing with one derivative along a flow

For continuous compact p with continuous flow derivative, first take
smooth approximants in C⁰, then average along the flow for a short time.
This last operation gains a flow derivative (FTC).
-/

structure Motion where
  go : ℝ → X 3 → X 3
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (Function.uncurry go)
  zero (x) : go 0 x = x
  add (a b x) : go a (go b x) = go (a+b) x

namespace Motion
open intervalIntegral

variable (m : Motion) {E : Type} [NormedAddCommGroup E]
  {p d : X 3 → E} {K s : Set (X 3)}

private lemma cont (x) : Continuous (fun t => m.go t x) :=
  m.smooth.continuous.comp (continuous_id.prodMk continuous_const)

private def sweep (a : ℝ) (K : Set (X 3)) : Set (X 3) :=
  (fun z : ℝ × X 3 => m.go (-z.1) z.2) '' (uIcc 0 a ×ˢ K)

private lemma compact (a) (h : IsCompact K) : IsCompact (m.sweep a K) :=
  (isCompact_uIcc.prod h).image
    (m.smooth.continuous.comp (continuous_fst.neg.prodMk continuous_snd))

variable [NormedSpace ℝ E]

private def prim (p : X 3 → E) (a : ℝ) (x : X 3) : E :=
  ∫ t in (0:ℝ)..a, p (m.go t x)

private lemma prim_sup (a : ℝ) (h : IsCompact K) (hs : Function.support p ⊆ K) :
    tsupport (m.prim p a) ⊆ m.sweep a K := by
  refine closure_minimal ?_ (m.compact a h).isClosed
  intro x hx
  by_contra hn
  apply hx
  unfold prim
  rw [show (0:E) = ∫ _ in (0:ℝ)..a, (0:E) by simp]
  refine intervalIntegral.integral_congr fun t ht => ?_
  by_contra he
  exact hn ⟨(t, m.go t x), ⟨ht, hs he⟩, by simp [m.add, m.zero]⟩

variable [CompleteSpace E]

private lemma prim_C (hp : COn ⊤ p univ) (a : ℝ) : COn ⊤ (m.prim p a) univ := by
  intro x _
  refine cAt_intervalIntegral fun t _ => ContDiffAt.comp _ (hp _ trivial) ?_
  exact (m.smooth.comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt

private lemma prim_der (hp : Continuous p) (a : ℝ) (x) :
    HasDerivAt (fun t => m.prim p a (m.go t x)) (p (m.go a x) - p x) 0 := by
  have he (t) : m.prim p a (m.go t x) = ∫ s in t..a+t, p (m.go s x) := by
    simp only [prim, m.add]
    simpa using integral_comp_add_right (a := 0) (b := a) (fun s => p (m.go s x)) t
  simp_rw [he]
  have hc : Continuous (fun t => p (m.go t x)) := hp.comp (m.cont _)
  have hi := integral_hasFDerivAt (hc.intervalIntegrable 0 (a+0))
    (hc.stronglyMeasurableAtFilter ..) (hc.stronglyMeasurableAtFilter ..)
    hc.continuousAt hc.continuousAt
  have hd := hasDerivAt_id' (0:ℝ)
  simpa [m.zero] using! hi.comp_hasDerivAt 0
    (show HasDerivAt (fun t => (t, a+t)) (1, 1) 0 from hd.prodMk (hd.const_add a))

private lemma FTC (hd : Continuous d)
    (h : ∀ x, HasDerivAt (fun t => p (m.go t x)) (d x) 0) (a : ℝ) (x) :
    m.prim d a x = p (m.go a x) - p x := by
  suffices ∀ t, HasDerivAt (fun u => p (m.go u x)) (d (m.go t x)) t by
    simpa [prim, m.zero] using integral_eq_sub_of_hasDerivAt (fun t _ => this t)
      ((hd.comp (m.cont _)).intervalIntegrable 0 a)
  intro t
  have h' := h (m.go t x)
  rw [← sub_self t] at h'
  simpa only [m.add, sub_add_cancel] using h'.comp_sub_const t t

private lemma avg (hp : Continuous p) {a ε : ℝ} (ha : 0 < a) {x} {y : E}
    (hy : ∀ t ∈ uIcc 0 a, ‖p (m.go t x) - y‖ ≤ ε) :
    ‖a⁻¹ • m.prim p a x - y‖ ≤ ε := by
  rw [← inv_mul_cancel_left₀ ha.ne' ε]
  rw [← inv_smul_smul₀ ha.ne' y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => hy t (uIoc_subset_uIcc ht))
  rwa [intervalIntegral.integral_sub (f := fun t => p (m.go t x))
    ((hp.comp (m.cont _)).intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, abs_of_pos ha, mul_comm ε] at h

private lemma tube (h : IsCompact K) {R : Set (ℝ × X 3)}
    (hR : IsOpen R) (h0 : ∀ x ∈ K, (0, x) ∈ R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ δ ∧ ∀ x ∈ K, ∀ t ∈ uIcc 0 a, (t, x) ∈ R := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ K, (t, x) ∈ R :=
    h.eventually_forall_of_forall_eventually fun x hx => hR.mem_nhds (h0 x hx)
  obtain ⟨a, ha, ht⟩ := nhdsGE_basis_Icc.eventually_iff.mp
    (nhdsWithin_le_nhds (ht.and (ge_mem_nhds hδ)))
  refine ⟨a, ha, (ht (right_mem_Icc.mpr ha.le)).2, fun x hx t ht' => ?_⟩
  rw [uIcc_of_le ha.le] at ht'
  exact (ht ht').1 x hx

omit [CompleteSpace E] in
private lemma vanishes {x z} (h : HasDerivAt (fun t => p (m.go t x)) z 0)
    (hx : x ∉ tsupport p) : p x = 0 ∧ z = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  have hi : Tendsto (fun t => m.go t x) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt, m.zero] using (m.cont x).continuousAt (x := 0)
  refine ⟨he.eq_of_nhds, ?_⟩
  exact h.unique ((hasDerivAt_const ..).congr_of_eventuallyEq (he.comp_tendsto hi))

-- Error through one flow derivative. The derivative of our
-- approximant is exactly the difference quotient below.

private lemma estimate {a ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hε : 0 < ε)
    (hd : Continuous d)
    (h : ∀ x, HasDerivAt (fun t => p (m.go t x)) (d x) 0)
    {f : X 3 → E} (hf : Continuous f) (he : ∀ x, ‖f x - p x‖ < a*(ε/4))
    {x} (hR : ∀ t ∈ uIcc 0 a,
      ‖p (m.go t x) - p x‖ < ε/2 ∧ ‖d (m.go t x) - d x‖ < ε/2) :
    ‖a⁻¹ • m.prim f a x - p x‖ ≤ ε ∧ ‖a⁻¹ • (f (m.go a x) - f x) - d x‖ ≤ ε := by
  constructor
  · refine m.avg hf ha (fun t ht => (norm_sub_le_norm_sub_add_norm_sub
      _ (p (m.go t x)) _).trans ?_)
    have hi := add_lt_add (he (m.go t x)) (hR t ht).1
    linarith only [hε, hi, mul_le_mul_of_nonneg_right ha' hε.le]
  · have h1 := m.avg hd ha (fun t ht => (hR t ht).2.le)
    rw [m.FTC hd h] at h1
    refine (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add (b := ε/2) ?_ h1).trans (by linarith only))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ha, sub_sub_sub_comm]
    refine (norm_sub_le ..).trans ?_
    linarith only [add_lt_add (he (m.go a x)) (he x)]

private lemma approx
    (hs : IsOpen s) (hp : CC p) (hsupp : tsupport p ⊆ s)
    (hd : Continuous d)
    (h : ∀ x, HasDerivAt (fun t => p (m.go t x)) (d x) 0) :
    ∃ K : Set (X 3), IsCompact K ∧ tsupport p ⊆ K ∧ K ⊆ s ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : X 3 → E, COn ⊤ q univ ∧ tsupport q ⊆ K ∧
        ∀ x, ∃ z, HasDerivAt (fun t => q (m.go t x)) z 0 ∧
          ‖q x - p x‖ ≤ ε ∧ ‖z - d x‖ ≤ ε := by
  obtain ⟨b, hb, hb1, ht⟩ := tube hp.compact
    (hs.preimage (m.smooth.continuous.comp (continuous_fst.neg.prodMk continuous_snd)))
    (fun x hx => by change m.go (-0) x ∈ s; simpa [m.zero] using hsupp hx)
    1 one_pos
  let K := m.sweep b (tsupport p)
  have hK : IsCompact K := m.compact _ hp.compact
  have hsK : tsupport p ⊆ K := fun x hx =>
    ⟨(0, x), ⟨left_mem_uIcc, hx⟩, by simp [m.zero]⟩
  refine ⟨K, hK, hsK, ?_, fun ε hε => ?_⟩
  · rintro _ ⟨⟨t, x⟩, ⟨ht', hx⟩, rfl⟩
    exact ht x hx t ht'
  let R (p : X 3 → E) := {z : ℝ × X 3 | ‖p (m.go z.1 z.2) - p z.2‖ < ε/2}
  have op {p : X 3 → E} (hc : Continuous p) : IsOpen (R p) :=
    isOpen_lt ((hc.comp m.smooth.continuous).sub (hc.comp continuous_snd)).norm continuous_const
  obtain ⟨a, ha, hab, hR⟩ := tube hK ((op hp.cont).inter (op hd))
    (fun x _ => by simp [R, m.zero, hε]) b hb
  obtain ⟨f, hf, he, hsf⟩ := hp.cont.exists_contDiff_approx ⊤
    (continuous_const (y := a*(ε/4))) (fun _ => by positivity)
  simp only [dist_eq_norm] at he
  let q := fun x => a⁻¹ • m.prim f a x
  have hq : tsupport q ⊆ K := by
    refine (tsupport_smul_subset_right ..).trans ((m.prim_sup a hp.compact
      (hsf.trans subset_closure)).trans (image_mono ?_))
    rw [uIcc_of_le ha.le, uIcc_of_le hb.le]
    exact Set.prod_mono (Icc_subset_Icc_right hab) Subset.rfl
  refine ⟨q, fun x _ => (m.prim_C (fun _ _ => hf.contDiffAt)
    a x trivial).const_smul _, hq, fun x => ?_⟩
  have hder : HasDerivAt (fun t => q (m.go t x)) (a⁻¹ • (f (m.go a x) - f x)) 0 :=
    (m.prim_der hf.continuous a x).const_smul a⁻¹
  refine ⟨_, hder, ?_⟩
  by_cases hx : x ∈ K
  · exact m.estimate ha (hab.trans hb1) hε hd h hf.continuous he (hR x hx)
  · obtain ⟨h1, h2⟩ := m.vanishes (h x) (mt (@hsK x) hx)
    obtain ⟨h3, h4⟩ := m.vanishes hder (mt (@hq x) hx)
    simp [h1, h2, h3, h4, hε.le]

end Motion

private def axial : Motion where
  go t x := x + t • axis (X 3) 0
  smooth := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  zero x := by simp
  add a b x := by rw [add_smul]; abel

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s : Set (X 3)} {p d : X 3 → E}

omit [FiniteDimensional ℝ E] in
private lemma axial_der (hp : COn ⊤ p univ) (x) :
    HasDerivAt (fun t => p (axial.go t x)) (pd 0 p x) 0 := by
  simpa [pd] using! ((hp _ trivial).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (((hasDerivAt_id' (0:ℝ)).smul_const (axis (X 3) 0)).const_add x)

/-- Smooth approximation through one (continuous) axial derivative. -/
lemma axial_approx (hs : IsOpen s) (hp : CC p) (hsupp : tsupport p ⊆ s)
    (hd : Continuous d)
    (h : ∀ x, HasDerivAt (fun t : ℝ => p (x + t • axis (X 3) 0)) (d x) 0) :
    ∃ K : Set (X 3), IsCompact K ∧ tsupport p ⊆ K ∧ K ⊆ s ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : X 3 → E, COn ⊤ q univ ∧ tsupport q ⊆ K ∧
        ∀ x, ‖q x - p x‖ ≤ ε ∧ ‖pd 0 q x - d x‖ ≤ ε := by
  obtain ⟨K, hK, hpK, hKs, hK'⟩ := axial.approx hs hp hsupp hd h
  refine ⟨K, hK, hpK, hKs, fun ε hε => ?_⟩
  obtain ⟨q, hq, hqK, hq'⟩ := hK' ε hε
  refine ⟨q, hq, hqK, fun x => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hq' x
  rw [(axial_der hq x).unique hz]
  exact hz'

/-- Difference of translates is a derivative. -/
lemma axial_primitive (hp : COn ⊤ p univ) (hc : HasCompactSupport p) (hs : tsupport p ⊆ s)
    (hinv : ∀ x ∈ s, ∀ t : ℝ, x + t • axis (X 3) 0 ∈ s)
    (a : ℝ) :
    ∃ q : X 3 → E, COn ⊤ q univ ∧ HasCompactSupport q ∧ tsupport q ⊆ s ∧
      ∀ x, pd 0 q x = p (x + a • axis (X 3) 0) - p x := by
  have hq := axial.prim_C hp a
  have hsup := axial.prim_sup a hc subset_closure
  refine ⟨_, hq, .of_support_subset_isCompact (axial.compact _ hc)
    (subset_closure.trans hsup), hsup.trans ?_, fun x => ?_⟩
  · rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    exact hinv x (hs hx) (-t)
  · exact (axial_der hq x).unique (axial.prim_der (continuous_iff_continuousAt.mpr
      (fun x => (hp x trivial).continuousAt)) a x)

end

private def dilating : Motion where
  go t x := Real.exp t • x
  smooth := contDiff_fst.exp.smul contDiff_snd
  zero x := by simp
  add a b x := by rw [Real.exp_add, smul_smul]

/-- Smooth-enough tests are dense in the anisotropic norm. -/
lemma Test.approx {ψ} (h : Test ψ) :
    ∃ f : ℕ → Probe, (∀ n, FineTest (f n)) ∧ Tendsto (fun n => bound (f n-ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hpK, hKo, hK'⟩ := dilating.approx isClosed_singleton.isOpen_compl h.cc
    (fun _ hx => ne_of_mem_of_not_mem hx h.off) h.contDer h.deriv
  let C := Real.sqrt (volume.real K)
  have aux (ε : ℝ) (hε : 0 < ε) : ∃ q, FineTest q ∧ bound (q-ψ) ≤ (ε + 3*ε)*C := by
    obtain ⟨q, hq, hqK, hq'⟩ := hK' ε hε
    have hf : FineTest q :=
      { reg := fun x _ => (hq x trivial).of_le (by decide)
        compact := .of_support_subset_isCompact hK (subset_closure.trans hqK)
        off := fun hx => hKo (hqK hx) rfl }
    have hs : tsupport (q-ψ) ⊆ K := (tsupport_sub ..).trans (union_subset hqK hpK)
    refine ⟨q, hf, ?_⟩
    rw [add_mul]
    refine add_le_add (size_sup hK (subset_closure.trans hs) hε.le
      (fun x _ => (hq' x).choose_spec.2.1))
      (size_sup hK ((D_support _).trans hs) (by positivity) fun x _ => ?_)
    obtain ⟨z, hz, h1, h2⟩ := hq' x
    have he := (hf.test.deriv x).unique hz
    rw [hf.test.D_sub h, Pi.sub_apply]
    unfold D
    rw [he, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith only [h1, h2, hε]
  choose f hf hb using fun n : ℕ => aux (1/(n+1)) (by positivity)
  refine ⟨f, hf, squeeze_zero (fun _ => bound_nonneg _) hb ?_⟩
  have hi := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa using (hi.add (hi.const_mul 3)).mul_const C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
