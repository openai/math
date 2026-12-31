module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.PersistentFrames
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Flux
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Classical
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileClasses
import OAI.Analysis.VectorCalculus.Pullback

/-!
# Shape change

Proposition 9.4, Paper V §9 (also the tests at viscosity one).

* `Tale.fading`: get pointwise power decay of the profile's
  spatial derivatives directly from the construction.
* `average`: large vorticity, by the strict enstrophy inequality applied
  to the raw ancient flow.
* `Persistence.cost`: can't follow high vorticity for a long ratio of
  remaining times.
* `tests`: this passes to the profile (`unit_tests` after conversion).
* `shape`: so shape must change.

## Decaying derivatives

For the profiles of Paper V §9, the estimates of the construction
actually give pointwise power decay through three spatial derivatives.
Here we get what we need for the enstrophy argument.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter Topology _root_.MeasureTheory
open Real (exp log sqrt)
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp FastSpace

/-- One history, tracked as in Proposition 9.3. -/
public structure Tale {ν : ℝ} (A : Set (Plume ν)) (n P V : ℝ)
    extends Story A n P V where
  visc : ν ∈ Ioc 0 1
  high : 4 ≤ n
  bill : n ≤ P
  posV : 0 < V
  p : Persistence ν
  grid : Meter
  member : p.toPlume ∈ A
  good : Persistence.Good p grid n P

public theorem Persistence.Good.cover {ν n P : ℝ} {p : Persistence ν} {g}
    (h : p.Good g n P) {t} (ht : t ∈ Ico 0 p.T) : ∃ e, t ∈ p.epoch e := by
  by_contra! no
  refine ht.2.not_ge (le_of_tendsto' h.limit fun k => ?_)
  induction k with
  | zero => rw [h.start]; exact ht.1
  | succ k ih => exact (not_le.mp fun f => no k ⟨ih, f⟩).le

namespace Tale

variable {ν n P V : ℝ} {A : Set (Plume ν)} (d : Tale A n P V)

@[expose] public section

def t (s : ℝ) := -(exp (-s) ^ 2 / 2)

theorem negative (s : ℝ) : t s < 0 := by rw [t, neg_lt_zero]; positivity

private theorem onto {a : ℝ} (ha : a < 0) : ∃ s, t s = a := by
  have p : 0 < -2 * a := by linarith
  refine ⟨-log (sqrt (-2*a)), ?_⟩
  rw [t, neg_neg, Real.exp_log (by positivity), Real.sq_sqrt p.le]
  ring

def W := rawState d.h

theorem formula (s : ℝ) : d.W s = (fun x => exp (-s) • d.h (t s) (exp (-s) • x)) := rfl

/-- Late phases in the history, fitted to state at phase s. -/
def σ (k : ℕ) (s : ℝ) := s + k * d.D + d.phase d.p.toPlume
def fitted (k : ℕ) := d.pose d.p.toPlume * d.R ^ k
def error := trackingError d.p.toPlume d.h (d.pose d.p.toPlume) (d.phase d.p.toPlume)

theorem later (s) : Tendsto (fun k => d.σ k s) atTop atTop := by
  unfold σ
  apply tendsto_atTop_add_const_right
  apply tendsto_atTop_add_const_left
  exact tendsto_natCast_atTop_atTop.atTop_mul_const d.D_pos

private theorem repeats (k : ℕ) (s) (x) :
    d.W (s + k * d.D) x = (d.R ^ k) (d.W s ((d.R ^ k)⁻¹ x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, pow_succ', mul_inv_rev]
    exact (d.periodic ..).trans (congrArg d.R (ih _))

theorem tracked (k : ℕ) (s) :
    (fun x => (d.fitted k) (d.W s ((d.fitted k)⁻¹ x))) =
    d.p.Z (d.σ k s) - d.error (d.σ k s) := by
  funext x
  rw [Pi.sub_apply, error, trackingError, sub_sub_cancel, σ, add_sub_cancel_right, ← W,
    d.repeats, fitted, mul_inv_rev]
  rfl

theorem error_small (r : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x, JetBoundAt 3 1 r (d.error s) x ε := by
  have h : ∀ᶠ s in atTop, ∀ k ∈ Iic (3 : ℕ), ContDiff ℝ k (d.error s) ∧
      ∀ x, jetWeight 1 r k * ‖iteratedFDeriv ℝ k (d.error s) x‖ ≤ ε/4 := by
    refine (eventually_all_finite (finite_Iic _)).mpr fun k _ => ?_
    obtain ⟨δ, decay, hh⟩ := d.jets _ d.member k
    have lim := (decay.tendsto (hh.mono (fun _ h => (norm_nonneg _).trans (h.2 0)))).const_mul
      (jetWeight 1 r k)
    rw [mul_zero] at lim
    filter_upwards [hh, lim.eventually (ge_mem_nhds (show 0 < ε/4 by positivity))] with s h b
    exact ⟨h.1, fun x => (mul_le_mul_of_nonneg_left (h.2 x) (jetWeight_nonneg ..)).trans b⟩
  filter_upwards [h] with s hs x
  exact (jetAt_of_terms (hs 3 (by simp)).1.contDiffAt (fun _ => ε/4)
    (fun i hi => (hs i hi).2 x)).weaken (by simp; linarith)

end

/-- Decay at every point: look late enough that the physical
location is within distance one of the site. -/
theorem profile_jet : ∃ C > 0, ∀ s x,
    JetBoundAt 3 1 (1+‖x‖) (d.W s) x (C / (1+‖x‖)) := by
  obtain ⟨C, p, decay⟩ := d.good.decay
  refine ⟨C+1, by positivity, fun s x => ?_⟩
  have far := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖x‖
  rw [zero_mul] at far
  obtain ⟨k, ⟨time, small⟩, error⟩ := ((d.later s).eventually
    ((((tendsto_zoomTime _).eventually (le_mem_nhds d.good.toGood.T_pos)).and
      (far.eventually (ge_mem_nhds one_pos))).and
      (d.error_small (1+‖x‖) (ε := 1/(1+‖x‖)) (by positivity)))).exists
  let a := d.σ k s
  let g := d.fitted k
  have pe := Real.exp_pos (-a)
  have e : dist (d.p.z + exp (-a) • g x) d.p.z = exp (-a) * ‖x‖ := by
    simp [norm_smul]
  have h := decay _ ⟨time, zoomTime_lt ..⟩ _ (e.trans_le small)
  have r : sqrt (2*(d.p.T - (d.p.T - exp (-a)^2 / 2))) + exp (-a)*‖x‖ =
      exp (-a) * (1+‖x‖) := by
    rw [sub_sub_cancel, show 2*(exp (-a)^2/2) = _^2 by ring, Real.sqrt_sq pe.le]
    ring
  rw [e, r] at h
  have hZ : JetBoundAt 3 1 (1+‖x‖) (d.p.Z a) (g x) (C / (1+‖x‖)) :=
    ((h.shift.precomp_smul pe.le le_rfl).const_smul (exp (-a))).weaken
      (by rw [Real.norm_of_nonneg pe.le]; exact le_of_eq (by field_simp))
  have hw : JetBoundAt 3 1 (1+‖x‖) (fun y => g (d.W s (g⁻¹ y))) (g x) ((C+1)/(1+‖x‖)) := by
    rw [add_div]
    exact (hZ.sub (error (g x))).congr (.of_eq (d.tracked ..))
  simpa using
    ((JetBoundAt.precomp (r := 1+‖x‖) (O3.op g) hw (by simp)).map_of_le_one
      (O3.op g⁻¹) (by simp))

theorem smooth (s) : ContDiff ℝ 3 (d.W s) :=
  let ⟨_, _, j⟩ := d.profile_jet
  contDiff_iff_contDiffAt.mpr (fun x => (j s x).smooth)

theorem ancient_jet {a} (ha : a < 0) : ∃ B > 0, ∀ᶠ b in 𝓝 a, ∀ x,
    JetBoundAt 3 1 (1+‖x‖) (d.h b) x (B / (1+‖x‖)) := by
  obtain ⟨C, hc, j⟩ := d.profile_jet
  let L := max 1 (sqrt (-a))⁻¹
  have hl : 1 ≤ L := le_max_left ..
  refine ⟨L^3 * C * L, by positivity, ?_⟩
  filter_upwards [ge_mem_nhds (show a < a/2 by linarith)] with b hb x
  obtain ⟨s, rfl⟩ := onto (show b < 0 from hb.trans_lt (by linarith))
  let r := (exp (-s))⁻¹
  have pe := Real.exp_pos (-s)
  have pr : 0 < r := inv_pos.mpr pe
  have hr : r ≤ L :=
    (inv_anti₀ (Real.sqrt_pos.mpr (neg_pos.mpr ha)) (by
      unfold t at hb
      exact Real.sqrt_le_iff.mpr ⟨pe.le, by linarith⟩)).trans
      (le_max_right ..)
  have id : (d.h (t s) : R3 → R3) = (fun x => r • d.W s (r • x)) := by
    funext y; rw [formula]
    simp [r, smul_smul, pe.ne']
  rw [id]
  have e : r * (1 + ‖x‖) ≤ L * (1+‖r • x‖) := by
    rw [norm_smul, Real.norm_of_nonneg pr.le]
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ r * ‖x‖ by positivity)]
  refine ((((j s (r • x)).scale hl).precomp_smul pr.le e).const_smul r).weaken ?_
  rw [Real.norm_of_nonneg pr.le]
  field_simp
  exact e

def ω (a : ℝ) := curl (d.h a)

open Flux

theorem fading : Fading ν (fun a => (d.h a : R3 → R3)) d.ω := by
  obtain ⟨_, _, _, _, _, lim⟩ := d.realizes
  have h := lim.solution
  refine ⟨d.visc.1, fun a ha => ?_, fun a ha x => ?_⟩
  · obtain ⟨C, pc, j⟩ := d.ancient_jet ha
    refine ⟨54*C, ?_⟩
    filter_upwards [j, gt_mem_nhds ha] with b jb hb
    have c : ContDiff ℝ 3 (d.h b) := contDiff_iff_contDiffAt.mpr fun x => (jb x).smooth
    have jw x : JetBoundAt 2 1 (1+‖x‖) (d.ω b) x (9*C * tail x^2) := by
      refine ((jb x).curl (k := 2) (by positivity)).weaken ?_
      norm_num [pdCost, tail]
      exact le_of_eq (by field_simp; norm_num)
    have gt x : 0 < 1+‖(x : R3)‖ := by positivity
    refine ⟨by positivity, c.of_le (by decide), (solenoidal_iff_coordDivergence
      (c.of_le (by decide))).mp (h.div b hb), ?_, rfl, contDiff_curl c (by decide), ?_, ?_, ?_, ?_, ?_⟩
    · intro hz
      exact lim.not_lp b hb (hz.symm ▸ MeasureTheory.MemLp.zero)
    · intro x
      refine (jb x).norm_le.trans ?_
      unfold tail
      field_simp
      norm_num
    · intro x
      exact (jw x).norm_le.trans (by gcongr; norm_num)
    · intro x
      refine ((jb x).fderiv_le (gt x) (by decide)).trans ?_
      unfold tail
      field_simp
      norm_num
    · intro x
      exact ((jw x).fderiv_le (gt x) (by decide)).trans
        ((div_le_self (by positivity) (by simp)).trans (by gcongr; norm_num))
    · intro x
      refine ((jw x).coordLaplacian (k := 0) (gt x)).norm_le.trans ?_
      norm_num [lapCost, pdCost, tail]
      field_simp
      nlinarith [norm_nonneg x]
  · let u := bcfToLp ℝ (d.h (a-1))
    have eq b (bh : b ∈ Ioo (a-1) 0) :
        BoundedMild.velocity ν u (b-(a-1)) = (d.h b : R3 → R3) := by
      rw [BoundedMild.velocity, ← (h.step bh.1 bh.2).2, contRep_bcfToLp]
    have i := sub_one_lt a
    have sol : Solenoidal u := (h.div _ (i.trans ha)).congr (bcfToLp_ae ..).symm
    have eqn := BoundedMild.curl_pde d.visc.1 sol ⟨sub_pos.mpr i, (h.step i ha).1⟩ x
    rw [eq a ⟨i, ha⟩, add_sub_right_comm] at eqn
    rw [← one_smul ℝ (rate ..)]
    refine (eqn.scomp_of_eq a ((hasDerivAt_id' a).sub_const (a-1)) rfl).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds i ha] with b hb'
    simp [eq b hb', ω]

/-! ## Large vorticity -/

theorem curl_turn (g : O3) {u : R3 → R3} (h : Differentiable ℝ u) (x : R3) :
    ‖curl (fun y => g (u (g⁻¹ y))) x‖ = ‖curl u (g⁻¹ x)‖ := by
  let L := O3.op g⁻¹
  have tr (v) : transp L v = g v := by
    apply ext_inner_right ℝ
    intro w
    rw [← dot_eq_inner, dot_transp, dot_eq_inner, ← g.inner_map_map]
    simp [L]
  have j y : jacobian L y = L := by rw [jacobian_eq_fderiv, L.fderiv]
  have e : pullOne L u = (fun y => g (u (g⁻¹ y))) := by funext y; simp [pullOne, j, tr, L]
  rw [← e, curl_pullOne L.contDiff.contDiffAt (h _), pullTwo, j]
  simp only [ofRealMat_real]
  have norm (v) : ‖v‖ = ‖L v‖ := (g⁻¹.norm_map v).symm
  rw [norm, ← mul_apply_eq_comp, mul_adjug,
    show L.det = O3.det g⁻¹ from rfl]
  simp [norm_smul, L]

def M := curlLevel d.W

def m (s : ℝ) := ⨆ x, d.M s x

theorem raw_curl (s) (x) :
    curl (d.W s) x = exp (-s)^2 • d.ω (t s) (exp (-s) • x) := by
  rw [formula, curl_op.const_smul, curl_op.comp_smul, smul_smul, ← sq]
  rfl

theorem M_eq (s) (x) :
    d.M s x = (exp (-s)^2 / 2) * ‖d.ω (t s) (exp (-s) • x)‖ := by
  rw [M, curlLevel, d.raw_curl, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  ring

theorem m_eq (s) :
    d.m s = (exp (-s)^2 / 2) * Flux.peak (d.ω (t s)) := by
  simp_rw [m, d.M_eq]
  rw [Flux.peak, Real.mul_iSup_of_nonneg (by positivity)]
  have h : Function.Surjective (fun x : R3 => exp (-s) • x) := fun y =>
    ⟨(exp (-s))⁻¹ • y, smul_inv_smul₀ (Real.exp_pos _).ne' _⟩
  exact h.iSup_comp (fun x => (exp (-s)^2 / 2) * ‖d.ω (t s) x‖)

theorem bounded (s) : BddAbove (range (d.M s)) := by
  refine ⟨d.m s, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [M_eq, m_eq]
  exact mul_le_mul_of_nonneg_left (le_ciSup (d.fading.bdd (negative s)) _) (by positivity)

theorem continuous : Continuous d.m := by
  rw [funext d.m_eq]
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun s => ?_)
  exact (d.fading.peak_cont (negative s)).comp (by unfold t; fun_prop)

theorem joint : Continuous (fun z : ℝ × R3 => d.M z.1 z.2) := by
  simp_rw [M_eq]
  refine Continuous.mul (by fun_prop) (.norm (continuous_iff_continuousAt.mpr fun z => ?_))
  exact (d.fading.joint (negative z.1)).comp
    (f := fun y : ℝ × R3 => (t y.1, exp (-y.1) • y.2)) (by unfold t; fun_prop)

-- Enstrophy in physical variables at phase s.
def J (s : ℝ) : ℝ := ∫ x, ‖d.ω (t s) x‖ ^ 2

theorem pos (s) : 0 < d.J s := d.fading.positive (negative _)

theorem scale (s) : exp (-s) * d.J s = ∫ x, ‖curl (d.W s) x‖ ^ 2 := by
  simp only [raw_curl, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _
    (fun x => ‖d.ω (t s) x‖ ^ 2) _ (hR := (Real.exp_pos _).le),
    finrank_euclideanSpace_fin, smul_eq_mul, J]
  field_simp

theorem grows (a) : d.J (a+d.D) = exp d.D * d.J a := by
  have e : d.W (a+d.D) = (fun x => d.R (d.W a (d.R⁻¹ x))) := funext (d.periodic a)
  have q : exp (-(a+d.D)) * d.J (a+d.D) = exp (-a) * d.J a := by
    rw [d.scale, d.scale]
    simp_rw [e, curl_turn _ ((d.smooth a).differentiable (by decide))]
    exact d.R⁻¹.measurePreserving.integral_comp d.R⁻¹.toHomeomorph.measurableEmbedding
      (fun x => ‖curl (d.W a) x‖ ^ 2)
  rw [neg_add, Real.exp_add, Real.exp_neg d.D, mul_assoc] at q
  exact (inv_mul_eq_iff_eq_mul₀ (Real.exp_pos _).ne').mp
    (mul_left_cancel₀ (Real.exp_pos _).ne' q)

theorem average (a : ℝ) : 1/4 < (∫ s in a..a+d.D, d.m s) / d.D := by
  -- Compare via derivatives; no need to check continuity of J'.
  suffices StrictMono (fun x => 4 * (∫ s in a..x, d.m s) - log (d.J x)) by
    have h := this (lt_add_of_pos_right a d.D_pos)
    dsimp only at h
    rw [intervalIntegral.integral_same, d.grows,
      Real.log_mul (Real.exp_pos _).ne' (d.pos a).ne', Real.log_exp] at h
    rw [lt_div_iff₀ d.D_pos]
    linarith
  apply strictMono_of_deriv_pos
  intro s
  have ht : HasDerivAt t (exp (-s)^2) s := by
    unfold t
    convert! ((((hasDerivAt_id' s).neg.exp.pow 2).div_const 2).neg) using 1
    push_cast
    dsimp
    ring
  obtain ⟨b, db, lt⟩ := d.fading.strict (negative s)
  have derivJ : HasDerivAt d.J (b * exp (-s)^2) s := db.comp _ ht
  have prim := intervalIntegral.integral_hasDerivAt_right (d.continuous.intervalIntegrable a s)
    d.continuous.stronglyMeasurable.stronglyMeasurableAtFilter d.continuous.continuousAt
  rw [((prim.const_mul 4).fun_sub (derivJ.log (d.pos s).ne')).deriv,
    sub_pos, div_lt_iff₀ (d.pos s), m_eq]
  exact (mul_lt_mul_of_pos_right lt (by positivity)).trans_eq
    (by change _ * d.J s * _ = _; ring)

end Tale

/-! ## Boundary obstruction to following large vorticity -/

variable {ν n P V : ℝ}

namespace Persistence

variable (p : Persistence ν)

def high : Set (ℝ × R3) :=
  {z | z.1 ∈ Ico 0 p.T ∧ 0.03 < (p.T-z.1) * ‖curl (p.vel z.1) z.2‖}

def wall (i : ℕ) (z : ℝ × R3) : ℝ :=
  max (p.τ i - z.1) (dist z.2 (p.center i z.1) - p.size i)

variable {p} {g : Meter} (h : p.Good g n P)

include h

/-- Projecting to the wall value, high points avoid zero. -/
theorem avoid {z} (hz : z ∈ p.high) {i} (hi : 0 < i) : p.wall i z ≠ 0 := by
  intro hw
  have hw' := hw.le
  rw [wall, max_le_iff, sub_nonpos, sub_nonpos] at hw'
  obtain ⟨ht, hx⟩ := hw'
  have low : p.ℓ i ^ 2 * ‖curl (p.vel z.1) z.2‖ < 0.01 := by
    rcases max_choice (p.τ i - z.1) (dist z.2 (p.center i z.1) - p.size i) with hm|hm
    · rw [← sub_eq_zero.mp (hm.symm.trans hw)] at hx ⊢
      exact h.birth i hi z.2 (Or.inr hx)
    · exact h.lateral i hi z.1 ⟨ht, hz.1.2⟩ z.2 (sub_eq_zero.mp (hm.symm.trans hw))
  have b := mul_le_mul_of_nonneg_right
    ((sub_le_sub_left ht p.T).trans (h.remaining i).2) (norm_nonneg (curl (p.vel z.1) z.2))
  linarith [hz.2]

theorem shell_at {z} (hz : z ∈ p.high) :
    ∃ e i, i ≤ e ∧ z.1 ∈ p.epoch e ∧ z.2 ∈ p.shell i e z.1 := by
  classical
  obtain ⟨e, he⟩ := h.cover hz.1
  let i := Nat.findGreatest (fun k => z.2 ∈ p.room k z.1) e
  refine ⟨e, i, Nat.findGreatest_le _, he, Nat.findGreatest_spec
    (P := fun k => z.2 ∈ p.room k z.1) (Nat.zero_le e) (Or.inl rfl),
    fun hi => not_lt.mp fun hy => ?_⟩
  exact Nat.not_succ_le_self i (Nat.le_findGreatest hi (Or.inr hy.le))

/-- Bounds on ratio of remaining times on the high set. -/
theorem cost {a b} {S} (hs : IsPreconnected S) (sub : S ⊆ p.high)
    (ha : a ∈ S) (hb : b ∈ S) :
    p.T - a.1 ≤ 100 * P * (p.T - b.1) := by
  obtain ⟨e, i, hi, bt, bx⟩ := shell_at h (sub hb)
  have ht : p.τ i ≤ a.1 := by
    rcases i.eq_zero_or_pos with rfl|ip
    · rw [h.start]; exact (sub ha).1.1
    have f : Continuous (p.wall i) := by
      unfold wall; have := h.continuous i; fun_prop
    by_contra! hn
    have u : 0 ∈ Icc (p.wall i b) (p.wall i a) := by
      rw [mem_Icc, wall, wall, max_le_iff, sub_nonpos, sub_nonpos]
      exact ⟨⟨((strictMono_nat_of_lt_succ h.next).monotone hi).trans bt.1,
        bx.1.resolve_left ip.ne'⟩, (sub_nonneg.mpr hn.le).trans (le_max_left ..)⟩
    obtain ⟨z, hz, w⟩ := hs.intermediate_value hb ha f.continuousOn u
    exact avoid h (sub hz) ip w
  have q : p.ℓ i ^ 2 * ‖curl (p.vel b.1) b.2‖ ≤ P := by
    refine le_trans ?_ (h.layer i e hi b.1 bt b.2 fun lt => by
      linarith [bx.2 lt, dist_nonneg (x := b.2) (y := p.center (i+1) b.1)])
    exact le_add_of_nonneg_of_le (mul_nonneg (h.pos _).le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (by simp) (sq_nonneg _))
  refine ((sub_le_sub_left ht p.T).trans (h.remaining i).2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (sub hb).2.le (sq_nonneg (p.ℓ i)),
    mul_le_mul_of_nonneg_right q (sub_nonneg.mpr (sub hb).1.2.le)]

end Persistence

namespace Tale

variable {A : Set (Plume ν)} (d : Tale A n P V)

/-- The physical image of a point. -/
def lift (k : ℕ) (z : ℝ × R3) : ℝ × R3 :=
  (d.p.T - exp (-d.σ k z.1)^2/2, d.p.z + exp (-d.σ k z.1) • d.fitted k z.2)

/-- Transfer back to the history, uniformly over points with
a fixed positive vorticity margin. -/
theorem lifted {ε : ℝ} (he : 0 < ε) :
    ∃ L, ∀ k z, L ≤ d.σ k z.1 → 0.03 + ε ≤ d.M z.1 z.2 →
      d.lift k z ∈ d.p.high := by
  obtain ⟨L, h⟩ := eventually_atTop.mp
    (((tendsto_zoomTime d.p.T).eventually (le_mem_nhds d.good.toGood.T_pos)).and
      (d.error_small 1 (ε := ε/3) (by positivity)))
  refine ⟨L, fun k z le big => ⟨⟨(h _ le).1, zoomTime_lt ..⟩, ?_⟩⟩
  let g := d.fitted k
  let s := d.σ k z.1
  let f := fun x => g (d.W z.1 (g⁻¹ x))
  have dw := (d.smooth z.1).differentiable (by decide)
  have df : Differentiable ℝ f := g.differentiable.comp (dw.comp g⁻¹.differentiable)
  have e := (h _ le).2 (g z.2)
  have id : d.p.Z s = f + d.error s := by
    exact sub_eq_iff_eq_add.mp (d.tracked k z.1).symm
  have b : 0.03 < ‖curl (d.p.Z s) (g z.2)‖ / 2 := by
    rw [id, curl_op.add_pi (df _) (e.smooth.differentiableAt (by decide))]
    have lo : 0.03 + ε ≤ ‖curl f (g z.2)‖ / 2 := by
      unfold f
      rw [curl_turn _ dw, show g⁻¹ (g z.2) = z.2 by simp]
      exact big
    have hi : ‖curl (d.error s) (g z.2)‖ ≤ ε :=
      ((e.order (show 1 ≤ 3 by decide) |>.curl (k := 0) one_pos).norm_le).trans (by
        norm_num [pdCost]; linarith)
    have tr := norm_sub_le (curl f (g z.2) + curl (d.error s) (g z.2))
      (curl (d.error s) (g z.2))
    rw [add_sub_cancel_right] at tr
    linarith
  unfold Plume.Z at b
  rw [curl_op.const_smul,
    curl_op.comp_smul (fun x => d.p.vel _ (d.p.z + x)), curl_op.comp_add_left,
    smul_smul, ← sq, norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_div_right_comm] at b
  dsimp only [lift]; rw [sub_sub_cancel]
  exact b

public theorem tests : CurlTests d.W d.D P := by
  let U := {z : ℝ × R3 | 0.03 < d.M z.1 z.2}
  have ho : IsOpen U := isOpen_lt continuous_const d.joint
  refine ⟨d.bounded, d.continuous, d.average, fun z y hy => ?_⟩
  change y ∈ connectedComponentIn U z at hy
  have hz : z ∈ U := by
    by_contra no
    rw [connectedComponentIn_eq_empty no] at hy
    contradiction
  have pc : IsPathConnected (connectedComponentIn U z) :=
    ho.connectedComponentIn.isConnected_iff_isPathConnected.mp
      ⟨⟨y, hy⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨w, hw⟩ := pc.joinedIn z (mem_connectedComponentIn hz) y hy
  let K := range w
  have hz' : z ∈ K := ⟨0, w.source⟩
  have hy' : y ∈ K := ⟨1, w.target⟩
  have c : IsCompact K := isCompact_range w.continuous
  obtain ⟨z₀, hz₀, low⟩ := c.exists_isMinOn ⟨z, hz'⟩ d.joint.continuousOn
  have pos : 0.03 < d.M z₀.1 z₀.2 := by
    obtain ⟨a, rfl⟩ := hz₀
    exact connectedComponentIn_subset U z (hw a)
  obtain ⟨L, h⟩ := d.lifted (sub_pos.mpr pos)
  obtain ⟨b, hb⟩ := (c.image continuous_fst).bddBelow
  obtain ⟨k, hk⟩ := ((d.later b).eventually (eventually_ge_atTop L)).exists
  have sub : d.lift k '' K ⊆ d.p.high := by
    rintro _ ⟨x, hx, rfl⟩
    apply h k x
    · refine hk.trans ?_; unfold σ; gcongr
      exact hb ⟨x, hx, rfl⟩
    · rw [add_sub_cancel]; exact low hx
  have co : IsPreconnected (d.lift k '' K) :=
    (isPreconnected_range w.continuous).image _ (Continuous.continuousOn (by
      unfold lift σ; fun_prop))
  have bound a (ha : a ∈ K) b (hb : b ∈ K) : b.1 - a.1 ≤ log (100*P)/2 := by
    have q := Persistence.cost d.good co sub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    dsimp only [lift] at q
    rw [sub_sub_cancel, sub_sub_cancel, ← mul_div_assoc,
      div_le_div_iff_of_pos_right (by norm_num)] at q
    have p : 0 < P := by linarith [d.bill, d.high]
    have l := Real.log_le_log (by positivity) q
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_exp, Real.log_exp] at l
    unfold σ at l
    push_cast at l
    linarith
  exact abs_sub_le_iff.mpr ⟨bound y hy' z hz', bound z hz' y hy'⟩

/-! ## Movement -/

/-- Viscosity-one formula. -/
public theorem converted (s : ℝ) (x : R3) :
    (F s d.y).bcf x = V • d.W s (V⁻¹ • x) := by
  convert! d.unit s (V⁻¹ • x)
  rw [smul_inv_smul₀ d.posV.ne']

public theorem unit_tests :
    CurlTests (fun s => (F s d.y).bcf) d.D P := by
  let f := fun s => (F s d.y).bcf
  let m := curlLevel (fun s => f s)
  have eq s x : m s x = d.M s (V⁻¹ • x) := by
    dsimp only [m, f, M, curlLevel]
    rw [funext (d.converted s), curl_op.const_smul, curl_op.comp_smul,
      smul_inv_smul₀ d.posV.ne']
  have sup s : (⨆ x, m s x) = d.m s := by
    have surj : Function.Surjective (fun x : R3 => V⁻¹ • x) :=
      fun y => ⟨V • y, inv_smul_smul₀ d.posV.ne' y⟩
    simp_rw [eq]
    exact surj.iSup_comp _
  change CurlTests (fun s => f s) d.D P
  refine ⟨fun s => (d.bounded s).mono ?_, ?_, ?_, fun z y hy => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (eq s x).symm⟩
  · rw [funext sup]
    exact d.continuous
  · intro a
    rw [funext sup]
    exact d.average a
  · let u : ℝ × R3 → ℝ × R3 := fun a => (a.1, V⁻¹ • a.2)
    let S := {a : ℝ × R3 | 0.03 < m a.1 a.2}
    change y ∈ connectedComponentIn S z at hy
    have hz : z ∈ S := by
      by_contra no
      rw [connectedComponentIn_eq_empty no] at hy
      contradiction
    apply d.tests.gap (u z) (u y)
    have c : Continuous u := by unfold u; fun_prop
    refine (isPreconnected_connectedComponentIn.image _ c.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hz, rfl⟩ ?_ ⟨_, hy, rfl⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (show 0.03 < m a.1 a.2 from connectedComponentIn_subset S z ha).trans_eq (eq ..)

variable [SpaceTheory] [FlowTheory] [PoseGeometry]

theorem moving : d.profile.Moving := by
  by_contra no
  obtain ⟨a, h⟩ := PoseGeometry.rigid d.mem no
  let g (s : ℝ) := expRot (s • a)
  have e s : d.W s = fun x => g s (d.W 0 ((g s)⁻¹ x)) := by
    funext x
    apply smul_right_injective _ d.posV.ne'
    change V • rawState d.h s x = V • g s (rawState d.h 0 _)
    rw [← d.unit, h, bcf_rotate, map_smul, ← map_smul (g s), ← d.unit, F_zero]
  have level s x : d.M s x = d.M 0 ((g s)⁻¹ x) := by
    unfold M curlLevel
    rw [e s, curl_turn _ ((d.smooth 0).differentiable (by decide))]
  obtain ⟨x, hx⟩ : ∃ x, 1/4 < d.M 0 x := by
    by_contra! low
    have f s : d.m s ≤ 1/4 := ciSup_le fun y => (level ..).trans_le (low _)
    have i := intervalIntegral.integral_mono (μ := volume) d.D_pos.le
      (d.continuous.intervalIntegrable ..) intervalIntegrable_const (show d.m ≤ _ from f)
    rw [intervalIntegral.integral_const, smul_eq_mul] at i
    have b := d.average 0
    rw [zero_add] at b
    linarith [(lt_div_iff₀ d.D_pos).mp b]
  let z (s : ℝ) := (s, g s x)
  have c := isPreconnected_range (show Continuous z by unfold z g; fun_prop)
  obtain ⟨s, hs⟩ := exists_gt (log (100 * P) / 2)
  have b : |s-0| ≤ log (100 * P) / 2 := by
    refine d.tests.gap (z s) (z 0) (c.subset_connectedComponentIn ⟨s, rfl⟩ ?_ ⟨0, rfl⟩)
    rintro _ ⟨t, rfl⟩
    change 0.03 < d.M t (g t x)
    rw [level, show (g t)⁻¹ (g t x) = x by simp]
    linarith
  exact hs.not_ge ((le_abs_self s).trans (by simpa using b))

public theorem shape : ∃ s, ∀ g : O3,
    d.W s ≠ (fun x => g (d.W 0 (g⁻¹ x))) ∧ F s d.y ≠ rotate g d.y := by
  obtain ⟨s, hs⟩ := (d.profile.moving_iff d.mem).mp d.moving
  refine ⟨s, fun g => ⟨fun h => hs g ?_, hs g⟩⟩
  have r := d.profile.returning d.mem
  apply E.ext
  filter_upwards [(r.shift s).goodRep.ae, (r.goodRep.rotate g).ae] with x hx hx'
  rw [hx, hx', bcf_rotate, d.converted, h]
  conv_rhs => rw [← F_zero d.y, d.converted]
  simp only [map_smul]

end Tale
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
