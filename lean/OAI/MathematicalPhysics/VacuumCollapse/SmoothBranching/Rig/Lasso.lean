module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Lasso.RigNHingeAbel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Cell
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LHopital

/-!
# Abel comparison for the strong sockets

We work at scalar shadow outputs: a center curve realizing a period
step, plus exponential tracking by an observed ray. See `Abel` for
the interface. As in N we match through the actual peeled wing using
Abel clocks, not a limiting approximate action.

* `Good.logρ_limit`, `Good.density_tends`: the n-step density
  converges and is stable; use a one-step summable drift.
* `Run.wing`, `Run.match_longitudinal`: tight scalar matching in
  the box. We formulate with an arbitrary parameter filter so that
  we can work locally uniformly with one late seam.
* `Data.label_result`: readout at the center has this density
  (up to period scaling). This uses only a germ of scalar dynamics
  realized on rays, not dynamics to or from the observation region.
* `Data.match_ray`: exact value at addresses for the observing rays.
* `pull_value`, `visible`: differentiate the observation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Lasso

set_option autoImplicit false
noncomputable section

section
open scoped RealArith

open Bichar Filter Set Real Function
open Hb hiding Phase
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {K r : ℝ} {f : ℝ → ℝ} {s : End} {t : ℝ}

/-! ### Scalar dynamics -/

def Peels (s : End) (r t : ℝ) : Prop := signed s t ∈ Ioo 0 r

namespace Peels
variable (h : Peels s r t)
include h

lemma abs_eq : |t| = signed s t := by rw [← abs_signed s t, abs_of_pos h.1]

lemma ne : t ≠ 0 := abs_pos.mp (h.abs_eq.symm ▸ h.1)

lemma mem : t ∈ Icc (-r) r :=
  abs_le.mp (h.abs_eq.trans_lt h.2).le

lemma eventually : ∀ᶠ z in 𝓝 t, Peels s r z :=
  (continuous_signed s).continuousAt.eventually (isOpen_Ioo.mem_nhds h)

end Peels

def orbit (f : ℝ → ℝ) (s : End) (n : ℕ) := (step f s)^[n]

lemma orbit_succ (f : ℝ → ℝ) (s : End) (n : ℕ) :
    orbit f s (n+1) = step f s ∘ orbit f s n := iterate_succ' ..

lemma cd_deriv {k l : ℕ∞ω} (h : ContDiffAt ℝ k f t) (hk : l + 1 ≤ k) :
    ContDiffAt ℝ l (deriv f) t :=
  (h.fderiv_right hk).clm_apply contDiffAt_const

lemma secant_aux (hf : DifferentiableOn ℝ f (Icc (-r) r)) {x y : ℝ}
    (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (h : x < y) :
    ∃ z ∈ Icc (-r) r, z ∈ Ioo x y ∧ f y - f x = deriv f z * (y-x) := by
  have sub := Icc_subset_Icc hx.1 hy.2
  have sub' := Ioo_subset_Icc_self.trans sub
  obtain ⟨z, hz, e⟩ := exists_deriv_eq_slope f h (hf.continuousOn.mono sub) (hf.mono sub')
  exact ⟨z, sub' hz, hz, ((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

-- Source and target of the nth step in forward time.

def pre (s : End) (n : ℕ) : ℕ := match s with
  | .stable => n
  | .unstable => n+1

def post (s : End) (n : ℕ) : ℕ := match s with
  | .stable => n+1
  | .unstable => n

lemma tends_pre (s : End) : Tendsto (pre s) atTop atTop := by
  cases s
  · exact tendsto_id
  · exact tendsto_add_atTop_nat 1

lemma tends_post (s : End) : Tendsto (post s) atTop atTop := by
  cases s
  · exact tends_pre .unstable
  · exact tends_pre .stable

namespace Good
open SmoothBranching.Extensions
variable (hf : Good K r f)
include hf

lemma pos : 0 < K := lt_of_lt_of_le one_pos hf.bound

lemma zero_mem : 0 ∈ Icc (-r) r := ⟨neg_nonpos.mpr hf.radius.le, hf.radius.le⟩

lemma deriv_pos (ht : t ∈ Icc (-r) r) : 0 < deriv f t :=
  (inv_pos.mpr hf.pos).trans_le (hf.lower _ (abs_le.mpr ht))

lemma diffOn : DifferentiableOn ℝ f (Icc (-r) r) :=
  fun _ h => ((hf.cd _ (abs_le.mpr h)).differentiableAt (by decide)).differentiableWithinAt

lemma decrease {x y : ℝ} (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (h : x < y) :
    deriv f y < deriv f x ∧ deriv f x - deriv f y ≤ K * (y-x) := by
  have hd : DifferentiableOn ℝ (deriv f) (Icc (-r) r) :=
    fun _ hx => ((cd_deriv (hf.cd _ (abs_le.mpr hx)) (l := 1)
      (by decide)).differentiableAt (by decide)).differentiableWithinAt
  obtain ⟨z, hz, -, e⟩ := secant_aux hd hx hy h
  have h' := sub_pos.mpr h
  obtain ⟨lo, hi⟩ := hf.parabola _ (abs_le.mpr hz)
  have neg := hi.trans_lt (neg_neg_of_pos (inv_pos.mpr hf.pos))
  constructor
  · rarith [e, neg * h']
  · rarith [e, lo * h']

lemma secant {x y : ℝ} (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (h : x < y) :
    ∃ d ∈ Ioo (deriv f y) (deriv f x), f y - f x = d * (y-x) := by
  obtain ⟨z, hz, hz', e⟩ := secant_aux hf.diffOn hx hy h
  exact ⟨_, ⟨(hf.decrease hz hy hz'.2).1, (hf.decrease hx hz hz'.1).1⟩, e⟩

lemma lt (ht : t ∈ Icc (-r) r) (hne : t ≠ 0) : f t < t := by
  rcases hne.lt_or_gt with hn|hp
  · obtain ⟨d, ⟨a, _⟩, e⟩ := hf.secant ht hf.zero_mem hn
    rw [hf.one] at a
    rarith [e, hf.zero, a * hn]
  · obtain ⟨d, ⟨_, a⟩, e⟩ := hf.secant hf.zero_mem ht hp
    rw [hf.one] at a
    rarith [e, hf.zero, a * hp]

lemma undo (t : ℝ) : f (step f .unstable t) = t :=
  rightInverse_invFun hf.bijective.2 _

lemma inward (ht : Peels s r t) :
    Peels s r (step f s t) ∧ |step f s t| < |t| := by
  suffices signed s (step f s t) ∈ Ioo 0 (signed s t) by
    have h : Peels s r (step f s t) := ⟨this.1, this.2.trans ht.2⟩
    exact ⟨h, by rw [h.abs_eq, ht.abs_eq]; exact this.2⟩
  have h := hf.lt ht.mem ht.ne
  cases s with
  | stable =>
    have ht' : 0 < t := ht.1
    obtain ⟨d, hd, e⟩ := hf.secant hf.zero_mem ht.mem ht'
    have d_pos := (hf.deriv_pos ht.mem).trans hd.1
    exact ⟨show 0 < f t by rarith [e, hf.zero, d_pos * ht'], h⟩
  | unstable =>
    have ht' : t < 0 := neg_pos.mp ht.1
    obtain ⟨u, hu, e⟩ := intermediate_value_Ioo ht'.le (hf.diffOn.continuousOn.mono
      (Icc_subset_Icc ht.mem.1 hf.zero_mem.2)) (show t ∈ _ from ⟨h, ht'.trans_eq hf.zero.symm⟩)
    have : step f .unstable t = u := hf.bijective.1 ((hf.undo _).trans e.symm)
    rw [this]
    exact ⟨neg_pos.mpr hu.2, neg_lt_neg hu.1⟩

lemma peels (ht : Peels s r t) (n : ℕ) : Peels s r (orbit f s n t) := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [orbit_succ]; exact (hf.inward ih).1

variable {I : Type} {l : Filter I} {F : I → ℝ → ℝ}

lemma invertible (ht : t ∈ Icc (-r) r) : (fderiv ℝ f t).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (deriv f t) (hf.deriv_pos ht).ne'), ?_⟩
  ext
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply, one_mul]
  rfl

lemma step_tends (h : ∀ᶠ i in l, Good K r (F i)) (hc : TendsCOn 1 l F f (Icc (-r) r))
    (ht : Peels s r t) : TendsCAt 1 l (fun i => step (F i) s) (step f s) t := by
  cases s
  · exact hc _ ht.mem
  · have hu := (hf.inward ht).1.mem
    rw [← hf.undo t]
    exact (hc _ hu).inverse le_rfl (hf.invertible hu)
      ((tendsto_fst.eventually h).mono fun _ hi => leftInverse_invFun hi.bijective.1 _)
      (.of_forall (leftInverse_invFun hf.bijective.1))

lemma orbit_tends (h : ∀ᶠ i in l, Good K r (F i)) (hc : TendsCOn 1 l F f (Icc (-r) r))
    (ht : Peels s r t) (n : ℕ) :
    TendsCAt 1 l (fun i => orbit (F i) s n) (orbit f s n) t := by
  induction n with
  | zero => exact tendsCAt_id
  | succ n ih =>
    simp only [orbit_succ]
    exact ih.andThen (hf.step_tends h hc (hf.peels ht n))

lemma orbit_diff (ht : Peels s r t) (n : ℕ) : DifferentiableAt ℝ (orbit f s n) t :=
  (hf.orbit_tends (l := pure ()) (F := fun _ => f) (.of_forall fun _ => hf)
    (fun _ hx => ((hf.cd _ (abs_le.mpr hx)).of_le (by decide)).tendsCAt) ht n
  ).contDiffAt.differentiableAt (by decide)

lemma forward (s : End) (n : ℕ) (t : ℝ) :
    f (orbit f s (pre s n) t) = orbit f s (post s n) t := by
  cases s <;> rw [pre, post, orbit_succ]
  · rfl
  · exact hf.undo _

lemma smaller (ht : Peels s r t) : Antitone (fun n => |orbit f s n t|) :=
  antitone_nat_of_succ_le fun n => by
    rw [orbit_succ]
    exact (hf.inward (hf.peels ht n)).2.le

lemma tends_zero (ht : Peels s r t) : Tendsto (fun n => orbit f s n t) atTop (𝓝 0) := by
  let a := fun n => orbit f s n t
  have ha : Antitone (fun n => |a n|) := hf.smaller ht
  have hb := tendsto_atTop_ciInf ha ⟨0, forall_mem_range.mpr fun _ => abs_nonneg _⟩
  have he : ∃ x, Tendsto a atTop (𝓝 x) := by
    refine ⟨_, (((continuous_signed s).tendsto _).comp hb).congr
      (fun n => ?_)⟩
    change signed s |orbit f s n t| = _
    rw [(hf.peels ht n).abs_eq]
    cases s
    · rfl
    · exact neg_neg _
  obtain ⟨x, hx⟩ := he
  have xm := isClosed_Icc.mem_of_tendsto hx (.of_forall fun n => (hf.peels ht n).mem)
  have e : f x = x := tendsto_nhds_unique_of_eventuallyEq
    ((hf.cd _ (abs_le.mpr xm)).continuousAt.tendsto.comp (hx.comp (tends_pre s)))
    (hx.comp (tends_post s)) (.of_forall fun n => hf.forward s n t)
  have : x = 0 := by_contra fun h => (hf.lt xm h).ne e
  exact this ▸ hx

lemma tends_zero_joint {T : I → ℝ} (ht : Peels s r t) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun z : ℕ × I => orbit f s z.1 (T z.2)) (atTop ×ˢ l) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hf.tends_zero ht) ε hε).exists
  rw [dist_zero_right] at hn
  have hu := (((hf.orbit_diff ht n).continuousAt.tendsto.comp hT).norm).eventually
    (gt_mem_nhds hn)
  filter_upwards [tendsto_snd.eventually hu, tendsto_fst.eventually (eventually_ge_atTop n),
    (hT.comp tendsto_snd).eventually ht.eventually] with z hz hn hm
  rw [dist_zero_right]
  exact (hf.smaller hm hn).trans_lt hz

lemma gap (ht : Peels s r t) : 0 < t - f t := sub_pos.mpr (hf.lt ht.mem ht.ne)

lemma deriv_forward (ht : Peels s r t) (n : ℕ) :
    deriv (orbit f s (post s n)) t =
      deriv f (orbit f s (pre s n) t) * deriv (orbit f s (pre s n)) t := by
  have e : orbit f s (post s n) = f ∘ orbit f s (pre s n) := funext fun _ => (hf.forward ..).symm
  rw [e]
  exact deriv_comp _ ((hf.cd _ (abs_le.mpr (hf.peels ht _).mem)).differentiableAt (by decide))
    (hf.orbit_diff ht _)

lemma orbit_pos (ht : Peels s r t) (n : ℕ) : 0 < deriv (orbit f s n) t := by
  induction n with
  | zero => exact (deriv_id t).symm ▸ one_pos
  | succ n ih =>
    have e : 0 < deriv (orbit f s (post s n)) t ↔ 0 < deriv (orbit f s (pre s n)) t := by
      rw [hf.deriv_forward ht]
      exact mul_pos_iff_of_pos_left (hf.deriv_pos (hf.peels ht _).mem)
    cases s
    · exact e.mpr ih
    · exact e.mp ih

/-! ### Clock density

Write `logρ` for the log of the n-step approximation. Its drift
is summable: bounded by `K²` times the corresponding step length,
since it compares `f'` with a secant.
-/

def logρ (f : ℝ → ℝ) (s : End) (t : ℝ) (n : ℕ) : ℝ :=
  log (deriv (orbit f s n) t) - log (orbit f s n t - f (orbit f s n t))

lemma log_error {x y : ℝ} (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r)
    (h : y < x) (e : f x = y) :
    |log (y - f y) - log (x - f x) - log (deriv f x)| ≤ K^2 * (x-y) := by
  obtain ⟨d, hd, hd'⟩ := hf.secant hy hx h
  rw [e] at hd' ⊢
  have hp := hf.deriv_pos hx
  have dp := hp.trans hd.1
  have hg := sub_pos.mpr h
  rw [hd', Real.log_mul dp.ne' hg.ne', add_sub_cancel_right,
    abs_of_pos (sub_pos.mpr (Real.log_lt_log hp hd.1)), ← Real.log_div dp.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos dp hp)).trans ?_
  have hk : 1 ≤ deriv f x * K :=
    (inv_le_iff_one_le_mul₀ hf.pos).mp (hf.lower _ (abs_le.mpr hx))
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  rarith [hd.2, (hf.decrease hy hx h).2, hk * hf.pos * hg]

lemma drift (ht : Peels s r t) (n : ℕ) :
    dist (logρ f s t n) (logρ f s t (n+1)) ≤
      K^2 * (|orbit f s n t| - |orbit f s (n+1) t|) := by
  have bound : dist (logρ f s t (pre s n)) (logρ f s t (post s n)) ≤
      K^2 * (orbit f s (pre s n) t - orbit f s (post s n) t) := by
    have hx := hf.peels ht (pre s n)
    have hy := hf.peels ht (post s n)
    have e := hf.forward s n t
    have h := e.symm.trans_lt (hf.lt hx.mem hx.ne)
    rw [Real.dist_eq, logρ, logρ, hf.deriv_forward ht,
      Real.log_mul (hf.deriv_pos hx.mem).ne' (hf.orbit_pos ht _).ne']
    apply le_trans _ (hf.log_error hx.mem hy.mem h e)
    exact le_of_eq (congrArg abs (by rarith))
  rw [(hf.peels ht n).abs_eq, (hf.peels ht _).abs_eq]
  cases s
  · exact bound
  · rw [dist_comm, signed, signed, neg_sub_neg]
    exact bound

lemma tail (ht : Peels s r t) {n m : ℕ} (h : n ≤ m) :
    dist (logρ f s t n) (logρ f s t m) ≤ K^2 * |orbit f s n t| := by
  suffices dist (logρ f s t n) (logρ f s t m) ≤
      K^2 * (|orbit f s n t| - |orbit f s m t|) by
    rarith [this, sq_nonneg K * abs_nonneg (orbit f s m t)]
  induction m, h using Nat.le_induction with
  | base => rw [dist_self, sub_self, mul_zero]
  | succ m _ ih =>
    rarith [ih, hf.drift ht m, dist_triangle (logρ f s t n) (logρ f s t m) (logρ f s t (m+1))]

lemma small (ht : Peels s r t) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, K^2 * |orbit f s n t| < ε := by
  have h := (hf.tends_zero ht).abs.const_mul (K^2)
  rw [abs_zero, mul_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).exists

lemma exp_logρ (ht : Peels s r t) (n : ℕ) :
    rexp (logρ f s t n) = deriv (orbit f s n) t / (orbit f s n t - f (orbit f s n t)) := by
  rw [logρ, exp_sub, exp_log (hf.orbit_pos ht _), exp_log (hf.gap (hf.peels ht n))]

lemma logρ_limit (ht : Peels s r t) :
    0 < density f s t ∧ Tendsto (logρ f s t) atTop (𝓝 (log (density f s t))) := by
  have h : CauchySeq (logρ f s t) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := hf.small ht hε
    exact ⟨n, fun m hm => by rw [dist_comm]; exact (hf.tail ht hm).trans_lt hn⟩
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h
  have e : density f s t = rexp y := (hy.rexp.congr (hf.exp_logρ ht)).limUnder_eq
  rw [e, log_exp]
  exact ⟨exp_pos _, hy⟩

lemma density_limit (ht : Peels s r t) :
    Tendsto (fun n => deriv (orbit f s n) t / (orbit f s n t - f (orbit f s n t)))
      atTop (𝓝 (density f s t)) := by
  obtain ⟨hp, h⟩ := hf.logρ_limit ht
  rw [← exp_log hp]
  exact h.rexp.congr (hf.exp_logρ ht)

lemma error (ht : Peels s r t) (n : ℕ) :
    dist (logρ f s t n) (log (density f s t)) ≤ K^2 * |orbit f s n t| :=
  le_of_tendsto (tendsto_const_nhds.dist (hf.logρ_limit ht).2)
    ((eventually_ge_atTop n).mono fun _ hm => hf.tail ht hm)

lemma bound_density (ht : Peels s r t) :
    0 < density f s t ∧ |log (density f s t * (t-f t))| ≤ K^2 * |t| := by
  have h := hf.error ht 0
  have hp := (hf.logρ_limit ht).1
  refine ⟨hp, ?_⟩
  rw [Real.log_mul hp.ne' (hf.gap ht).ne']
  rw [dist_comm, Real.dist_eq, logρ, orbit, iterate_zero, deriv_id,
    log_one, zero_sub, sub_neg_eq_add] at h
  exact h

lemma density_tends (h : ∀ᶠ i in l, Good K r (F i))
    (hc : TendsCOn 1 l F f (Icc (-r) r))
    {T : I → ℝ} (ht : Peels s r t) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => density (F i) s (T i)) l (𝓝 (density f s t)) := by
  have peels_i := hT.eventually ht.eventually
  suffices Tendsto (fun i => log (density (F i) s (T i))) l (𝓝 (log (density f s t))) by
    rw [← exp_log (hf.logρ_limit ht).1]
    apply this.rexp.congr'
    filter_upwards [h, peels_i] with i hi hti using exp_log (hi.logρ_limit hti).1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε/3 := by rarith [hε]
  obtain ⟨n, hn⟩ := hf.small ht hε'
  have hx := hf.peels ht n
  have it := hf.orbit_tends h hc ht n
  have plot := (tendsto_id (x := l)).prodMk hT
  have val : Tendsto (fun i => orbit (F i) s n (T i)) l (𝓝 (orbit f s n t)) :=
    it.tendsto.comp plot
  have dv : Tendsto (fun i => deriv (orbit (F i) s n) (T i)) l (𝓝 (deriv (orbit f s n) t)) :=
    (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).continuous.continuousAt.tendsto.comp
      ((it.tendsto_fderiv le_rfl).comp plot)
  have tl : Tendsto (fun i => logρ (F i) s (T i) n) l (𝓝 (logρ f s t n)) :=
    (dv.log (hf.orbit_pos ht n).ne').sub ((val.sub
      ((it.andThen (hc _ hx.mem)).tendsto.comp plot)).log (hf.gap hx).ne')
  filter_upwards [h, peels_i, (val.abs.const_mul (K^2)).eventually (gt_mem_nhds hn),
    Metric.tendsto_nhds.mp tl _ hε'] with i hi hti hni hli
  apply (dist_triangle4 _ (logρ (F i) s (T i) n) (logρ f s t n) _).trans_lt
  rw [dist_comm]
  rarith [hf.error ht n, hi.error hti n, hn, hni, hli]

end Good

/-! ### Tracking in the box

A sequence of successive samples tending to the axis must be on the
corresponding wing. Two such sequences exponentially close have
*equal* longitudinal coordinates: otherwise the scalar gap could not
decay exponentially. We need these results eventually in a product
filter on step number × parameter, to differentiate later.
-/

variable {c : Cell} {P : ℝ} {g : Met} {e : ℝ → Phase}
variable {I : Type} {l : Filter I}

abbrev late (l : Filter I) : Filter (ℕ × I) := atTop ×ˢ l

def src (s : End) (z : ℕ × I) : ℕ × I := (pre s z.1, z.2)
def dst (s : End) (z : ℕ × I) : ℕ × I := (post s z.1, z.2)

lemma tends_src (s : End) : Tendsto (src s) (late l) (late l) :=
  ((tends_pre s).comp tendsto_fst).prodMk tendsto_snd

lemma tends_dst (s : End) : Tendsto (dst s) (late l) (late l) :=
  ((tends_post s).comp tendsto_fst).prodMk tendsto_snd

lemma trapped {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (d : ℕ × I → ℝ) (B : ℝ)
    (bound : ∀ᶠ z in late l, d z ≤ B)
    (step : ∀ᶠ z in late l, d z ≤ q * d (z.1+1, z.2)) :
    ∀ᶠ z in late l, d z ≤ 0 := by
  obtain ⟨U, hU, V, hV, h⟩ := eventually_prod_iff.mp (bound.and step)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hU
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop N),
    tendsto_snd.eventually hV] with ⟨n, i⟩ hn hi
  change N ≤ n at hn
  change V i at hi
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).mul_const B
  rw [zero_mul] at ht
  apply ge_of_tendsto ht
  refine .of_forall fun m => ?_
  change d (n, i) ≤ q^m * B
  induction m generalizing n with
  | zero => rw [pow_zero, one_mul]; exact (h (hN _ hn) hi).1
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact ((h (hN _ hn) hi).2).trans
      (mul_le_mul_of_nonneg_left (ih _ (Nat.le_succ_of_le hn)) hq.1.le)

structure Run (c : Cell) (s : End) (l : Filter I) (u : ℕ × I → BP) : Prop where
  tends : Tendsto u (late l) (𝓝 0)
  step : ∀ᶠ z in late l, c.chart.step (u (src s z)) = u (dst s z)

lemma secant_limit (h : ContDiffAt ℝ 1 f 0) {x y : I → ℝ}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0)) :
    ∃ d : I → ℝ, Tendsto d l (𝓝 (deriv f 0)) ∧
      ∀ i, f (x i) - f (y i) = d i * (x i - y i) := by
  have hd := ((h.hasStrictDerivAt (by decide)).hasStrictFDerivAt.isLittleO.tendsto_div_nhds_zero.comp
    (hx.prodMk_nhds hy)).add_const (deriv f 0)
  rw [zero_add] at hd
  refine ⟨_, hd, fun i => ?_⟩
  change _ = ((f (x i) - f (y i) - (x i - y i) * deriv f 0) / (x i - y i) + _) * _
  by_cases e : x i = y i
  · rw [e, sub_self, sub_self, mul_zero]
  rw [add_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr e)]
  rarith

lemma cell_cd (hc : c.Pinned P g) : ContDiffAt ℝ 5 c.chart.f 0 :=
  hc.valid.chart.cd_f (abs_le.mpr hc.valid.chart.zero_Icc)

namespace Run

variable (hc : c.Pinned P g) {u v : ℕ × I → BP} (hu : Run c s l u)
include hc hu

lemma small : ∀ᶠ z in late l, ‖u z‖ ≤ c.win.r :=
  hu.tends.norm.eventually (ge_mem_nhds (norm_zero.trans_lt hc.valid.chart.pos))

lemma wing : ∀ᶠ z in late l, s.embed (s.project (u z)) = u z := by
  obtain ⟨q, hq, h⟩ := hc.valid.chart.dynamics.transverse
  suffices ∀ᶠ z in late l, ‖side s.other (u z)‖ ≤ 0 from
    this.mono fun _ hz => (s.embed_project_iff _).mpr (norm_le_zero_iff.mp hz)
  refine trapped hq _ c.win.r ?_ ?_
  · exact (hu.small hc).mono fun z hz =>
      (norm_snd_le (s.other.project (u z))).trans ((s.other.norm_project_le _).trans hz)
  · filter_upwards [hu.step, (tends_src s).eventually (hu.small hc)] with z hz hz'
    have a := h _ hz'
    rw [hz] at a
    cases s
    · exact a.2
    · exact a.1

lemma axial : ∀ᶠ z in late l, c.chart.f (u z).1.1 = (c.chart.step (u z)).1.1 := by
  filter_upwards [hu.wing hc, hu.small hc] with z hz hz'
  have h := hc.valid.chart.step_wing (s := s) ((s.norm_project_le _).trans hz')
  rw [hz] at h
  rw [h, Hb.End.embed_apply, fst_wing]
  rfl

lemma scalar : ∀ᶠ z in late l, c.chart.f (u (src s z)).1.1 = (u (dst s z)).1.1 := by
  filter_upwards [hu.step, (tends_src s).eventually (hu.axial hc)] with z hz hz'
  rw [hz] at hz'
  exact hz'

lemma match_longitudinal (hv : Run c s l v) {B σ : ℝ} (hσ : 0 < σ)
    (h : ∀ᶠ z in late l, |(u z).1.1 - (v z).1.1| ≤ B * rexp (-σ * z.1)) :
    ∀ᶠ z in late l, (u z).1.1 = (v z).1.1 := by
  let Δ z := |(u z).1.1 - (v z).1.1|
  have hn z : 0 ≤ Δ z := abs_nonneg _
  have small : rexp (-σ/2) < 1 := exp_lt_one_iff.mpr (by rarith [hσ])
  have big : 1 < rexp (σ/2) := one_lt_exp_iff.mpr (by rarith [hσ])
  have gap : ∀ᶠ z in late l, Δ z ≤ rexp (σ/2) * Δ (z.1+1, z.2) := by
    obtain ⟨d, hd, e⟩ := secant_limit ((cell_cd hc).of_le (by decide))
      (hu.tends.fst_nhds.fst_nhds.comp (tends_src s)) (hv.tends.fst_nhds.fst_nhds.comp (tends_src s))
    rw [hc.valid.chart.dynamics.linear] at hd
    have hd' := hd.abs
    rw [abs_one] at hd'
    filter_upwards [hd'.eventually (Icc_mem_nhds small big), hu.scalar hc, hv.scalar hc]
      with z hz hz1 hz2
    have step : Δ (dst s z) = |d z| * Δ (src s z) := by
      dsimp [Δ]
      rw [← hz1, ← hz2, ← abs_mul]
      exact congrArg abs (e z)
    cases s
    · apply (inv_mul_le_iff₀ (exp_pos (σ/2))).mp
      rw [← exp_neg, ← neg_div]
      exact (mul_le_mul_of_nonneg_right hz.1 (hn z)).trans_eq step.symm
    · exact step.trans_le (mul_le_mul_of_nonneg_right hz.2 (hn _))
  suffices ∀ᶠ z in late l, Δ z * rexp (σ*z.1) ≤ 0 from
    this.mono fun z hz => sub_eq_zero.mp (abs_nonpos_iff.mp
      (nonpos_of_mul_nonpos_left hz (exp_pos _)))
  refine trapped ⟨exp_pos _, small⟩ _ B ?_ ?_
  · filter_upwards [h] with z hz
    rw [neg_mul, exp_neg, ← div_eq_mul_inv] at hz
    exact (le_div_iff₀ (exp_pos _)).mp hz
  · filter_upwards [gap] with z hz
    apply (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans_eq
    rw [mul_comm (rexp (σ/2)), mul_left_comm (rexp (-σ/2)), mul_assoc,
      ← exp_add, ← exp_add, Nat.cast_add, Nat.cast_one]
    exact congrArg (fun a => Δ _ * rexp a) (by rarith)

end Run

/-! ### Reading the center

Use the scalar coordinate `ax` of the center in the box. Its derivative at
zero is positive by the tautological form. On the tail of iterations,
samples are inside the wing so `ax` conjugates the scalar steps.
-/

def path (c : Cell) (e : ℝ → Phase) (x : ℝ) : BP := c.coords (e x)

def ax (c : Cell) (e : ℝ → Phase) (x : ℝ) : ℝ := (path c e x).1.1

structure Data (K r : ℝ) (f : ℝ → ℝ) (P : ℝ) (g : Met) (c : Cell)
    (e : ℝ → Phase) (s : End) (t : ℝ) : Prop where
  good : Good K r f
  pinned : c.Pinned P g
  center : Center P g c e f
  peels : Peels s r t

variable (h : Data K r f P g c e s t)

namespace Data
include h

lemma chart : Hb.Valid c.win (c.datum P g) c.chart := h.pinned.valid.chart

lemma outer : ‖(0:BP)‖ ≤ c.win.outer := by
  rw [norm_zero]; exact (h.chart.pos.trans h.chart.larger).le

def xseq (f : ℝ → ℝ) (s : End) (T : I → ℝ) (z : ℕ × I) :=
  orbit f s z.1 (T z.2)

lemma xseq_step (T : I → ℝ) (z) :
    f (xseq f s T (src s z)) = xseq f s T (dst s z) := h.good.forward ..

lemma tends_xseq {T : I → ℝ} (hT : Tendsto T l (𝓝 t)) :
    Tendsto (xseq f s T) (late l) (𝓝 0) := h.good.tends_zero_joint h.peels hT

variable [CellAPI]

lemma facts : c.Info P g := h.pinned.valid.facts

lemma inside : c.inside (e 0) := by
  rw [h.center.zero]
  exact h.facts.inside_dir (norm_zero.trans_lt h.chart.pos)

lemma inside_nhds : ∀ᶠ y in 𝓝 (e 0), c.inside y :=
  h.facts.isOpen_inside.mem_nhds h.inside

lemma coords_cd : ContDiffAt ℝ 5 c.coords (e 0) := h.facts.cd_coords h.inside

lemma path_zero : path c e 0 = 0 := by
  rw [path, h.center.zero]
  exact h.facts.coords_dir h.outer

lemma path_cd : ContDiffAt ℝ 1 (path c e) 0 :=
  (h.coords_cd.of_le (by decide : (1:ℕ∞ω) ≤ 5)).comp 0 h.center.cd

lemma ax_zero : ax c e 0 = 0 := by rw [ax, h.path_zero]; rfl

lemma ax_cd : ContDiffAt ℝ 1 (ax c e) 0 := h.path_cd.fst.fst

lemma taut_zero (v : BP) : taut (c.dir 0) (fderiv ℝ c.dir 0 v) = c.pitch 0 * v.1.1 := by
  have wing (s' : End) (u) :
      taut (c.dir 0) (fderiv ℝ c.dir 0 (s'.embed u)) = c.pitch 0 * u.1 := by
    have h0 := h.facts.taut (s := s') (x := 0) (by rw [norm_zero]; exact h.chart.pos.le) u
    rwa [map_zero] at h0
  have decomp : End.stable.embed v.1 + End.unstable.embed (0, v.2) = v := by
    exact Prod.ext (add_zero v.1) (zero_add v.2)
  conv_lhs => rw [← decomp, map_add]
  have add (x y z : Phase) : taut x (y+z) = taut x y + taut x z := dotProduct_add ..
  rw [add, wing, wing, mul_zero, add_zero]

lemma ax_pos : 0 < deriv (ax c e) 0 := by
  have eq : e =ᶠ[𝓝 0] c.dir ∘ path c e := by
    filter_upwards [h.center.orbit, h.center.cd.continuousAt.tendsto.eventually h.inside_nhds]
      with x hx hi
    exact ((h.facts.dir_coords hi).trans (normed_eq hx.1)).symm
  have hp := (h.path_cd.differentiableAt (by decide)).hasDerivAt
  have hd := ((h.facts.cd_dir (u := path c e 0)
    (by rw [h.path_zero]; exact h.outer)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hp
  have ha : deriv (ax c e) 0 = (deriv (path c e) 0).1.1 :=
    hp.differentiableAt.hasFDerivAt.fst.fst.hasDerivAt.deriv
  have pos := h.center.positive
  rw [eq.deriv_eq, hd.deriv, h.center.zero, h.path_zero, h.taut_zero, ← ha] at pos
  exact pos_of_mul_pos_right pos (h.facts.pitch_pos
    (by rw [norm_zero]; exact h.chart.pos.le)).le

lemma ax_sign : ∀ᶠ x in 𝓝 0, Peels s r x → 0 < signed s (ax c e x) := by
  obtain ⟨d, hd, a⟩ := secant_limit h.ax_cd tendsto_id tendsto_const_nhds
  filter_upwards [hd.eventually (lt_mem_nhds h.ax_pos)] with x hx
  intro hp
  have e' : ax c e x = d x * x := by simpa only [id_eq, h.ax_zero, sub_zero] using a x
  rw [e']
  cases s
  · exact mul_pos hx hp.1
  · rw [signed, ← mul_neg]; exact mul_pos hx hp.1

lemma path_step : ∀ᶠ x in 𝓝 0, c.chart.step (path c e x) = path c e (f x) := by
  filter_upwards [h.center.orbit, h.center.cd.continuousAt.tendsto.eventually h.inside_nhds]
    with x hx hi
  rw [path, path, ← h.facts.step_coords hi, hx.2.2]

variable {T : I → ℝ}

lemma path_run (hT : Tendsto T l (𝓝 t)) : Run c s l (path c e ∘ xseq f s T) := by
  constructor
  · exact h.path_zero ▸ h.path_cd.continuousAt.tendsto.comp (h.tends_xseq hT)
  · filter_upwards [(tends_src s).eventually ((h.tends_xseq hT).eventually h.path_step)]
      with z hz using hz.trans (congrArg _ (h.xseq_step T z))

lemma ax_step (hT : Tendsto T l (𝓝 t)) : ∀ᶠ z in late l,
    c.chart.f (ax c e (xseq f s T z)) = ax c e (f (xseq f s T z)) := by
  filter_upwards [(h.path_run hT).axial h.pinned, (h.tends_xseq hT).eventually h.path_step]
    with z hz hz' using hz.trans (congrArg (fun u => u.1.1) hz')

lemma ax_clock (hT : Tendsto T l (𝓝 t)) :
    ∀ᶠ z in late l, c.win.onClock s 0 (ax c e (xseq f s T z)) := by
  filter_upwards [(h.path_run hT).small h.pinned, (h.tends_xseq hT).eventually h.ax_sign,
    (hT.comp tendsto_snd).eventually h.peels.eventually] with z hz hs hp
  exact ⟨⟨le_rfl, h.chart.bound.le⟩, (norm_fst_le _).trans ((norm_fst_le _).trans hz),
    .inr (hs (h.good.peels hp _))⟩

end Data

/-! ### Center clock

Read the center after many steps, as a function of the initial
parameter. This value stabilizes locally by Abel's equation.
To compute its derivative, take the limit, using:

* derivative normalization for the chart clock;
* comparison of one-step displacements from the scalar conjugacy
  and strict differentiability of `ax`;
* quadratic normalization for the chart step;
* the definition of `density`.
-/

def label (f : ℝ → ℝ) (s : End) (c : Cell) (e : ℝ → Phase) (n : ℕ) (u : ℝ) : ℝ :=
  c.chart.clock s 0 (ax c e (orbit f s n u)) + index s n

lemma index_step (s : End) (n : ℕ) :
    (index s (post s n) : ℝ) = index s (pre s n) + 1 := by
  cases s <;> simp only [pre, post, index, Nat.cast_add, Nat.cast_one, Int.cast_add,
    Int.cast_one, Int.cast_neg]
  rarith

namespace Data
include h

lemma quadratic :
    Tendsto (fun a => (a - c.chart.f a) / a^2) (𝓝[≠] 0) (𝓝 1) := by
  have hc := cell_cd h.pinned
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun a => 1 - deriv c.chart.f a)
    (g' := fun a => 2*a)
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hc.eventually (by decide))]
      with a ha using (hasDerivAt_id' a).sub (ha.differentiableAt (by decide)).hasDerivAt
  · exact .of_forall fun a => by simpa using hasDerivAt_pow 2 a
  · exact mem_of_superset self_mem_nhdsWithin fun _ ha => mul_ne_zero two_ne_zero ha
  · have ht := tendsto_id.sub hc.continuousAt.tendsto
    rw [show c.chart.f 0 = 0 from h.pinned.zero, sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0:ℝ)))).pow 2
  · have hd := ((cd_deriv hc (l := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
    rw [h.chart.dynamics.quadratic, hasDerivAt_iff_tendsto_slope] at hd
    have ht := hd.neg.div_const 2
    rw [show -(-(2:ℝ))/2 = 1 by rarith] at ht
    apply ht.congr
    intro a
    rw [slope_def_field, h.chart.dynamics.linear, sub_zero, ← neg_div, neg_sub,
      div_div, mul_comm a]

lemma normalization :
    Tendsto (fun a => deriv (c.chart.clock s 0) a * (a - c.chart.f a))
      (𝓝[{a | 0 < signed s a}] 0) (𝓝 1) := by
  have ne : {a | 0 < signed s a} ⊆ {(0:ℝ)}ᶜ := by
    rintro a (ha : 0 < signed s a) (e : a = 0)
    rw [e, signed_zero] at ha
    exact lt_irrefl _ ha
  have ht := (h.chart.clock.zero_slope s).mul (h.quadratic.mono_left (nhdsWithin_mono _ ne))
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [mul_comm (a^2), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (ne ha))]

lemma abel {a b : ℝ} (ha : c.win.onClock s 0 a) (hb : c.win.onClock s 0 b)
    (e : c.chart.f a = b) :
    c.chart.clock s 0 b = c.chart.clock s 0 a - 1 := by
  have hstep : c.chart.stepD 0 a = b := by
    simp only [Chart.stepD, h.pinned.zero, e, zero_pow (by decide : 2 ≠ 0), sub_zero]
  rw [← hstep] at hb ⊢
  exact h.chart.clock.abel ha hb

variable [CellAPI]

lemma label_germ : ∃ L : ℝ → ℝ, ∀ᶠ n in atTop, label f s c e n =ᶠ[𝓝 t] L := by
  have ht := tendsto_id (x := 𝓝 t)
  have onClk := h.ax_clock ht
  have step : ∀ᶠ z in late (𝓝 t), label f s c e (z.1+1) z.2 = label f s c e z.1 z.2 := by
    filter_upwards [(tends_src s).eventually onClk, (tends_dst s).eventually onClk,
      (h.path_run ht).scalar h.pinned] with z h1 h2 hz
    suffices label f s c e (post s z.1) z.2 = label f s c e (pre s z.1) z.2 by
      cases s
      · exact this
      · exact this.symm
    rw [label, label, index_step]
    have ab := h.abel h1 h2 hz
    simp only [xseq, id_eq, src, dst] at ab
    rarith [ab]
  obtain ⟨N, hN⟩ := eventually_atTop.mp step.curry
  refine ⟨label f s c e N, (eventually_ge_atTop N).mono fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact EventuallyEq.rfl
  | succ n hn ih => exact EventuallyEq.trans (hN n hn) ih

lemma label_result : ∃ v : ℝ, ∀ᶠ n in atTop,
    label f s c e n t = v ∧ HasDerivAt (label f s c e n) (density f s t) t := by
  obtain ⟨L, hL⟩ := h.label_germ
  let x := fun n => orbit f s n t
  let a := ax c e
  let w := c.chart.clock s 0
  have hx : Tendsto x atTop (𝓝 0) := h.good.tends_zero h.peels
  have hf0 : ContinuousAt f 0 := (h.good.cd _ (abs_le.mpr h.good.zero_mem)).continuousAt
  have hy := hf0.tendsto.comp hx
  rw [h.good.zero] at hy
  obtain ⟨d, hd, dd⟩ := secant_limit h.ax_cd hx hy
  have test : Tendsto (fun n => (n, t)) atTop (late (𝓝 t)) :=
    tendsto_id.prodMk tendsto_const_nhds
  have onClk : ∀ᶠ n in atTop, c.win.onClock s 0 (a (x n)) :=
    test.eventually (h.ax_clock tendsto_id)
  have norm : Tendsto (fun n => deriv w (a (x n)) * (d n * (x n - f (x n))))
      atTop (𝓝 1) := by
    have ha := h.ax_cd.continuousAt.tendsto.comp hx
    rw [h.ax_zero] at ha
    apply (h.normalization.comp (tendsto_nhdsWithin_iff.mpr ⟨ha,
      onClk.mono fun _ hm => hm.2.2.resolve_left (not_not.mpr rfl)⟩)).congr'
    filter_upwards [test.eventually (h.ax_step tendsto_id)] with n hn
    change c.chart.f (a (x n)) = a (f (x n)) at hn
    exact congrArg (deriv w (a (x n)) * ·) ((congrArg (_ - ·) hn).trans (dd n))
  have formula : ∀ᶠ n in atTop, HasDerivAt (label f s c e n)
      (deriv w (a (x n)) * (deriv a (x n) * deriv (orbit f s n) t)) t := by
    filter_upwards [onClk, hx.eventually (h.ax_cd.eventually (by decide))] with n hm ha
    have hw := h.chart.reg.cd_clock hm
    have dx := (h.good.orbit_diff h.peels n).hasDerivAt
    exact ((hw.differentiableAt (by decide)).hasDerivAt.comp t
      ((ha.differentiableAt (by decide)).hasDerivAt.comp t dx)).add_const _
  have ea : density f s t = deriv L t := by
    have da : Tendsto (fun n => deriv a (x n)) atTop (𝓝 (deriv a 0)) :=
      (cd_deriv h.ax_cd (l := 0) (by decide)).continuousAt.tendsto.comp hx
    have ht := (norm.mul da).mul (h.good.density_limit h.peels)
    rw [one_mul] at ht
    apply mul_left_cancel₀ h.ax_pos.ne'
    apply tendsto_nhds_unique_of_eventuallyEq ht (hd.mul_const (deriv L t))
    filter_upwards [formula, hL] with n hn hg
    rw [← hg.deriv_eq, hn.deriv, ← mul_div_assoc,
      div_eq_iff (h.good.gap (h.good.peels h.peels n)).ne']
    unfold x
    rarith
  refine ⟨L t, ?_⟩
  filter_upwards [formula, hL] with n hn hg
  rw [ea, ← hg.deriv_eq, hn.deriv]
  exact ⟨hg.self_of_nhds, hn⟩

end Data

/-! ### Decoding a ray tracking the center -/

variable {τ : ℝ}

structure Reads (c : Cell) (P : ℝ) (g : Met) (s : End) (i : ℤ)
    (τ : ℝ) (y : Phase) (v : ℝ) : Prop where
  ne : y.2 ≠ 0
  valid : (c.decode P g s i τ y).Valid c P g s
  direction : (c.decode P g s i τ y).direction c P g s = normed y
  value : (c.decode P g s i τ y).value c P s 0 = v

lemma Reads.spatial {i : ℤ} {y : Phase} {w : ℝ} (h : Reads c P g s i τ y w) :
    ((c.decode P g s i τ y).direction c P g s).1 = y.1 := by rw [h.direction]; rfl

lemma ray_step (per : Periodic g (tx P 0)) {i j : ℤ} (e : (j:ℝ) = i + 1)
    {y : Phase} (h₁ : Lives g τ y (i * P)) (h₂ : Lives g τ y (j * P)) :
    pRay g 0 (pRay g τ y (i * P)) P = pRay g τ y (j * P) := by
  have v := tx_smul P (0:V 3) i
  rw [smul_zero, Int.cast_smul_eq_zsmul] at v
  have hs : shift (i * P) g = g := by unfold shift; rw [v]; exact funext (per.zsmul i)
  have h := pRay_shift (i * P) g 0 (pRay g τ y (i * P)) P
  rw [hs, zero_add, show P + i * P = j * P by rarith [e * P]] at h
  exact h.trans (h₁.p_comp h₂)

lemma reads [CellAPI] (hc : c.Pinned P g) {i : ℤ} {y : Phase} {a : ℝ}
    (hl : Lives g τ y (i*P))
    (hi : c.inside (pRay g τ y (i*P)))
    (hw : s.embed (s.project (c.coords (pRay g τ y (i*P)))) = c.coords (pRay g τ y (i*P)))
    (ha : (c.coords (pRay g τ y (i*P))).1.1 = a) (hp : 0 < signed s a) :
    Reads c P g s i τ y (P * (c.chart.clock s 0 a + i)) := by
  subst a
  have hs : (c.decode P g s i τ y).start c s = pRay g τ y (i*P) := by
    change c.dir (s.embed (s.project _)) = _
    rw [hw, hc.valid.facts.dir_coords hi, normed_eq hl.rad_pRay]
  refine ⟨hl.start.2, ⟨⟨(s.norm_project_le _).trans_lt hi.2.2, ?_⟩, hp⟩, ?_, rfl⟩
  · rw [hs]; exact hl.p_rev
  · rw [Address.direction, hs]; exact hl.p_back

variable [CellAPI]

namespace Data
include h

lemma match_ray [TopologicalSpace I] {T : I → ℝ} {y : I → Phase} {j : I}
    (hT : Tendsto T (𝓝 j) (𝓝 t)) (ht : Tracks P g e f s τ T y j) :
    ∀ᶠ z in late (𝓝 j),
      Reads c P g s (index s z.1) τ (y z.2) (P * label f s c e z.1 (T z.2)) := by
  let obs (z : ℕ × I) := pRay g τ (y z.2) (index s z.1 * P)
  let ctr := e ∘ xseq f s T
  obtain ⟨A, σ, hσ, ht⟩ := ht
  have hctr : Tendsto ctr (late (𝓝 j)) (𝓝 (e 0)) :=
    h.center.cd.continuousAt.tendsto.comp (h.tends_xseq hT)
  have hobs : Tendsto obs (late (𝓝 j)) (𝓝 (e 0)) := by
    apply hctr.congr_dist
    have lim : Tendsto (fun n : ℕ => A * rexp (-σ * n)) atTop (𝓝 0) := by
      have w := (tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hσ))).const_mul A
      rwa [mul_zero] at w
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (ht.mono fun _ hz => (dist_comm ..).trans_le hz.2) (lim.comp tendsto_fst)
  have hi := hobs.eventually h.inside_nhds
  have hu : Run c s (𝓝 j) (c.coords ∘ obs) := by
    constructor
    · rw [← h.path_zero]
      exact h.coords_cd.continuousAt.tendsto.comp hobs
    · filter_upwards [(tends_src s).eventually hi, (tends_src s).eventually ht,
        (tends_dst s).eventually ht] with z hz h1 h2
      exact (h.facts.step_coords hz).symm.trans (congrArg _
        (ray_step h.pinned.per (index_step s z.1) h1.1 h2.1))
  have axial : ∀ᶠ z in late (𝓝 j), (c.coords (obs z)).1.1 = ax c e (xseq f s T z) := by
    obtain ⟨B, W, hW, hB⟩ := ((h.coords_cd.of_le
      (by decide : (1:ℕ∞ω) ≤ 5)).fst.fst).exists_lipschitzOnWith
    apply hu.match_longitudinal h.pinned (h.path_run hT) (B := B * A) hσ
    filter_upwards [hobs.eventually (eventually_mem_set.mpr hW),
      hctr.eventually (eventually_mem_set.mpr hW), ht] with z h1 h2 hz
    rw [mul_assoc]
    exact (hB.dist_le_mul _ h1 _ h2).trans (mul_le_mul_of_nonneg_left hz.2 B.coe_nonneg)
  filter_upwards [ht, hi, hu.wing h.pinned, axial, h.ax_clock hT] with z hl hi hw ha hc
  exact reads h.pinned hl.1 hi hw ha (hc.2.2.resolve_left (not_not.mpr rfl))

end Data

/-! ### Differentiating observation

Use the decoded address for both calculations: pull the value
derivative back, and test visibility by a submersion.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {y : E → Phase} {i : ℤ} {V₀ : E → ℝ}

lemma diff_decode (hc : c.Valid P g) {b : ℝ}
    (hr : Reads c P g s i τ (y x) b) (hy : DifferentiableAt ℝ y x) :
    DifferentiableAt ℝ (fun z => (c.decode P g s i τ (y z)).x) x := by
  have hd := (hc.facts.good hr.valid.good).cd_decode
  rw [hr.direction] at hd
  change ContDiffAt ℝ 1 (fun w => (c.decode P g s i w.1 w.2).x) (τ, normed (y x)) at hd
  have hn := ((cd_normed (n := 1) hr.ne).differentiableAt (by decide)).comp x hy
  have hw : DifferentiableAt ℝ (fun z => (τ, normed (y z))) x :=
    (differentiableAt_const _).prodMk hn
  refine ((hd.differentiableAt (by decide)).comp x hw).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  simp only [Cell.decode, comp_apply, pRay_normed]

lemma pull_value (hc : c.Valid P g) (hy : DifferentiableAt ℝ y x)
    (hr : ∀ᶠ z in 𝓝 x, Reads c P g s i τ (y z) (V₀ z))
    {L : E →L[ℝ] ℝ} (hV : HasFDerivAt V₀ L x) (v : E) :
    (c.decode P g s i τ (y x)).momentum c P g s 0 ⬝ᵥ (fderiv ℝ y x v).1 = L v := by
  let D z := (c.decode P g s i τ (y z)).x
  have r := hr.self_of_nhds
  have hd : HasFDerivAt D (fderiv ℝ D x) x := (diff_decode hc r hy).hasFDerivAt
  have p := hc.facts.good r.valid.good
  have clk := r.valid.onClock ⟨le_rfl, hc.chart.bound.le⟩

  -- Derivative of the value.
  let val (u : ℝ × Wing) := (Address.mk i u).value c P s 0
  have dc := (hc.chart.reg.cd_clock clk).differentiableAt (by decide)
  have proj : DifferentiableAt ℝ (fun u : ℝ × Wing => u.2.1) (D x) :=
    differentiableAt_id.snd.fst
  have dv : DifferentiableAt ℝ val (D x) :=
    ((dc.comp (D x) proj).add_const (i:ℝ)).const_mul P
  have dl := (dv.hasFDerivAt.comp x hd).unique
    (hV.congr_of_eventuallyEq (hr.mono fun _ hz => hz.value))

  -- Derivative of the event.
  let loc (u : ℝ × Wing) := (Address.mk i u).event c P g s
  have de : DifferentiableAt ℝ loc (D x) := p.cd_event.differentiableAt (by decide)
  have dt := (txCLE 3).hasFDerivAt.comp x
    ((hasFDerivAt_const τ x).prodMk hy.hasFDerivAt.fst)
  have eq : loc ∘ D =ᶠ[𝓝 x] fun z => tx τ (y z).1 :=
    hr.mono fun _ hz => congrArg (tx τ) hz.spatial
  have dtx := (de.hasFDerivAt.comp x hd).unique (dt.congr_of_eventuallyEq eq)

  -- Apply the pullback law.
  have devent : fderiv ℝ loc (D x) (fderiv ℝ D x v) = tx 0 (fderiv ℝ y x v).1 :=
    DFunLike.congr_fun dtx v
  have a := (p.pull clk (fderiv ℝ D x v)).trans (DFunLike.congr_fun dl v)
  change _ ⬝ᵥ fderiv ℝ loc (D x) _ = _ at a
  rw [devent, Bichar.dot_tx_zero, cov, sp_wav] at a
  exact a

lemma visible (hc : c.Valid P g) (hy : DifferentiableAt ℝ y x)
    (hr : ∀ᶠ z in 𝓝 x, Reads c P g s i τ (y z) (V₀ z))
    (hs : Surjective fun v => (fderiv ℝ y x v).1) :
    (c.decode P g s i τ (y x)).Visible c P g s := by
  let loc (u : Wing) := ((Address.mk i (τ, u)).direction c P g s).1
  let D z := (c.decode P g s i τ (y z)).x.2
  have r := hr.self_of_nhds
  have cd : DifferentiableAt ℝ loc (D x) :=
    (((hc.facts.good r.valid.good).cd_direction.differentiableAt (by decide)).comp
      (D x) ((differentiableAt_const τ).prodMk differentiableAt_id)).fst
  have dd : DifferentiableAt ℝ D x := (diff_decode hc r hy).snd
  have eq : loc ∘ D =ᶠ[𝓝 x] fun z => (y z).1 :=
    hr.mono fun _ hz => hz.spatial
  have de := (cd.hasFDerivAt.comp x dd.hasFDerivAt).unique
    (hy.hasFDerivAt.fst.congr_of_eventuallyEq eq)
  apply (hc.facts.visible_iff r.valid).mpr
  let F := (fderiv ℝ loc (D x)).toLinearMap
  have surj : Surjective F := by
    intro z
    obtain ⟨v, hv⟩ := hs z
    exact ⟨fderiv ℝ D x v, (DFunLike.congr_fun de v).trans hv⟩
  have dim : Module.finrank ℝ Wing = Module.finrank ℝ (V 3) := by
    simp [Wing, Side, V]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj, surj⟩

public theorem makeAPI : API where
  density_bound hf _ _ ht := hf.bound_density ht
  density_tends hf h hc _ _ _ ht hT := hf.density_tends h hc ht hT
  read {K r f} hf {P g c e} hc he {s t} ht := by
    have h : Data K r f P g c e s t := ⟨hf, hc, he, ht⟩
    obtain ⟨v, hv⟩ := h.label_result
    refine ⟨P * v, ?_⟩
    intro E _ _ τ l y x hl hy hx htracks
    subst t
    filter_upwards [hv, (h.match_ray hl.continuousAt.tendsto htracks).curry] with n hn hr
    have a := hr.self_of_nhds
    refine ⟨c.decode P g s (index s n) τ (y x), rfl, rfl, a.valid, a.direction,
      a.value.trans (congrArg (P * ·) hn.1), ?_, visible hc.valid hy hr⟩
    intro z
    exact pull_value hc.valid hy hr
      (((hn.2).const_mul P).comp_hasFDerivAt x hl.hasFDerivAt) z

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Lasso.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Lasso
