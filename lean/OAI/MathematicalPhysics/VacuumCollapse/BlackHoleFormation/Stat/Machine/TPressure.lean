module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Blocks
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.StatsATree
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine.TBias
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pressure theory

Both the spectrum and the Brownian approximation are based on
two-parameter pressure. `pressure` at the end supplies its
consequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine

set_option autoImplicit false
noncomputable section
open scoped StableAttractors.Price

/-!
## Pressure and its derivatives

Parameters (t,s) for cost and log length. Differentiate the total mass
identity twice in t. This yields Poisson corrections for score and
variance. Using the identity for whole blocks also lets us show positivity
by forced paths and concentration on blocks with the predicted slope.
-/

section

open Finset Real Filter
open scoped Topology
open scoped Classical

variable (M : Machine)

/-- Bias function at parameters (t,s). -/
def H (z : ℝ × ℝ) : M.Node := bias (z.1 • M.cost + z.2 • M.lengthPot)

def Ht (z : ℝ × ℝ) : M.Node := fderiv ℝ M.H z (1,0)
def Htt (z : ℝ × ℝ) : M.Node := fderiv ℝ M.Ht z (1,0)

/-- Pressure per step. -/
def P (z : ℝ × ℝ) := M.H z M.root

/-- Mean cost. -/
def c (z : ℝ × ℝ) := M.Ht z M.root

/-- Variance rate. -/
def v (z : ℝ × ℝ) := M.Htt z M.root

lemma analytic_H (z) : AnalyticAt ℝ M.H z :=
  (analytic_bias _).comp ((analyticAt_fst.smul analyticAt_const).add
    (analyticAt_snd.smul analyticAt_const))

lemma analytic_Ht (z) : AnalyticAt ℝ M.Ht z :=
  ((ContinuousLinearMap.apply ℝ M.Node ((1,0):ℝ×ℝ)).analyticAt _).comp (M.analytic_H z).fderiv

lemma analytic_P (z) : AnalyticAt ℝ M.P z :=
  ((M.states.eval M.root).analyticAt _).comp (M.analytic_H z)

lemma analytic_c (z) : AnalyticAt ℝ M.c z :=
  ((M.states.eval M.root).analyticAt _).comp (M.analytic_Ht z)

lemma deriv_H (t s a) : HasDerivAt (fun x => M.H (x,s) a) (M.Ht (t,s) a) t :=
  (M.states.eval a).hasFDerivAt.comp_hasDerivAt _ <|
    (M.analytic_H _).differentiableAt.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ s))

lemma deriv_Ht (t s a) : HasDerivAt (fun x => M.Ht (x,s) a) (M.Htt (t,s) a) t :=
  (M.states.eval a).hasFDerivAt.comp_hasDerivAt _ <|
    (M.analytic_Ht _).differentiableAt.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ s))

lemma deriv_P (t s) : HasDerivAt (fun x => M.P (x,s)) (M.c (t,s)) t :=
  M.deriv_H t s M.root

lemma deriv_c (t s) : HasDerivAt (fun x => M.c (x,s)) (M.v (t,s)) t :=
  M.deriv_Ht t s M.root

lemma H_length : M.H (0,1) = 0 := by simp [H, M.bias_lengthPot]

lemma P_length : M.P (0,1) = 0 := by rw [P, H_length, Decay.Space.zero_apply]

lemma vertical (t) {s u} (le : s ≤ u) :
    M.P (t,s) + (u-s) * log M.p ≤ M.P (t,u) ∧
    M.P (t,u) ≤ M.P (t,s) + (u-s) * log (1-M.p) := by
  constructor
  · rw [← le_sub_iff_add_le]
    apply bias_compare
    intro a i hi
    simp only [Decay.Space.add_apply, Decay.Space.smul_apply, lengthPot_apply hi]
    price only [le, bounded_log hi]
  · apply bias_compare
    intro a i hi
    simp only [Decay.Space.add_apply, Decay.Space.smul_apply, lengthPot_apply hi]
    price only [le, bounded_log hi]

/-! ### Tile probabilities -/

/-- Tilted cylinder probability. -/
def mass (z : ℝ × ℝ) (a : M.state) (n : ℕ) (w : M.Tile) :=
  exp (z.1 * M.gain a w + z.2 * log w.width +
    M.H z w.state - M.H z a - n * M.P z)

/-- Logarithmic derivative in t. -/
def fluct (z : ℝ × ℝ) (a : M.state) (n : ℕ) (w : M.Tile) :=
  M.gain a w + M.Ht z w.state - M.Ht z a - n * M.c z

lemma mass_pos (z a n w) : 0 < M.mass z a n w := exp_pos _

lemma mass_length (a n w) : M.mass (0,1) a n w = w.width := by
  simp only [mass, zero_mul, one_mul, zero_add, H_length, P_length, mul_zero,
    Decay.Space.zero_apply, add_zero, sub_zero, exp_log w.pos]

lemma mass_join (z a) (n k : ℕ) (u w : M.Tile) :
    M.mass z a (n+k) (u.join w) =
      M.mass z a k u * M.mass z u.state n w := by
  rw [mass, mass, mass, ← exp_add, exp_eq_exp, gain_join, Tile.join_width, Tile.join_state,
    log_mul u.pos.ne' w.pos.ne', Nat.cast_add]
  price only

lemma mass_step (z a) :
    ∑ i ∈ M.digits a, M.mass z a 1 (M.digit a i) = 1 := by
  refine Eq.trans ?_ (bias_mass (z.1 • M.cost + z.2 • M.lengthPot) a)
  apply sum_congr rfl
  intro i hi
  rw [mass, Nat.cast_one, one_mul, digit_width (mem_range.mp hi),
    Decay.Space.add_apply, Decay.Space.smul_apply, Decay.Space.smul_apply,
    cost_apply hi, lengthPot_apply hi]
  rfl

lemma total (z a n) : ∑ w ∈ M.tiles a n, M.mass z a n w = 1 := by
  induction n generalizing a with
  | zero => simp [tiles, mass, full, gain]
  | succ n ih =>
    rw [sum_tiles_succ]
    refine Eq.trans ?_ (M.mass_step z a)
    apply sum_congr rfl
    intro i _
    simp only [mass_join, ← mul_sum]
    rw [show (M.digit a i).state = (M.step a).child i from rfl, ih, mul_one]

lemma tiles_one (a) (f : M.Tile → ℝ) :
    ∑ w ∈ M.tiles a 1, f w = ∑ i ∈ M.digits a, f (M.digit a i) := by
  rw [sum_tiles_succ]
  apply sum_congr rfl
  intro i _
  rw [tiles, sum_singleton]
  exact congrArg f (Tile.ext ((M.digit a i).zero) (mul_one _) rfl)

lemma deriv_mass (t s a n w) :
    HasDerivAt (fun x => M.mass (x,s) a n w)
      (M.mass (t,s) a n w * M.fluct (t,s) a n w) t := by
  have lin : HasDerivAt (fun x => x * M.gain a w) (M.gain a w) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (M.gain a w)
  exact ((((lin.add_const (s * log w.width)).add (M.deriv_H t s w.state)).sub
    (M.deriv_H t s a)).sub ((M.deriv_P t s).const_mul (n:ℝ))).exp

lemma deriv_fluct (t s a n w) :
    HasDerivAt (fun x => M.fluct (x,s) a n w)
      (M.Htt (t,s) w.state - M.Htt (t,s) a - n * M.v (t,s)) t :=
  (((M.deriv_Ht t s w.state).const_add (M.gain a w)).sub
    (M.deriv_Ht t s a)).sub ((M.deriv_c t s).const_mul (n:ℝ))

lemma first (z a n) :
    ∑ w ∈ M.tiles a n, M.mass z a n w * M.fluct z a n w = 0 := by
  rcases z with ⟨t,s⟩
  have d := HasDerivAt.fun_sum (u := M.tiles a n) (fun w _ => M.deriv_mass t s a n w)
  simp only [M.total] at d
  exact d.unique (hasDerivAt_const ..)

lemma second (z a n) :
    ∑ w ∈ M.tiles a n, M.mass z a n w *
      (M.fluct z a n w ^ 2 + M.Htt z w.state) =
      M.Htt z a + n * M.v z := by
  rcases z with ⟨t,s⟩
  have d := HasDerivAt.fun_sum (u := M.tiles a n)
    (fun w _ => (M.deriv_mass t s a n w).mul (M.deriv_fluct t s a n w))
  simp only [Pi.mul_apply, M.first] at d
  rw [← sub_eq_zero,
    ← one_mul (M.Htt (t,s) a + _), ← M.total (t,s) a n, sum_mul, ← sum_sub_distrib]
  refine Eq.trans ?_ (d.unique (hasDerivAt_const ..))
  apply sum_congr rfl
  intro w _
  price only

/-! ### Second moment bounds; positivity -/

lemma moment (z a n) {m : ℝ} (lo : ∀ b, m ≤ M.Htt z b) :
    ∑ w ∈ M.tiles a n, M.mass z a n w * M.fluct z a n w ^ 2 ≤
      M.Htt z a - m + n * M.v z := by
  rw [sub_add_eq_add_sub, ← M.second, ← one_mul m, ← M.total z a n, sum_mul,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro w _
  price only [lo w.state, M.mass_pos z a n w]

lemma force_gap :
    ∃ K, ∀ a n, ∃ u ∈ M.tiles a n, ∃ w ∈ M.tiles a n,
      n / (2:ℝ) - K ≤ M.gain a u - M.gain a w := by
  obtain ⟨C, gap⟩ := M.force
  refine ⟨C + 2 * M.C, fun a n => ?_⟩
  obtain ⟨x, hx, y, hy, d⟩ := gap a n
  obtain ⟨u, hu, hx⟩ := M.covers a n hx
  obtain ⟨w, hw, hy⟩ := M.covers a n hy
  refine ⟨u, hu, w, hw, ?_⟩
  unfold gain
  price only [d, read_close hu hx, read_close hw hy]

lemma min_mass (z n) : ∃ δ > 0, ∀ a, ∀ w ∈ M.tiles a n, δ ≤ M.mass z a n w := by
  let f := z.1 • M.cost + z.2 • M.lengthPot + M.cob (M.H z)
  refine ⟨exp (-‖f‖) ^ n, pow_pos (exp_pos _) _, ?_⟩
  induction n with
  | zero =>
    intro a w hw
    rw [mem_tiles_zero.mp hw]
    simp [mass, gain, full]
  | succ n ih =>
    intro a w hw
    obtain ⟨i, hi, u, hu, rfl⟩ := mem_tiles_succ.mp hw
    rw [mass_join, pow_succ']
    apply mul_le_mul _ (ih _ _ hu) (pow_nonneg (exp_pos _).le _) (M.mass_pos ..).le
    rw [mass, exp_le_exp, Nat.cast_one, one_mul, digit_width hi, P]
    have b := (abs_le.mp (f.abs_le (a,i))).1
    conv_rhs at b =>
      unfold f
      rw [Decay.Space.add_apply, Decay.Space.add_apply, Decay.Space.smul_apply,
        Decay.Space.smul_apply, cost_apply (mem_range.mpr hi),
        lengthPot_apply (mem_range.mpr hi), cob_apply, ← add_sub_assoc, ← add_sub_assoc]
    exact b

attribute [local instance] Machine.inhabited

lemma variance_pos (z) : 0 < M.v z := by
  obtain ⟨K, gap⟩ := M.force_gap
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (K + 2 * ‖M.Ht z‖ + 2))
  obtain ⟨δ, pos, low⟩ := M.min_mass z n
  let m := ⨅ a, M.Htt z a
  have lo (a) : m ≤ M.Htt z a := ciInf_le ⟨-‖M.Htt z‖, by
    rintro _ ⟨b,rfl⟩; exact (abs_le.mp ((M.Htt z).abs_le b)).1⟩ a
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt (show m < m + δ by price only [pos])
  by_contra! neg
  have small (w) (hw : w ∈ M.tiles a n) : |M.fluct z a n w| < 1 := by
    have h : M.mass z a n w * M.fluct z a n w ^ 2 ≤ _ := le_trans
      (single_le_sum (f := fun w => M.mass z a n w * M.fluct z a n w ^ 2)
        (fun w _ => mul_nonneg (M.mass_pos z a n w).le (sq_nonneg _)) hw)
      (M.moment z a n lo)
    price only [h, ha, neg, low a w hw, pos]
  obtain ⟨u, hu, w, hw, d⟩ := gap a n
  unfold fluct at small
  price only [hn, d, small u hu, small w hw,
    (M.Ht z).abs_le u.state, (M.Ht z).abs_le w.state]

end

/-!
## The dimension profile

Dual formula in terms of pressure (compare VI's `eq:peak-dual` and
the analysis of the pressure derivatives there).
-/

section

open Filter Real Set
open scoped Topology

variable (M : Machine)

def center := M.c (0,1)

/-- Parameter s (trial dimension) feasible for cost r. -/
def Feasible (r s : ℝ) := ∀ t, t * r ≤ M.P (t,s)

/-- Band = costs with 0 feasible; curve = largest feasible s. -/
def profile : Law.Profile where
  lo := sInf {r | M.Feasible r 0}
  hi := sSup {r | M.Feasible r 0}
  curve r := sSup {s | M.Feasible r s}

lemma lp : log M.p < 0 := log_neg M.p_pos M.p_lt
lemma lq : log (1-M.p) < 0 := log_neg M.q_pos M.q_lt

lemma falls (t) : StrictAnti (fun s => M.P (t,s)) :=
  fun _ _ h => (M.vertical t h.le).2.trans_lt
    (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sub_pos.mpr h) M.lq))

lemma tangent (s x y) :
    M.P (x,s) + M.c (x,s) * (y-x) ≤ M.P (y,s) := by
  have inc : StrictMono (fun t => M.c (t,s)) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(M.deriv_c t s).deriv]
    exact M.variance_pos _
  have bounds {x y} (h : x < y) :
      M.P (y,s) - M.P (x,s) ∈ Icc (M.c (x,s)*(y-x)) (M.c (y,s)*(y-x)) := by
    obtain ⟨z, hz, eq⟩ := exists_hasDerivAt_eq_slope (fun t => M.P (t,s)) (fun t => M.c (t,s)) h
      (fun _ _ => (M.deriv_P ..).continuousAt.continuousWithinAt) (fun _ _ => M.deriv_P ..)
    price only [inc hz.1, inc hz.2, h, eq]
  rcases lt_trichotomy x y with h | rfl | h
  · price only [bounds h]
  · simp
  · price only [bounds h]

lemma closed_feas_r (s) : IsClosed {r | M.Feasible r s} := by
  simp only [Feasible, ofPred_forall]
  exact isClosed_iInter fun t => isClosed_le (continuous_const.mul continuous_id') continuous_const

lemma closed_feas_s (r) : IsClosed {s | M.Feasible r s} := by
  simp only [Feasible, ofPred_forall]
  refine isClosed_iInter fun t => isClosed_le continuous_const ?_
  exact continuous_iff_continuousAt.mpr fun _ =>
    (M.analytic_P _).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)

variable {r t s : ℝ}

lemma down (hr : M.Feasible r s) {u} (le : u ≤ s) : M.Feasible r u :=
  fun x => (hr x).trans ((M.falls x).antitone le)

lemma peak : M.Feasible M.center 1 := fun t => by
  rw [center, mul_comm]
  simpa only [M.P_length, zero_add, sub_zero] using M.tangent 1 0 t

lemma mem_band : r ∈ M.profile.band ↔ M.Feasible r 0 := by
  let S := {r | M.Feasible r 0}
  have ne : S.Nonempty := ⟨_, M.down M.peak zero_le_one⟩
  have l : BddBelow S := ⟨-M.P (-1,0), fun x hx => by price only [hx (-1)]⟩
  have u : BddAbove S := ⟨M.P (1,0), fun x hx => by price only [hx 1]⟩
  refine ⟨?_, fun h => ⟨csInf_le l h, le_csSup u h⟩⟩
  intro h t
  change r ∈ Icc (sInf S) (sSup S) at h
  have low : sInf S ∈ S := (M.closed_feas_r 0).csInf_mem ne l
  have high : sSup S ∈ S := (M.closed_feas_r 0).csSup_mem ne u
  rcases le_total t 0 with le | ge
  · exact (mul_le_mul_of_nonpos_left h.1 le).trans (low t)
  · exact (mul_le_mul_of_nonneg_left h.2 ge).trans (high t)

lemma center_mem : M.center ∈ M.profile.band :=
  M.mem_band.mpr (M.down M.peak zero_le_one)

lemma feasible_le (h : M.Feasible r s) : s ≤ 1 :=
  le_of_not_gt (fun gt => by price only [M.falls 0 gt, M.P_length, h 0])

lemma bounded (r) : BddAbove {s | M.Feasible r s} :=
  ⟨1, fun _ h => M.feasible_le h⟩

lemma optimum (hr : r ∈ M.profile.band) : M.Feasible r (M.profile.curve r) :=
  (M.closed_feas_s r).csSup_mem ⟨_, M.mem_band.mp hr⟩ (M.bounded r)

lemma le_curve (h : M.Feasible r s) : s ≤ M.profile.curve r :=
  le_csSup (M.bounded r) h

lemma range (hr : r ∈ M.profile.band) : M.profile.curve r ∈ Icc 0 1 :=
  ⟨M.le_curve (M.mem_band.mp hr), M.feasible_le (M.optimum hr)⟩

lemma center_eq : M.profile.curve M.center = 1 :=
  le_antisymm (M.range M.center_mem).2 (M.le_curve M.peak)

lemma above (gt : M.profile.curve r < s) : ∃ t, M.P (t,s) < t * r := by
  by_contra! h
  exact gt.not_ge (M.le_curve h)

lemma touch (feas : M.Feasible r s) (eq : M.P (t,s) = t * r) : M.c (t,s) = r := by
  have min : IsLocalMin (fun x => M.P (x,s) - x*r) t :=
    Eventually.of_forall fun x => by price only [eq, feas x]
  have d := min.hasDerivAt_eq_zero ((M.deriv_P ..).sub ((hasDerivAt_id' t).mul_const r))
  price only [d]

lemma unique_peak (hr : r ∈ M.profile.band) (ne : r ≠ M.center) :
    M.profile.curve r < 1 := by
  by_contra! ge
  exact ne (M.touch (M.down (M.optimum hr) ge) (t := 0) (by rw [zero_mul, M.P_length])).symm

/-- Dual optimizer. -/
lemma optimizer (hr : r ∈ Ioo M.profile.lo M.profile.hi) :
    ∃ t, M.P (t, M.profile.curve r) = t*r ∧ M.c (t, M.profile.curve r) = r := by
  have h : r ∈ M.profile.band := Ioo_subset_Icc_self hr
  have ends := hr.1.le.trans hr.2.le
  let s := M.profile.curve r
  have nonneg : 0 ≤ s := (M.range h).1
  -- The objective is coercive by comparison with either endpoint line.
  have cont : Continuous (fun x => M.P (x,s) - x*r) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (M.deriv_P ..).continuousAt.sub (continuousAt_id.mul continuousAt_const)
  have tail (l : Filter ℝ) (b : ℝ) (hb : b ∈ M.profile.band)
      (tend : Tendsto (fun x => x*(b-r)) l atTop) :
      Tendsto (fun x => M.P (x,s) - x*r) l atTop := by
    refine tendsto_atTop.mpr fun C => ?_
    filter_upwards [tend.eventually (eventually_ge_atTop (C - s * log M.p))] with x hx
    price only [hx, (M.vertical x nonneg).1, M.mem_band.mp hb x]
  obtain ⟨t, min⟩ := cont.exists_forall_le (by
    rw [cocompact_eq_atBot_atTop]
    exact (tail _ _ ⟨le_rfl, ends⟩
      (tendsto_id.atBot_mul_const_of_neg (sub_neg.mpr hr.1))).sup
      (tail _ _ ⟨ends, le_rfl⟩ (tendsto_id.atTop_mul_const (sub_pos.mpr hr.2))))
  have eq : M.P (t,s) = t*r := by
    refine le_antisymm ?_ (M.optimum h t)
    by_contra! gt
    -- Raise s by the minimum margin divided by the Lipschitz constant.
    let d := (M.P (t,s) - t*r) / -log M.p
    have pos : 0 < d := div_pos (sub_pos.mpr gt) (neg_pos.mpr M.lp)
    have lt := lt_add_of_pos_right s pos
    obtain ⟨x, hx⟩ := M.above lt
    have eq : d * -log M.p = _ := div_mul_cancel₀ _ (neg_pos.mpr M.lp).ne'
    price only [min x, hx, eq, (M.vertical x lt.le).1]
  exact ⟨t, eq, M.touch (M.optimum h) eq⟩

/-! ### Analyticity via the two saddle equations -/

def system (x : ℝ × (ℝ × ℝ)) :=
  (M.P x.2 - x.2.1*x.1, M.c x.2 - x.1)

lemma system_solve (zero : M.system (r,t,s) = 0) :
    M.Feasible r s ∧ M.profile.curve r = s := by
  obtain ⟨p, q⟩ : M.P (t,s) = t*r ∧ M.c (t,s) = r := by
    simpa [system, sub_eq_zero, Prod.ext_iff] using zero
  have f : M.Feasible r s := by
    intro x
    have := M.tangent s t x
    rw [p, q] at this
    price only [this]
  refine ⟨f, le_antisymm ?_ (M.le_curve f)⟩
  apply csSup_le (show {u | M.Feasible r u}.Nonempty from ⟨s,f⟩)
  intro u hu
  by_contra! gt
  price only [hu t, M.falls t gt, p]

lemma triangular (L : ℝ × ℝ →L[ℝ] ℝ × ℝ)
    {c : ℝ} (hc : 0 < c) (e : L (1,0) = (0,c)) (d : (L (0,1)).1 < 0) :
    Function.Bijective L := by
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    rw [show (a,b) = a • ((1,0):ℝ×ℝ) + b • (0,1) by simp, map_add, map_smul, map_smul, e,
      Prod.ext_iff] at h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h
    obtain rfl : b = 0 := (mul_eq_zero.mp h.1).resolve_right d.ne
    have : a = 0 := by price only [hc, h.2]
    rw [this]
    rfl
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩

lemma near_saddle (p : M.P (t,s) = t*r) (c : M.c (t,s) = r) :
    AnalyticAt ℝ M.profile.curve r ∧
      ∀ᶠ y in 𝓝 r, M.Feasible y (M.profile.curve y) := by
  have an : AnalyticAt ℝ M.system (r,t,s) :=
    (((M.analytic_P _).comp analyticAt_snd).sub
      ((analyticAt_fst.comp analyticAt_snd).mul analyticAt_fst)).prod
      (((M.analytic_c _).comp analyticAt_snd).sub analyticAt_fst)
  let L := fderiv ℝ M.system (r,t,s) ∘L .inr ℝ _ _
  have inv : Function.Bijective L := by
    apply triangular L (M.variance_pos (t,s))
    · have d : HasDerivAt (fun x => M.system (r,x,s)) (L (1,0)) t :=
        an.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x => (r,x,s)) t
          ((hasDerivAt_const t r).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s)))
      apply d.unique
      have d₁ := (M.deriv_P t s).sub ((hasDerivAt_id' t).mul_const r)
      rw [one_mul, c, sub_self] at d₁
      exact d₁.prodMk ((M.deriv_c t s).sub_const r)
    · have d : HasDerivAt (fun x => M.system (r,t,x)) (L (0,1)) s :=
        an.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x => (r,t,x)) s
          ((hasDerivAt_const s r).prodMk ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s)))
      have d₁ : HasDerivAt (fun x => M.P (t,x) - t*r) (L (0,1)).1 s :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ d
      refine lt_of_le_of_lt ?_ M.lq
      apply le_of_tendsto (d₁.tendsto_slope.mono_left (nhdsGT_le_nhdsNE s))
      filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hu)]
      price only [(M.vertical t hu.le).2]
  obtain ⟨g, ag, -, ev⟩ := analytic_solve _ an inv
  have zero : M.system (r,t,s) = 0 := by simp [system, p, c]
  rw [zero] at ev
  refine ⟨(analyticAt_snd.comp ag).congr ?_, ?_⟩
  · exact ev.mono fun _ h => (M.system_solve h).2.symm
  · filter_upwards [ev] with y hy
    rw [(M.system_solve hy).2]
    exact (M.system_solve hy).1

lemma analytic : AnalyticOnNhd ℝ M.profile.curve (Ioo M.profile.lo M.profile.hi) := by
  intro r hr
  obtain ⟨_,p,c⟩ := M.optimizer hr
  exact (M.near_saddle p c).1

lemma center_inside : M.center ∈ Ioo M.profile.lo M.profile.hi := by
  obtain ⟨an, ev⟩ := M.near_saddle (r := M.center) (t := 0) (s := 1)
    (by rw [zero_mul, M.P_length]) rfl
  rw [← interior_Icc, mem_interior_iff_mem_nhds]
  have pos : 0 < M.profile.curve M.center := by rw [M.center_eq]; exact zero_lt_one
  filter_upwards [ev, an.continuousAt.eventually (lt_mem_nhds pos)] with r h (gt : 0 < _)
  exact M.mem_band.mpr (M.down h gt.le)

/-! ### Shape and continuity -/

lemma steeper {x y} (hx : x ∈ Ioo M.profile.lo M.profile.hi) (hy : y ∈ M.profile.band)
    (between : (y < x ∧ x ≤ M.center) ∨ (M.center ≤ x ∧ x < y)) :
    M.profile.curve y < M.profile.curve x := by
  by_contra! ge
  obtain ⟨t, eq, _⟩ := M.optimizer hx
  have yt := M.down (M.optimum hy) ge t
  have ne : y ≠ M.center := by rcases between with h | h <;> price only [h]
  have ct : t * M.center < M.P (t, M.profile.curve x) :=
    (M.peak t).trans_lt (M.falls t (ge.trans_lt (M.unique_peak hy ne)))
  rcases between with h | h <;> rcases le_total t 0 with sign | sign <;>
    price only [h, sign, eq, yt, ct]

lemma rises : StrictMonoOn M.profile.curve (Icc M.profile.lo M.center) := by
  intro y hy x hx lt
  have c := M.center_inside.2
  exact M.steeper ⟨hy.1.trans_lt lt, hx.2.trans_lt c⟩
    ⟨hy.1, hy.2.trans c.le⟩ (.inl ⟨lt, hx.2⟩)

lemma drops : StrictAntiOn M.profile.curve (Icc M.center M.profile.hi) := by
  intro x hx y hy lt
  have c := M.center_inside.1
  exact M.steeper ⟨c.trans_le hx.1, lt.trans_le hy.2⟩
    ⟨c.le.trans hy.1, hy.2⟩ (.inr ⟨hx.1, lt⟩)

lemma continuous : ContinuousOn M.profile.curve M.profile.band := by
  intro r hr
  by_cases h : r ∈ Ioo M.profile.lo M.profile.hi
  · exact (M.analytic r h).continuousAt.continuousWithinAt
  refine tendsto_order.mpr ⟨fun b lt => ?_, fun b gt => ?_⟩
  · obtain ⟨cl, cu⟩ := M.center_inside
    rcases eq_or_lt_of_le hr.1 with eq | lo
    · subst r
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds cl)]
        with x hx (xc : x < _)
      exact lt.trans_le (M.rises.monotoneOn ⟨le_rfl, cl.le⟩ ⟨hx.1, xc.le⟩ hx.1)
    have eq := hr.2.eq_or_lt.resolve_right (fun hi => h ⟨lo, hi⟩)
    subst r
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds cu)]
      with x hx (cx : _ < x)
    exact lt.trans_le (M.drops.antitoneOn ⟨cx.le, hx.2⟩ ⟨cu.le, le_rfl⟩ hx.2)
  · have no : ¬M.Feasible r b := fun f => gt.not_ge (M.le_curve f)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((M.closed_feas_r b).isOpen_compl.mem_nhds no)] with x hx no'
    exact lt_of_not_ge fun le => no' (M.down (M.optimum hx) le)

/-! ### Quadratic drop -/

lemma upper_quadratic :
    ∃ B > 0, ∀ᶠ t in 𝓝 0, M.P (t,1) ≤ M.center * t + B * t^2 := by
  obtain ⟨B,hB⟩ := exists_gt (M.v (0,1))
  refine ⟨B,(M.variance_pos _).trans hB, ?_⟩
  rw [← nhdsNE_sup_pure, eventually_sup, eventually_pure]
  refine ⟨?_, by simp [M.P_length]⟩
  filter_upwards [self_mem_nhdsWithin, (M.deriv_c 0 1).tendsto_slope.eventually (gt_mem_nhds hB)]
    with t (ne : t ≠ 0) (lt : _ < B)
  rw [slope_def_field] at lt
  unfold center
  rcases lt_or_gt_of_ne ne with h | h <;>
    price only [h, lt, M.tangent 1 t 0, M.P_length]

lemma drop : ∃ d > 0, ∀ᶠ x in 𝓝 M.center,
    M.profile.curve x + d * (x-M.center)^2 ≤ 1 := by
  obtain ⟨B, pos, upper⟩ := M.upper_quadratic
  obtain ⟨a, a₀, small⟩ := exists_between (one_div_pos.mpr pos)
  have k : 0 < a - B*a^2 := by price only [small, a₀, pos]
  refine ⟨_, div_pos k (neg_pos.mpr M.lp), ?_⟩
  have test : Tendsto (fun x => a * (x-M.center)) (𝓝 M.center) (𝓝 0) := by
    have t : Tendsto (fun x => x) (𝓝 M.center) (𝓝 M.center) := tendsto_id
    simpa only [sub_self, mul_zero] using (t.sub_const M.center).const_mul a
  filter_upwards [test.eventually upper, Icc_mem_nhds M.center_inside.1 M.center_inside.2]
    with x high hx
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (neg_pos.mpr M.lp)]
  have lo := M.optimum hx (a * (x-M.center))
  have vert := (M.vertical (a * (x-M.center)) (M.range hx).2).1
  price only [lo, vert, high]

lemma good : M.profile.Good M.center :=
  ⟨M.center_inside, fun _ => M.range, M.continuous, M.analytic, M.center_eq,
    M.rises, M.drops, M.drop⟩

end

/-!
## From pressure to statistical laws

We supply the profile and block estimates used in the fractal arguments,
and the Poisson corrections used in Brownian coupling.
-/

open Law Real Set Filter
open scoped Topology

variable (M : Machine)

/-! ### Range and cluster sets -/

lemma exclude (a) {r} (out : r ∉ M.profile.band) :
    ∃ t : ℝ, t * M.center < t * r ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc 0 1,
      t * (M.read a n x / n) < t * r := by
  rw [mem_band, Feasible] at out
  push Not at out
  obtain ⟨t, lt⟩ := out
  have mem := M.mem_band.mp (Ioo_subset_Icc_self M.good.center_mem)
  refine ⟨t, (mem t).trans_lt lt, ?_⟩
  let K := |t| * M.C + t * M.score a + 2 * ‖M.H (t,0)‖
  have ev : ∀ᶠ n : ℕ in atTop, K < n * (t*r - M.P (t,0)) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr lt)).eventually
      (eventually_gt_atTop K)
  filter_upwards [ev, eventually_gt_atTop 0] with n big pos
  intro x hx
  obtain ⟨w,hw,hx⟩ := M.covers a n hx
  have m : M.mass (t,0) a n w ≤ 1 := by
    rw [← M.total (t,0) a n]
    exact Finset.single_le_sum (fun w _ => (M.mass_pos (t,0) a n w).le) hw
  simp only [mass, zero_mul, add_zero, exp_le_one_iff, gain] at m
  rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr pos)]
  unfold K at big
  price only [big, m, read_close hw hx, (M.H (t,0)).abs_le w.state, (M.H (t,0)).abs_le a]

lemma fit_band (a) {ε} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 0 1,
      M.read a n x / n ∈ Icc (M.profile.lo - ε) (M.profile.hi + ε) := by
  obtain ⟨p,lt,low⟩ := M.exclude a (r := M.profile.lo - ε)
    (fun h => (sub_lt_self _ e).not_ge h.1)
  obtain ⟨q,gt,high⟩ := M.exclude a (r := M.profile.hi + ε)
    (fun h => (lt_add_of_pos_right _ e).not_ge h.2)
  have neg : p < 0 := by price only [lt, M.good.center_mem, e]
  have pos : 0 < q := by price only [gt, M.good.center_mem, e]
  filter_upwards [low, high] with n l h x hx
  refine ⟨le_of_not_gt (fun lt => ?_), ((mul_lt_mul_iff_right₀ pos).mp (h x hx)).le⟩
  exact (l x hx).not_ge (mul_le_mul_of_nonpos_left lt.le neg.le)

lemma band_width : 1/2 ≤ M.profile.hi - M.profile.lo := by
  obtain ⟨C, gap⟩ := M.force
  apply le_of_forall_pos_le_add
  intro ε e
  have big : ∀ᶠ n : ℕ in atTop, C / n < ε/2 :=
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds (half_pos e))
  obtain ⟨n, pos, small, ok⟩ := ((eventually_gt_atTop 0).and
    (big.and (M.fit_band M.root (ε := ε/4) (by price only [e])))).exists
  obtain ⟨x,hx,y,hy,d⟩ := gap M.root n
  price only [pos, small, ok x hx, ok y hy, d]

lemma within (a x) (hx : x ∈ Icc 0 1) : M.profile.allowed (M.cluster a x) := by
  let f (n : ℕ) := M.read a n x / n
  let box (ε : ℝ) := Icc (M.profile.lo - ε) (M.profile.hi + ε)
  have ev {ε} (e : 0 < ε) : ∀ᶠ n in atTop, f n ∈ box ε :=
    (M.fit_band a e).mono fun _ h => h x hx
  have sub : M.cluster a x ⊆ M.profile.band := by
    intro r hr
    obtain ⟨_, tend, idx⟩ := MapClusterPt.exists_seq_tendsto hr
    have fit (ε) (e : 0 < ε) : r ∈ box ε :=
      isClosed_Icc.mem_of_tendsto tend (idx.eventually (ev e))
    exact ⟨le_of_forall_pos_le_add fun ε e => sub_le_iff_le_add.mp (fit ε e).1,
      le_of_forall_pos_le_add fun ε e => (fit ε e).2⟩
  have cp : IsCompact M.profile.band := isCompact_Icc
  obtain ⟨_, _, hr⟩ := isCompact_Icc.exists_mapClusterPt
    (f := atTop) (u := f) (le_principal_iff.mpr (ev zero_lt_one))
  refine ⟨⟨_,hr⟩, cp.of_isClosed_subset isClosed_setOfPred_clusterPt sub, ?_, sub⟩

  -- Eventual intermediate value property by bounded steps.
  apply OrdConnected.isPreconnected
  rw [ordConnected_iff]
  intro r hr s hs _ t ht
  change MapClusterPt _ atTop f at hr hs ⊢
  apply mapClusterPt_iff_frequently.mpr
  intro U hU
  obtain ⟨lo,hi,ht',incl⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have step : ∀ᶠ n in atTop, f n ≤ lo → f (n+1) < hi := by
    have big := (tendsto_natCast_atTop_atTop.atTop_mul_const
      (sub_pos.mpr (ht'.1.trans ht'.2))).eventually (eventually_gt_atTop (M.C - hi))
    filter_upwards [big, eventually_gt_atTop 0] with n bn pos
    unfold f
    rw [Nat.cast_add, Nat.cast_one]
    intro low
    change M.C - hi < (n : ℝ) * (hi-lo) at bn
    price only [low, bn, pos, M.read_step a n hx]
  intro avoid
  have below : ∃ᶠ n in atTop, f n < hi := hr.frequently (gt_mem_nhds (ht.1.trans_lt ht'.2))
  have above : ∃ᶠ n in atTop, lo < f n := hs.frequently (lt_mem_nhds (ht'.1.trans_le ht.2))
  obtain ⟨N, good⟩ := eventually_atTop.1 (step.and avoid)
  have left {n} (hn : N ≤ n) (h : f n < hi) : f n ≤ lo :=
    le_of_not_gt fun gt => (good n hn).2 (incl ⟨gt,h⟩)
  obtain ⟨k,nk,hk⟩ := frequently_atTop.1 below N
  have all (n) (hn : k ≤ n) : f n ≤ lo := by
    induction n, hn using Nat.le_induction with
    | base => exact left nk hk
    | succ n hn ih => exact left ((nk.trans hn).step) ((good n (nk.trans hn)).1 ih)
  obtain ⟨n,kn,gt⟩ := frequently_atTop.1 above k
  exact gt.not_ge (all n kn)

/-! ### Block sums -/

lemma upper (r s) (gt : M.profile.curve r < s) : ∃ ε > 0, ∃ δ > 0,
    ∀ᶠ n in atTop, ∀ a,
      ∑ w ∈ M.goodTiles a n r ε, w.width ^ s ≤ exp (-δ * n) := by
  obtain ⟨t, lt⟩ := M.above gt
  let δ := (t*r - M.P (t,s))/3
  have d : 0 < δ := by unfold δ; price only [lt]
  obtain ⟨ε, e, tiny⟩ := exists_between (show 0 < δ/(|t|+1) by price only [d])
  have small : |t| * ε ≤ δ := by price only [tiny, e]
  refine ⟨ε,e,δ,d,?_⟩
  have big := (tendsto_natCast_atTop_atTop.atTop_mul_const d).eventually
    (eventually_ge_atTop (2 * ‖M.H (t,s)‖))
  filter_upwards [big, eventually_gt_atTop 0] with n bn pos a
  rw [← mul_one (exp _), ← M.total (t,s) a n, Finset.mul_sum, goodTiles, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro w _
  split
  case isFalse => exact mul_nonneg (exp_pos _).le (M.mass_pos ..).le
  rename_i h
  have gain : t*r - δ ≤ t*(M.gain a w/n) := by price only [h, small]
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr pos)] at gain
  rw [rpow_def_of_pos w.pos, mass, ← exp_add, exp_le_exp]
  have gap : t*r = M.P (t,s) + 3*δ := by unfold δ; price only
  rw [gap] at gain
  change 2 * ‖M.H (t,s)‖ ≤ (n:ℝ)*δ at bn
  dsimp only
  price only [gain, bn, (M.H (t,s)).abs_le a, (M.H (t,s)).abs_le w.state]

lemma concentration (z) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a,
      1/2 ≤ ∑ w ∈ M.goodTiles a n (M.c z) ε, M.mass z a n w := by
  let b := ε/2
  have pos : 0 < b := half_pos e
  have big : ∀ᶠ n : ℕ in atTop, 2 * ‖M.Ht z‖ ≤ n * b :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually (eventually_ge_atTop _)
  have bigger : ∀ᶠ n : ℕ in atTop, 2 * ‖M.Htt z‖ + M.v z ≤ n * (b^2/2) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos (pow_pos pos 2))).eventually
      (eventually_ge_atTop _)
  filter_upwards [big, bigger, eventually_ge_atTop 1] with n h k one a
  let R := n * b
  have n₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr one
  have r : 0 < R := mul_pos n₀ pos
  have tail : R^2 *
      (1 - ∑ w ∈ M.goodTiles a n (M.c z) ε, M.mass z a n w)
      ≤ M.Htt z a - (-‖M.Htt z‖) + n * M.v z := by
    refine le_trans ?_ (M.moment z a n fun x => (abs_le.mp ((M.Htt z).abs_le x)).1)
    rw [← M.total z a n, goodTiles, Finset.sum_filter, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    split
    · rw [sub_self, mul_zero]
      exact mul_nonneg (M.mass_pos ..).le (sq_nonneg _)
    · rename_i bad
      rw [sub_zero, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (M.mass_pos ..).le
      rw [sq_le_sq, abs_of_pos r]
      unfold R b fluct
      unfold b at h
      price only [bad, h, n₀, (M.Ht z).abs_le a, (M.Ht z).abs_le w.state]
  have cap : M.Htt z a - (-‖M.Htt z‖) + n * M.v z ≤ R^2 / 2 := by
    unfold R
    price only [one, (M.Htt z).abs_le a, k]
  price only [tail.trans cap, r]

lemma lower (r) (hr : r ∈ M.profile.band) (s) (slt : s < M.profile.curve r)
    (ε) (e : 0 < ε) (A : ℝ) : ∀ᶠ n in atTop, ∀ a,
      A ≤ ∑ w ∈ M.goodTiles a n r ε, w.width ^ s := by
  -- Move to an interior cost; use pressure there at the optimum.
  have ends := M.good.center_mem.1.trans M.good.center_mem.2
  let U := Ioo M.profile.lo M.profile.hi
  have freq : (𝓝[U] r).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by unfold U; rw [closure_Ioo ends.ne]; exact hr)
  have cont : ContinuousWithinAt M.profile.curve U r :=
    (M.good.continuous r hr).mono Ioo_subset_Icc_self
  obtain ⟨x,hx,close,above⟩ : ∃ x ∈ U, x ∈ Metric.ball r (ε/2) ∧ s < M.profile.curve x :=
    (Eventually.and (show ∀ᶠ x in 𝓝[U] r, x ∈ U from self_mem_nhdsWithin) (Eventually.and
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos e)))
      (cont.eventually (lt_mem_nhds slt)))).exists
  rw [Metric.mem_ball, Real.dist_eq] at close
  let d := M.profile.curve x
  obtain ⟨t,eq,c⟩ := M.optimizer hx
  let δ := -(d-s)*log (1-M.p) / 3
  have ds : s < d := above
  have pos : 0 < δ := by unfold δ; price only [ds, log_neg M.q_pos M.q_lt]
  obtain ⟨η,hη,tiny⟩ := exists_between
    (show 0 < min (ε/2) (δ/(|t|+1)) by price only [pos,e])
  have small : |t| * η ≤ δ := by price only [tiny, hη]
  have high := tendsto_natCast_atTop_atTop.atTop_mul_const pos
  have con := M.concentration (t,d) hη
  change M.c (t,d) = x at c
  rw [c] at con
  filter_upwards [con, high.eventually (eventually_ge_atTop (2*‖M.H (t,d)‖)),
    high.eventually (eventually_ge_atTop (2*A)), eventually_gt_atTop 0] with n pr big big' np a
  change 2*‖M.H (t,d)‖ ≤ n*δ at big
  change 2*A ≤ n*δ at big'
  calc
    _ ≤ exp (n*δ) * (1/2) := by price only [big', add_one_le_exp (n*δ)]
    _ ≤ exp (n*δ) * ∑ w ∈ M.goodTiles a n x η, M.mass (t,d) a n w :=
      mul_le_mul_of_nonneg_left (pr a) (exp_pos _).le
    _ ≤ _ := by
      rw [Finset.mul_sum, goodTiles, goodTiles, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro w hw
      split
      case isFalse =>
        split
        · exact rpow_nonneg w.pos.le _
        · exact le_rfl
      rename_i hx
      rw [ite_eq_left (by price only [hx, close, tiny]), mass, ← exp_add, rpow_def_of_pos w.pos, exp_le_exp]
      have len : log w.width ≤ n * log (1-M.p) := by
        rw [← log_pow]
        exact log_le_log w.pos (tile_bounds hw).2
      have scale : (d-s) * log w.width ≤ -3*n*δ := by
        unfold δ
        price only [ds, len]
      have gain : t*M.gain a w ≤ (t*x+δ)*n := by
        rw [← div_le_iff₀ (Nat.cast_pos.mpr np), mul_div_assoc]
        price only [hx, small]
      change M.P (t,d) = _ at eq
      rw [eq]
      dsimp only
      price only [gain, scale, big, (M.H (t,d)).abs_le a, (M.H (t,d)).abs_le w.state]

lemma blocks : M.Blocks M.profile := ⟨M.within, fun r _ => M.upper r, M.lower⟩

/-! ### Poisson corrections -/

def corrected (a) := M.score a + M.Ht (0,1) a

lemma deviation (a w) :
    M.fluct (0,1) a 1 w = M.corrected w.state - M.corrected a - M.center := by
  rw [fluct, corrected, corrected, gain, center, Nat.cast_one]
  price only

lemma to_avg (a) (f : M.state → ℝ) :
    ∑ w ∈ M.tiles a 1, M.mass (0,1) a 1 w * f w.state =
      (M.step a).avg (fun i => f ((M.step a).child i)) := by
  rw [M.tiles_one, Branch.avg]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mass_length, digit_width (Finset.mem_range.mp hi)]
  rfl

lemma tree :
    TreeData M.step M.read M.corrected (M.Htt (0,1)) M.center (√(M.v (0,1))) where
  widths := M.widths
  read_succ := M.read_succ
  read_zero := by
    obtain ⟨C,h⟩ := M.read_zero
    refine ⟨C + ‖M.Ht (0,1)‖, fun a x hx => ?_⟩
    unfold corrected
    price only [h a x hx, (M.Ht (0,1)).abs_le a]
  score_step := by
    obtain ⟨C,h⟩ := M.score_step
    refine ⟨C + 2 * ‖M.Ht (0,1)‖, fun a i hi => ?_⟩
    unfold corrected
    price only [h a i hi, (M.Ht (0,1)).abs_le a, (M.Ht (0,1)).abs_le ((M.step a).child i)]
  corrector_bound := ⟨_, (M.Htt (0,1)).abs_le⟩
  sigma_pos := sqrt_pos.mpr (M.variance_pos _)
  mean a := by
    have e := M.first (0,1) a 1
    simp only [deviation] at e
    rw [M.to_avg a (fun b => M.corrected b - M.corrected a - M.center),
      Branch.avg_sub, Branch.avg_sub, Branch.avg_const, Branch.avg_const,
      sub_sub, sub_eq_zero] at e
    exact e
  variance a := by
    rw [Real.sq_sqrt (M.variance_pos _).le, add_comm,
      ← M.to_avg a (fun b =>
        (M.corrected b - M.corrected a - M.center)^2 + M.Htt (0,1) b)]
    simpa only [deviation, Nat.cast_one, one_mul] using M.second (0,1) a 1

/-- The profile, block estimates, and two Poisson equations for a machine. -/
public theorem pressure :
    ∃ (P : Profile) (c τ : ℝ) (m g : M.state → ℝ),
      P.Good c ∧ M.Blocks P ∧ 1/2 ≤ P.hi - P.lo ∧ TreeData M.step M.read m g c τ :=
  ⟨_, _, _, _, _, M.good, M.blocks, M.band_width, M.tree⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine
