module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global gauge construction

Starting with a pin-local gauge, we extend to the sink, then correct
using a Lyapunov function for generator flow on the sphere. We obtain
both a global gauge and a signed variant for making a gate, as in Aj1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Function Set
open scoped ContDiff Topology

open Extensions

local notation "X" => ℝ × V 3
local notation "Y" => ℝ × (X →L[ℝ] ℝ)

/-!
## Setting the gauge at both poles

We record our dynamics input and introduce some auxiliary tools, including a
density comparable to squared distance to the pin and equal to 1 near the sink.

We glue the pin-local gauge to a positive gauge near the sink with negative rate
there, obtained from period negativity.
-/

section Poles

/-- Angular distance (sup norm) to a pole. -/
def sep (p : ℝ → V 3) (q : X) : ℝ := dist q.2 (p q.1)

/-- Dynamics and rates. The key input is uniform contraction toward
the pin after a sufficiently long backward time, outside an arbitrarily
small neighborhood of the sink. -/
structure Stream (n : ℕ) (P : ℝ) (B : X → V 3) (a : X → ℝ)
    (pin sink : ℝ → V 3) (f : X × ℝ → X) : Prop where
  n3 : 3 ≤ n
  pos : 0 < P
  B_period : Periodic B (P, 0)
  B_cd (q : X) : rad q.2 = 1 → ContDiffAt ℝ n B q
  a_period : Periodic a (P, 0)
  a_cd (q : X) : rad q.2 = 1 → ContDiffAt ℝ n a q
  pin_rad (t : ℝ) : rad (pin t) = 1
  pin_cd : ContDiff ℝ n pin
  pin_period : Periodic pin P
  sink_rad (t : ℝ) : rad (sink t) = 1
  sink_cd : ContDiff ℝ n sink
  sink_period : Periodic sink P
  ne (t : ℝ) : pin t ≠ sink t
  int_sink : (∫ t in (0 : ℝ)..P, a (t, sink t)) < 0
  orbit_rad {q : X} : rad q.2 = 1 → ∀ s, rad (f (q, s)).2 = 1
  orbit_cd {q : X} : rad q.2 = 1 → ∀ s, ContDiffAt ℝ n f (q, s)
  orbit_period {q : X} : rad q.2 = 1 → ∀ s, f (q + (P, 0), s) = f (q, s) + (P, 0)
  init {q : X} : rad q.2 = 1 → f (q, 0) = q
  add {q : X} : rad q.2 = 1 → ∀ s t, f (f (q, s), t) = f (q, s + t)
  deriv {q : X} : rad q.2 = 1 → HasDerivAt (fun s => f (q, s)) (1, B q) 0
  pin_orbit (t s : ℝ) : f ((t, pin t), s) = (t + s, pin (t + s))
  sink_orbit (t s : ℝ) : f ((t, sink t), s) = (t + s, sink (t + s))
  contract : ∀ δ > 0, ∀ ε > 0, ∃ T ≥ 1, ∀ q : X, rad q.2 = 1 →
    δ ≤ sep sink q → sep pin (f (q, -T)) ≤ ε * sep pin q

variable {n : ℕ} {P : ℝ} {B : X → V 3} {a : X → ℝ} {pin sink : ℝ → V 3}
  {f : X × ℝ → X} (h : Stream n P B a pin sink f)
  {F : X × Y → ℝ} {Γ L D : X → ℝ} {q : X}

lemma cyl_min (hP : 0 < P) (c : ∀ q : X, rad q.2 = 1 → ContinuousAt L q)
    (per : Periodic L (P, 0)) (pos : ∀ q : X, rad q.2 = 1 → 0 < L q) :
    ∃ b > 0, ∀ q : X, rad q.2 = 1 → b ≤ L q := by
  obtain ⟨b, hb, bound⟩ := (compact_cycle P).exists_forall_le'
    (fun q hq => (c q hq.2).continuousWithinAt)
    (fun q hq => pos q hq.2)
  exact ⟨b, hb, cycle_all hP (per.comp (b ≤ ·)) bound⟩

lemma sep_period (hp : Periodic pin P) : Periodic (sep pin) (P, 0) := fun q => by
  rw [sep, sep, Prod.snd_add, Prod.fst_add, add_zero, hp q.1]

lemma cont_sep (c : Continuous pin) : Continuous (sep pin) :=
  continuous_snd.dist (c.comp continuous_fst)

lemma sep_nonneg (pin : ℝ → V 3) (q : X) : 0 ≤ sep pin q := dist_nonneg

lemma cyl_quadratic (hP : 0 < P)
    (hp : ∀ t, rad (pin t) = 1) (pp : Periodic pin P)
    (cd : ∀ q : X, rad q.2 = 1 → ContDiffAt ℝ 2 L q) (per : Periodic L (P, 0))
    (flat : ∀ t, jet (L ∘ proj) (t, pin t) = 0) :
    ∃ C > 0, ∀ q : X, rad q.2 = 1 → |L q| ≤ C * sep pin q ^ 2 := by
  obtain ⟨C, hC, bound⟩ := quadratic_bound (compact_cycle P)
    (fun q hq => (cd _ (proj_mem q)).comp q (cd_proj hq.2))
  refine ⟨C, hC, cycle_all hP ?_ ?_⟩
  · intro q
    dsimp only
    rw [per q, sep_period pp q]
  · intro q hq
    have hh := bound (q.1, pin q.1) ⟨hq.1, hp _⟩ (flat q.1) q hq
    simpa only [Real.norm_eq_abs, comp_apply, proj_eq hq.2, Prod.dist_eq,
      sep, dist_self, max_eq_right dist_nonneg] using hh

lemma jet_zero (pos : ∀ x, 0 ≤ L x) (eq : L q = 0) : jet L q = 0 := by
  have hq : IsLocalMin L q := .of_forall fun x => eq.trans_le (pos x)
  exact Prod.ext eq hq.fderiv_eq_zero

lemma pole_period (pp : Periodic pin P) (per : Periodic L (P, 0)) :
    Periodic (fun t => L (t, pin t)) P := fun t => by
  have eq : (t + P, pin (t + P)) = (t, pin t) + (P, 0) :=
    Prod.ext rfl ((pp t).trans (add_zero _).symm)
  dsimp only
  rw [eq, per (t, pin t)]

lemma cd_transition (n : ℕ) : ContDiff ℝ n Real.smoothTransition := by
  rw [← WithTop.coe_natCast]
  exact Real.smoothTransition.contDiff

/-! ### Density -/

/-- Euclidean squared distance to a pole. -/
def sqSep (p : ℝ → V 3) (q : X) : ℝ := rad (q.2 - p q.1) ^ 2

def denom (pin sink : ℝ → V 3) (q : X) : ℝ :=
  sqSep pin q + expNegInvGlue (sqSep sink q - sqSep pin q)

/-- Squared-distance density with plateau near the sink. -/
def density (pin sink : ℝ → V 3) (q : X) : ℝ :=
  (denom pin sink q)⁻¹ * sqSep pin q

lemma sqSep_cd (c : ContDiff ℝ n pin) : ContDiff ℝ n (sqSep pin) :=
  contDiff_sq_rad.comp (contDiff_snd.sub (c.comp contDiff_fst))

lemma sqSep_period (p : Periodic pin P) : Periodic (sqSep pin) (P, 0) := fun q => by
  rw [sqSep, sqSep, Prod.snd_add, Prod.fst_add, add_zero, p q.1]

lemma sqSep_zero (pin : ℝ → V 3) (t : ℝ) : sqSep pin (t, pin t) = 0 := by simp [sqSep]

lemma sqSep_pos (off : q.2 ≠ pin q.1) : 0 < sqSep pin q :=
  pow_pos (rad_pos_iff.mpr (sub_ne_zero.mpr off)) _

lemma density_pin (pin sink : ℝ → V 3) (t : ℝ) : density pin sink (t, pin t) = 0 := by
  rw [density, sqSep_zero, mul_zero]

namespace Stream

include h

lemma three : (3 : ℕ∞ω) ≤ n := by exact_mod_cast h.n3
lemma two : (2 : ℕ∞ω) ≤ n := le_trans (by decide) h.three
lemma nonzero : (n : ℕ∞ω) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide) h.two)

private lemma denom_cd : ContDiff ℝ n (denom pin sink) := by
  have eg : ContDiff ℝ n expNegInvGlue := by
    rw [← WithTop.coe_natCast]
    exact expNegInvGlue.contDiff
  exact (sqSep_cd h.pin_cd).add (eg.comp ((sqSep_cd h.sink_cd).sub (sqSep_cd h.pin_cd)))

private lemma denom_period : Periodic (denom pin sink) (P, 0) := fun q => by
  rw [denom, denom, sqSep_period h.pin_period q, sqSep_period h.sink_period q]

private lemma denom_pos (q : X) : 0 < denom pin sink q := by
  rcases q with ⟨t, x⟩
  by_cases eq : x = pin t
  · subst x
    rw [denom, sqSep_zero, sub_zero, zero_add]
    exact expNegInvGlue.pos_of_pos (sqSep_pos (h.ne t))
  · exact add_pos_of_pos_of_nonneg (sqSep_pos eq) (expNegInvGlue.nonneg _)

lemma density_cd : ContDiff ℝ n (density pin sink) :=
  (h.denom_cd.inv (fun q => (h.denom_pos q).ne')).mul (sqSep_cd h.pin_cd)

lemma density_period : Periodic (density pin sink) (P, 0) := fun q => by
  rw [density, density, h.denom_period q, sqSep_period h.pin_period q]

lemma density_nonneg (q : X) : 0 ≤ density pin sink q :=
  mul_nonneg (inv_nonneg.mpr (h.denom_pos q).le) (sq_nonneg _)

lemma density_le (q : X) : density pin sink q ≤ 1 := by
  rw [density, inv_mul_le_iff₀ (h.denom_pos q), mul_one]
  exact le_add_of_nonneg_right (expNegInvGlue.nonneg _)

lemma density_near_sink (t : ℝ) :
    ∀ᶠ q in 𝓝 (t, sink t), density pin sink q = 1 := by
  have lt : sqSep sink (t, sink t) < sqSep pin (t, sink t) := by
    rw [sqSep_zero]
    exact sqSep_pos (h.ne t).symm
  filter_upwards [(sqSep_cd h.sink_cd).continuous.continuousAt.eventually_lt
    (sqSep_cd h.pin_cd).continuous.continuousAt lt] with q hq
  have eq : denom pin sink q = sqSep pin q := by
    rw [denom, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hq.le), add_zero]
  rw [density, ← eq, inv_mul_cancel₀ (h.denom_pos q).ne']

lemma density_sink (t : ℝ) : density pin sink (t, sink t) = 1 :=
  (h.density_near_sink t).self_of_nhds

lemma density_lower : ∃ c > 0, ∀ q : X, rad q.2 = 1 →
    c * sep pin q ^ 2 ≤ density pin sink q := by
  obtain ⟨c, hc, bound⟩ := cyl_min h.pos (L := fun q => (denom pin sink q)⁻¹)
    (fun q _ => h.denom_cd.continuous.continuousAt.inv₀ (h.denom_pos q).ne')
    (h.denom_period.comp Inv.inv)
    (fun q _ => inv_pos.mpr (h.denom_pos q))
  refine ⟨c, hc, fun q hq => mul_le_mul (bound q hq) ?_ (sq_nonneg _)
    (inv_nonneg.mpr (h.denom_pos q).le)⟩
  rw [sep, dist_eq_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_rad _) _

lemma density_upper : ∃ C > 0, ∀ q : X, rad q.2 = 1 →
    |density pin sink q| ≤ C * sep pin q ^ 2 := by
  refine cyl_quadratic h.pos h.pin_rad h.pin_period
    (fun _ _ => (h.density_cd.of_le h.two).contDiffAt) h.density_period ?_
  intro t
  refine jet_zero (fun _ => h.density_nonneg _) ?_
  rw [comp_apply, proj_eq (h.pin_rad t), density_pin]

/-! ### Normalization near the sink -/

lemma sink_gauge : ∃ S : X → ℝ, ContDiff ℝ n S ∧ Periodic S (P, 0) ∧
    (∀ q, 0 < S q) ∧ ∀ t, 0 < linear B a S (t, sink t) := by
  let u (t : ℝ) := a (t, sink t)
  let I (t : ℝ) := ∫ s in (0 : ℝ)..t, u s
  let k := I P / P
  let v (t : ℝ) := Real.exp (I t - k * t)
  have pu : Periodic u P := pole_period h.sink_period h.a_period
  have cu : ContDiff ℝ n u := contDiff_iff_contDiffAt.mpr fun t =>
    (h.a_cd (t, sink t) (h.sink_rad t)).comp (f := fun t => (t, sink t)) t
      (contDiffAt_id.prodMk h.sink_cd.contDiffAt)
  have ci := cu.continuous
  have neg : k < 0 := div_neg_of_neg_of_pos h.int_sink h.pos
  have jump (t : ℝ) : I (t + P) = I t + I P := by
    unfold I
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (ci.intervalIntegrable 0 t) (ci.intervalIntegrable t (t + P)),
      pu.intervalIntegral_add_eq t 0, zero_add]
  have pv : Periodic v P := fun t => by
    unfold v
    have eq : k * P = I P := div_mul_cancel₀ _ h.pos.ne'
    rw [jump, mul_add, eq, add_sub_add_right_eq_sub]
  have cI : ContDiff ℝ n I := contDiff_iff_contDiffAt.mpr fun _ =>
    ContDiffAt.integral (r₀ := fun p => u p.2) contDiffAt_const contDiffAt_id
      (fun _ _ => (cu.comp contDiff_snd).contDiffAt) (WithTop.natCast_ne_top n)
  have cv : ContDiff ℝ n v := (cI.sub (contDiff_const.mul contDiff_id)).exp
  refine ⟨v ∘ Prod.fst, cv.comp contDiff_fst, fun q => pv q.1, fun _ => Real.exp_pos _, ?_⟩
  intro t
  have di : HasDerivAt I (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (ci.intervalIntegrable _ _)
      ci.stronglyMeasurable.stronglyMeasurableAtFilter ci.continuousAt
  have dv : HasDerivAt v (v t * (u t - k)) t := by
    have d := (di.sub ((hasDerivAt_id' t).const_mul k)).exp
    rw [mul_one] at d
    exact d
  rw [linear, (dv.comp_hasFDerivAt (t, sink t) hasFDerivAt_fst).fderiv]
  change 0 < v t * (u t - k) * 1 - u t * v t
  rw [mul_one, sub_pos, mul_comm (u t)]
  have lt : u t < u t - k := by
    rw [sub_eq_add_neg]
    exact lt_add_of_pos_right _ (neg_pos.mpr neg)
  exact mul_lt_mul_of_pos_left lt (Real.exp_pos _)

private lemma glue_weight (g : LocalGauge n P F Γ B a pin L D) :
    ∃ w : X → ℝ, ContDiff ℝ n w ∧ Periodic w (P, 0) ∧
      (∀ q, w q ∈ Icc 0 1) ∧
      (∀ t, ∀ᶠ q in 𝓝 (t, pin t), w q = 1) ∧
      (∀ t, ∀ᶠ q in 𝓝 (t, sink t), w q = 0) ∧
      (∀ q, L q ≤ 0 → w q = 0) := by
  have c : Continuous (fun q : X => L (q.1, pin q.1)) :=
    g.L_cd.continuous.comp (continuous_fst.prodMk (h.pin_cd.continuous.comp continuous_fst))
  obtain ⟨b, hb, bound⟩ := cyl_min h.pos (fun _ _ => c.continuousAt)
    (fun q => pole_period h.pin_period g.L_period q.1) (fun q _ => g.pos q.1)
  let m := b / 2
  have hm : 0 < m := half_pos hb
  let z (q : X) := ((1 - density pin sink q) * L q) / m
  have cz : ContDiff ℝ n z :=
    ((contDiff_const.sub h.density_cd).mul g.L_cd).div_const m
  have pz : Periodic z (P, 0) := fun q => by
    unfold z
    rw [h.density_period q, g.L_period q]
  refine ⟨Real.smoothTransition ∘ z, (cd_transition n).comp cz,
    pz.comp Real.smoothTransition, fun _ => ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro t
    have gt : 1 < z (t, pin t) := by
      rw [show z (t, pin t) = L (t, pin t) / m by
        simp [z, density_pin], lt_div_iff₀ hm, one_mul]
      exact (half_lt_self hb).trans_le (bound (t, pin t) (h.pin_rad t))
    exact (cz.continuous.continuousAt.eventually (lt_mem_nhds gt)).mono fun _ hq =>
      Real.smoothTransition.one_of_one_le hq.le
  · intro t
    filter_upwards [h.density_near_sink t] with q hq
    have eq : z q = 0 := by simp [z, hq]
    rw [comp_apply, eq, Real.smoothTransition.zero]
  · intro q hq
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.density_le q)) hq) hm.le

lemma glue (g : LocalGauge n P F Γ B a pin L D) :
    ∃ M, LocalGauge n P F Γ B a pin M D ∧
      (∀ q, 0 < M q) ∧ (∀ t, 0 < linear B a M (t, sink t)) := by
  obtain ⟨S, cs, ps, pos, good⟩ := h.sink_gauge
  obtain ⟨w, cw, pw, hw, atPin, atSink, off⟩ := h.glue_weight g
  let M (q : X) := w q * L q + (1 - w q) * S q
  have cm : ContDiff ℝ n M := (cw.mul g.L_cd).add ((contDiff_const.sub cw).mul cs)
  have pm : Periodic M (P, 0) := fun q => by
    unfold M
    rw [pw q, g.L_period q, ps q]
  refine ⟨M, g.congr h.pin_rad cm pm ?_, ?_, ?_⟩
  · intro t
    filter_upwards [atPin t] with q hq
    simp [M, hq]
  · intro q
    rcases (hw q).1.eq_or_lt with eq | gt
    · simpa [M, eq.symm] using pos q
    · have posL : 0 < L q := lt_of_not_ge fun hq => gt.ne' (off q hq)
      exact add_pos_of_pos_of_nonneg (mul_pos gt posL)
        (mul_nonneg (sub_nonneg.mpr (hw q).2) (pos q).le)
  · intro t
    have eq : M =ᶠ[𝓝 (t, sink t)] S := by
      filter_upwards [atSink t] with q hq
      simp [M, hq]
    rw [linear_congr _ _ (jet_congr eq)]
    exact good t

lemma linear_cd (cl : ContDiff ℝ n L) (q : X) (hq : rad q.2 = 1) :
    ContDiffAt ℝ 2 (linear B a L) q :=
  cd_linear B a (cl.of_le h.three).contDiffAt
    ((h.B_cd q hq).of_le h.two) ((h.a_cd q hq).of_le h.two)

lemma linear_bound (g : LocalGauge n P F Γ B a pin L D) :
    ∃ C > 0, ∀ q : X, rad q.2 = 1 → |linear B a L q| ≤ C * sep pin q ^ 2 :=
  cyl_quadratic h.pos h.pin_rad h.pin_period (h.linear_cd g.L_cd)
    (period_linear B a g.L_period h.B_period h.a_period) g.flat

end Stream

end Poles

/-!
## Lyapunov correction

We build a periodic Lyapunov function from a long finite-time past integral of
our density. It is nonnegative and vanishes on the pin.

* Away from a neighborhood of the sink, its rate of increase along the generator
  is bounded below by a positive multiple of squared distance to the pin. This
  follows from backward contraction and comparability of the density to that
  squared distance.
* Near the sink, the density has its maximum value one, so we still have
  nonnegative rate of increase. Also the Lyapunov function is bounded away from
  zero there.

This implements the global part of the contact gauge normalization in Aj1.
-/

section Lyap

/-- Integrated density, extended off the sphere and cut off near zero. -/
def height (pin sink : ℝ → V 3) (f : X × ℝ → X) (T : ℝ) (q : X) : ℝ :=
  Real.smoothTransition (2 * rad q.2 ^ 2 - 1) *
    ∫ s in (-T)..0, density pin sink (f (proj q, s))

/-- Generator derivative. -/
def rise (B : X → V 3) (H : X → ℝ) (q : X) : ℝ :=
  fderiv ℝ H q (1, B q)

variable {n : ℕ} {P : ℝ} {B : X → V 3} {a : X → ℝ} {pin sink : ℝ → V 3}
  {f : X × ℝ → X} (h : Stream n P B a pin sink f)
  {F : X × Y → ℝ} {Γ L D : X → ℝ} {q : X}
  {T : ℝ}

lemma height_eq (pin sink : ℝ → V 3) (f : X × ℝ → X) (T : ℝ) (hq : rad q.2 = 1) :
    height pin sink f T q = ∫ s in (-T)..0, density pin sink (f (q, s)) := by
  rw [height, proj_eq hq, hq]
  norm_num [Real.smoothTransition.one]

private lemma sliding_integral {u : ℝ → ℝ} (c : Continuous u) (l r : ℝ) :
    HasDerivAt (fun s => ∫ t in l..r, u (s + t)) (u r - u l) 0 := by
  simp_rw [intervalIntegral.integral_comp_add_left]
  have d := intervalIntegral.integral_hasFDerivAt (c.intervalIntegrable (0 + l) (0 + r))
    c.stronglyMeasurable.stronglyMeasurableAtFilter
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt c.continuousAt
  have chain := d.comp_hasDerivAt (f := fun s => (s + l, s + r)) 0
    (((hasDerivAt_id' _).add_const l).prodMk ((hasDerivAt_id' _).add_const r))
  change HasDerivAt _ ((1 : ℝ) • u (0 + r) - (1 : ℝ) • u (0 + l)) _ at chain
  simp only [zero_add, one_smul] at chain
  exact chain

namespace Stream
include h

lemma height_period (T : ℝ) : Periodic (height pin sink f T) (P, 0) := fun q => by
  have eq : proj (q + (P, 0)) = proj q + (P, 0) := by
    simp [proj, Prod.add_def]
  simp_rw [height, Prod.snd_add, add_zero, eq, h.orbit_period (proj_mem q), h.density_period _]

lemma height_nonneg (hT : 0 ≤ T) (q : X) : 0 ≤ height pin sink f T q :=
  mul_nonneg (Real.smoothTransition.nonneg _)
    (intervalIntegral.integral_nonneg (neg_nonpos.mpr hT) (fun _ _ => h.density_nonneg _))

lemma height_pin (T t : ℝ) : height pin sink f T (t, pin t) = 0 := by
  rw [height_eq _ _ _ _ (h.pin_rad t)]
  simp [h.pin_orbit, density_pin]

lemma height_sink (T t : ℝ) : height pin sink f T (t, sink t) = T := by
  rw [height_eq _ _ _ _ (h.sink_rad t)]
  simp [h.sink_orbit, h.density_sink]

lemma height_cd (T : ℝ) : ContDiff ℝ n (height pin sink f T) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have c : ContDiff ℝ n (fun q : X => 2 * rad q.2 ^ 2 - 1) :=
    (contDiff_const.mul (contDiff_sq_rad.comp contDiff_snd)).sub contDiff_const
  by_cases zero : q.2 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have neg : 2 * rad q.2 ^ 2 - 1 < 0 := by simp [zero]
    filter_upwards [c.continuous.continuousAt.eventually (gt_mem_nhds neg)] with x hx
    rw [height, Real.smoothTransition.zero_of_nonpos hx.le, zero_mul]
  · refine ((cd_transition n).comp c).contDiffAt.mul ?_
    let H (x : X) := ∫ s in (-T)..0, density pin sink (f (x, s))
    have ch : ContDiffAt ℝ n H (proj q) :=
      ContDiffAt.integral (r₀ := density pin sink ∘ f) contDiffAt_const contDiffAt_const
        (fun _ _ => h.density_cd.contDiffAt.comp _ (h.orbit_cd (proj_mem q) _))
        (WithTop.natCast_ne_top n)
    have cp : ContDiffAt ℝ n proj q :=
      contDiffAt_fst.prodMk ((contDiffAt_angle zero).comp q contDiffAt_snd)
    exact ch.comp q cp

private lemma orbit_cont (hq : rad q.2 = 1) :
    Continuous (fun s => density pin sink (f (q, s))) := by
  refine h.density_cd.continuous.comp (f := fun s => f (q, s)) ?_
  exact continuous_iff_continuousAt.mpr fun s =>
    (h.orbit_cd hq s).continuousAt.comp (f := Prod.mk q)
      (continuousAt_const.prodMk continuousAt_id)

lemma height_lower (hT : 1 ≤ T) (hq : rad q.2 = 1) :
    height pin sink f 1 q ≤ height pin sink f T q := by
  rw [height_eq _ _ _ _ hq, height_eq _ _ _ _ hq]
  exact intervalIntegral.integral_mono_interval (neg_le_neg hT) (by norm_num) le_rfl
    (.of_forall fun _ => h.density_nonneg _) ((h.orbit_cont hq).intervalIntegrable _ _)

lemma rise_height (T : ℝ) (hq : rad q.2 = 1) :
    rise B (height pin sink f T) q =
      density pin sink q - density pin sink (f (q, -T)) := by
  have d := ((h.height_cd T).differentiable h.nonzero (f (q, 0))).hasFDerivAt.comp_hasDerivAt
    (f := fun s => f (q, s)) 0 (h.deriv hq)
  have eq : (height pin sink f T ∘ fun s => f (q, s)) =
      (fun s => ∫ t in (-T)..0, density pin sink (f (q, s + t))) := by
    funext s
    simp_rw [comp_apply, height_eq _ _ _ _ (h.orbit_rad hq s), h.add hq]
  rw [eq, h.init hq] at d
  have val := d.unique (sliding_integral (h.orbit_cont hq) (-T) 0)
  rw [h.init hq] at val
  exact val

private lemma sink_tube {M : X → Prop} (per : Periodic M (P, 0))
    (along : ∀ t, ∀ᶠ q in 𝓝 (t, sink t), M q) :
    ∃ δ > 0, ∀ q : X, rad q.2 = 1 → sep sink q < δ → M q := by
  have ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q : X, rad q.2 = 1 → sep sink q < δ → M q := by
    refine cycle_eventually h.pos ?_ ?_
    · intro δ q
      dsimp only
      rw [sep_period h.sink_period q, per q]
    · rintro ⟨t, x⟩ -
      by_cases eq : x = sink t
      · subst x
        exact (continuousAt_snd.eventually (along t)).mono fun _ hv _ _ => hv
      · have pos : 0 < sep sink (t, x) := dist_pos.mpr eq
        have c : Continuous (fun z : ℝ × X => sep sink z.2) :=
          (cont_sep h.sink_cd.continuous).comp continuous_snd
        have gt : ∀ᶠ z in 𝓝 ((0 : ℝ), t, x), z.1 < sep sink z.2 :=
          continuousAt_fst.eventually_lt c.continuousAt pos
        exact gt.mono fun _ hz _ lt => (hz.asymm lt).elim
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists

private lemma sink_patch (cd : ContDiff ℝ n L) (per : Periodic L (P, 0))
    (good : ∀ t, 0 < linear B a L (t, sink t)) :
    ∃ δ > 0, ∀ q : X, rad q.2 = 1 → sep sink q < δ →
      0 < linear B a L q ∧ 1 / 2 < height pin sink f 1 q ∧ density pin sink q = 1 := by
  refine h.sink_tube ?_ ?_
  · intro q
    dsimp only
    rw [period_linear B a per h.B_period h.a_period q, h.height_period 1 q, h.density_period q]
  · intro t
    have c := (h.linear_cd cd (t, sink t) (h.sink_rad t)).continuousAt
    have gt : 1 / 2 < height pin sink f 1 (t, sink t) := by rw [h.height_sink]; norm_num
    exact (c.eventually (lt_mem_nhds (good t))).and
      (((h.height_cd 1).continuous.continuousAt.eventually (lt_mem_nhds gt)).and
        (h.density_near_sink t))

lemma lyapunov (cd : ContDiff ℝ n L) (per : Periodic L (P, 0))
    (good : ∀ t, 0 < linear B a L (t, sink t)) :
    ∃ T ≥ 1, ∃ k > 0, ∀ q : X, rad q.2 = 1 →
      k * sep pin q ^ 2 ≤ rise B (height pin sink f T) q ∨
      (0 < linear B a L q ∧ 1 / 2 < height pin sink f T q ∧
        0 ≤ rise B (height pin sink f T) q) := by
  obtain ⟨δ, hδ, patch⟩ := h.sink_patch cd per good
  obtain ⟨c, hc, lower⟩ := h.density_lower
  obtain ⟨C, hC, upper⟩ := h.density_upper
  obtain ⟨ε, hε, small⟩ : ∃ ε > 0, C * ε ^ 2 < c := by
    have co : Continuous (fun ε : ℝ => C * ε ^ 2) :=
      continuous_const.mul (continuous_id.pow 2)
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), C * ε ^ 2 < c :=
      co.continuousAt.eventually (gt_mem_nhds (by simpa))
    exact (pos.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨T, hT, back⟩ := h.contract δ hδ ε hε
  refine ⟨T, hT, c - C * ε ^ 2, sub_pos.mpr small, ?_⟩
  intro q hq
  rw [h.rise_height T hq]
  rcases le_or_gt δ (sep sink q) with away | near
  · left
    rw [sub_mul, mul_assoc C, ← mul_pow]
    refine sub_le_sub (lower q hq)
      (((le_abs_self _).trans (upper _ (h.orbit_rad hq _))).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sep_nonneg _ _) (back q hq away) _) hC.le
  · obtain ⟨pos, high, eq⟩ := patch q hq near
    rw [eq]
    exact Or.inr ⟨pos, high.trans_le (h.height_lower hT hq),
      sub_nonneg.mpr (h.density_le _)⟩

end Stream

end Lyap

/-!
## Final adjustment and gauge theorem

Given the positive gauge `L` already normalized at both poles, let
`H` be our Lyapunov function. We try either of

* `exp(C H) L`, a positive gauge;
* `(exp(C H) - 2) L`, a signed gauge, **negative at the pin and positive at
  the sink**, to make a gate.

With `C` large, both yield strict first-order outflow everywhere off
the pin. Indeed, differentiating the exponential yields a large
positive term (relative to squared distance to the pin), except
near the sink, where it's still nonnegative and we rely on prior
normalization.

At the pin the first jet is unchanged up to sign, so we retain
zero first-order and strict second-order outflow.

Thus in either case we get a family of strict outflow surfaces. In
particular in the signed case we'll be able to slide a barrier back
to the reference graph while maintaining strict outflow all the
way until the endpoint.
-/

section Adjust

/-- Final test on coefficients. -/
structure Test (n : ℕ) (P : ℝ) (F : X × Y → ℝ) (Γ : X → ℝ)
    (B : X → V 3) (a : X → ℝ) (pin : ℝ → V 3) (L D : X → ℝ) : Prop where
  L_cd : ContDiff ℝ n L
  D_cd : ContDiff ℝ n D
  L_period : Periodic L (P, 0)
  D_period : Periodic D (P, 0)
  off (q : X) : rad q.2 = 1 → q.2 ≠ pin q.1 → 0 < linear B a L q
  at_pin (t : ℝ) : linear B a L (t, pin t) = 0 ∧ Negative F Γ B a L D (t, pin t)

variable {n : ℕ} {P : ℝ} {B : X → V 3} {a : X → ℝ} {pin sink : ℝ → V 3}
  {f : X × ℝ → X} (h : Stream n P B a pin sink f)
  {F : X × Y → ℝ} {Γ L D : X → ℝ} {q : X}

lemma Test.upper (g : Test n P F Γ B a pin L D) (hP : 0 < P)
    (hn : (3 : ℕ∞ω) ≤ n) (lin : Linearization P F Γ B a) :
    ∃ c < 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ q : X, rad q.2 = 1 →
      res F (sheet Γ L D s) q ≤ c * s ^ 2 := by
  refine strict lin hP (g.L_cd.of_le hn) (g.D_cd.of_le hn) g.L_period g.D_period ?_ ?_
  · rintro ⟨t, x⟩ hx
    by_cases eq : x = pin t
    · subst x
      exact (g.at_pin t).1.ge
    · exact (g.off _ hx eq).le
  · rintro ⟨t, x⟩ hx zero
    by_cases eq : x = pin t
    · subst x
      exact (g.at_pin t).2
    · exact ((g.off _ hx eq).ne' zero).elim

lemma rate_eq (pos : 0 < L q) :
    rate B a L q = -(linear B a L q / L q) := by
  rw [rate, linear, sub_div, mul_div_cancel_right₀ _ pos.ne', neg_sub]

lemma Test.gauge (g : Test n P F Γ B a pin L D) (hP : 0 < P)
    (hn : (3 : ℕ∞ω) ≤ n) (lin : Linearization P F Γ B a) (pos : ∀ q, 0 < L q) :
    Gauge n P F Γ B a pin L D where
  L_cd := g.L_cd
  D_cd := g.D_cd
  L_period := g.L_period
  D_period := g.D_period
  pos := pos
  upper := g.upper hP hn lin
  neg q hq off := by
    rw [rate_eq (pos q), neg_neg_iff_pos]
    exact div_pos (g.off q hq off) (pos q)
  zero t := by rw [rate_eq (pos _), (g.at_pin t).1, zero_div, neg_zero]

section Weight

private def weight (C j : ℝ) (H : X → ℝ) (q : X) : ℝ :=
  Real.exp (C * H q) - j

variable {C j : ℝ} {H : X → ℝ}

private lemma weight_cd (c : ContDiff ℝ n H) : ContDiff ℝ n (weight C j H) :=
  (contDiff_const.mul c).exp.sub contDiff_const

private lemma weight_pin (zero : H q = 0) : weight C j H q = 1 - j := by
  rw [weight, zero, mul_zero, Real.exp_zero]

private lemma weight_df (d : DifferentiableAt ℝ H q) :
    fderiv ℝ (weight C j H) q = Real.exp (C * H q) • C • fderiv ℝ H q := by
  have d' : DifferentiableAt ℝ (fun q => C * H q) q := (differentiableAt_const C).fun_mul d
  unfold weight
  rw [fderiv_sub_const, fderiv_exp d', fderiv_const_mul d]

private lemma weight_sink (hC : 2 ≤ C) (hj : j ≤ 2) (hq : 1 / 2 < H q) :
    0 < weight C j H q := by
  have gt : 1 < C * H q := by
    rw [show (1 : ℝ) = 2 * (1 / 2) by norm_num]
    exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hC hq (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hq.le)
  have gt' : 2 < C * H q + 1 := by linarith only [gt]
  exact sub_pos.mpr (lt_of_le_of_lt hj (gt'.trans_le (Real.add_one_le_exp _)))

private lemma weight_abs (hC : 0 ≤ C) (hj : j ∈ Icc 0 2) (hq : 0 ≤ H q) :
    |weight C j H q| ≤ Real.exp (C * H q) := by
  rw [weight, abs_sub_le_iff]
  refine ⟨sub_le_self _ hj.1, sub_le_iff_le_add.mpr (hj.2.trans ?_)⟩
  have ge : 1 ≤ Real.exp (C * H q) := Real.one_le_exp (mul_nonneg hC hq)
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add ge ge

private lemma off_test (hC : 2 ≤ C) (hj : j ∈ Icc 0 2)
    (d : DifferentiableAt ℝ H q) (dw : DifferentiableAt ℝ (weight C j H) q)
    (dl : DifferentiableAt ℝ L q) (pos : 0 < L q) (hq : 0 ≤ H q)
    (cases : |linear B a L q| < C * rise B H q * L q ∨
      (0 < linear B a L q ∧ 1 / 2 < H q ∧ 0 ≤ rise B H q)) :
    0 < linear B a (fun q => weight C j H q * L q) q := by
  have nonneg : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 2).trans hC
  have epos := Real.exp_pos (C * H q)
  rw [linear_mul B a dw dl, weight_df d, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mul_assoc (Real.exp _)]
  rcases cases with big | ⟨good, near, ge⟩
  · rw [add_comm, ← neg_lt_iff_pos_add]
    refine (neg_le_abs _).trans_lt (lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left big epos))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_abs nonneg hj hq) (abs_nonneg _)
  · exact add_pos_of_pos_of_nonneg (mul_pos (weight_sink hC hj.2 near) good)
      (mul_nonneg epos.le (mul_nonneg (mul_nonneg nonneg ge) pos.le))

private lemma pin_test (hj : j = 0 ∨ j = 2)
    (d : DifferentiableAt ℝ H q) (dw : DifferentiableAt ℝ (weight C j H) q)
    (dl : DifferentiableAt ℝ L q)
    (nonneg : ∀ q, 0 ≤ H q) (zero : H q = 0)
    (eq : linear B a L q = 0) (neg : Negative F Γ B a L D q) :
    linear B a (fun q => weight C j H q * L q) q = 0 ∧
      Negative F Γ B a (fun q => weight C j H q * L q) D q := by
  have dh : fderiv ℝ H q = 0 := congrArg Prod.snd (jet_zero nonneg zero)
  have dz : fderiv ℝ (weight C j H) q = 0 := by rw [weight_df d, dh, smul_zero, smul_zero]
  constructor
  · rw [linear_mul B a dw dl, eq, dz]
    simp
  · rcases hj with rfl | rfl
    · apply neg.congr
      exact jet_mul (Prod.ext ((weight_pin zero).trans (sub_zero _)) dz) dw dl
    · apply neg.congr_neg
      have val : weight C 2 H q = -1 := (weight_pin zero).trans (by norm_num)
      rw [jet, jet, fderiv_fun_mul dw dl, dz, smul_zero, add_zero, val, neg_one_smul, neg_one_mul]
      rfl

end Weight

private lemma dominate {K k b C d y r v : ℝ}
    (hk : 0 < k) (hb : 0 < b) (hC : 0 ≤ C) (big : K / (k * b) < C)
    (hd : 0 < d) (hy : b ≤ y)
    (hr : k * d ^ 2 ≤ r)
    (hv : |v| ≤ K * d ^ 2) :
    |v| < C * r * y := by
  have gt := (div_lt_iff₀ (mul_pos hk hb)).mp big
  calc
    |v| < (C * (k * b)) * d ^ 2 :=
      hv.trans_lt (mul_lt_mul_of_pos_right gt (pow_pos hd _))
    _ = C * ((k * d ^ 2) * b) := by ac_rfl
    _ ≤ C * r * y := by
      have nn : 0 ≤ r := (mul_nonneg hk.le (sq_nonneg d)).trans hr
      rw [mul_assoc C r]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hr hy hb.le nn) hC

namespace Stream
include h

lemma adjust (lin : Linearization P F Γ B a) (ribbon : HasRibbon n P F Γ pin)
    (j : ℝ) (hj : j = 0 ∨ j = 2) :
    ∃ M D, Test n P F Γ B a pin M D ∧
      (j = 0 → ∀ q, 0 < M q) ∧
      (j = 2 → ∀ t, M (t, pin t) < 0) ∧
      (∀ t, 0 < M (t, sink t)) := by
  have hj' : j ∈ Icc 0 2 := by rcases hj with rfl | rfl <;> norm_num
  obtain ⟨L₀, D, g₀⟩ := exists_localGauge lin h.pos
    ((by decide : (1 : ℕ) ≤ 3).trans h.n3) ribbon h.pin_rad
  obtain ⟨L, g, pos, good⟩ := h.glue g₀
  obtain ⟨T, hT, k, hk, lyap⟩ := h.lyapunov g.L_cd g.L_period good
  obtain ⟨K, -, bound⟩ := h.linear_bound g
  obtain ⟨b, hb, lower⟩ := cyl_min h.pos (fun _ _ => g.L_cd.continuous.continuousAt)
    g.L_period (fun q _ => pos q)
  obtain ⟨C, hC, big⟩ := exists_gt (max 2 (K / (k * b))) |>.imp fun _ => max_lt_iff.mp
  let H := height pin sink f T
  have ch : ContDiff ℝ n H := h.height_cd T
  have cw : ContDiff ℝ n (weight C j H) := weight_cd ch
  have nonneg : ∀ q, 0 ≤ H q := h.height_nonneg (zero_le_one.trans hT)
  have zero : ∀ t, H (t, pin t) = 0 := h.height_pin T
  refine ⟨fun q => weight C j H q * L q, D, {
    L_cd := cw.mul g.L_cd
    D_cd := g.D_cd
    L_period := ?_
    D_period := g.D_period
    off := ?_
    at_pin := ?_
  }, ?_, ?_, ?_⟩
  · have pw : Periodic (weight C j H) (P, 0) :=
      (h.height_period T).comp (fun x => Real.exp (C * x) - j)
    intro q
    dsimp only
    rw [pw q, g.L_period q]
  · intro q hq off
    refine off_test hC.le hj' (ch.differentiable h.nonzero q) (cw.differentiable h.nonzero q)
      (g.L_cd.differentiable h.nonzero q) (pos q) (nonneg q) ?_
    refine (lyap q hq).imp_left fun rise => ?_
    exact dominate hk hb ((by norm_num : (0 : ℝ) ≤ 2).trans hC.le) big
      (show 0 < sep pin q from dist_pos.mpr off) (lower q hq) rise (bound q hq)
  · intro t
    have eq : linear B a L (proj (t, pin t)) = 0 := congrArg Prod.fst (g.flat t)
    rw [proj_eq (h.pin_rad t)] at eq
    exact pin_test hj (ch.differentiable h.nonzero _) (cw.differentiable h.nonzero _)
      (g.L_cd.differentiable h.nonzero _) nonneg (zero t) eq (g.neg t)
  · rintro rfl q
    dsimp only
    rw [weight, sub_zero]
    exact mul_pos (Real.exp_pos _) (pos q)
  · rintro rfl t
    dsimp only
    rw [weight_pin (zero t)]
    exact mul_neg_of_neg_of_pos (by norm_num) (pos _)
  · intro t
    have high : 1 / 2 < H (t, sink t) :=
      ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hT).trans_eq (h.height_sink T t).symm
    exact mul_pos (weight_sink hC.le hj'.2 high) (pos _)

/-- Existence of a global gauge from the pin ribbon and sphere dynamics. -/
lemma exists_gauge (lin : Linearization P F Γ B a) (ribbon : HasRibbon n P F Γ pin) :
    ∃ L D, Gauge n P F Γ B a pin L D := by
  obtain ⟨L, D, g, pos, -⟩ := h.adjust lin ribbon 0 (.inl rfl)
  exact ⟨L, D, g.gauge h.pos h.three lin (pos rfl)⟩

lemma exists_signed (lin : Linearization P F Γ B a) (ribbon : HasRibbon n P F Γ pin) :
    ∃ L D, Test n P F Γ B a pin L D ∧
      (∀ t, L (t, pin t) < 0) ∧ (∀ t, 0 < L (t, sink t)) := by
  obtain ⟨L, D, g, -, neg, pos⟩ := h.adjust lin ribbon 2 (.inr rfl)
  exact ⟨L, D, g, neg rfl, pos⟩

end Stream

end Adjust

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Aj
