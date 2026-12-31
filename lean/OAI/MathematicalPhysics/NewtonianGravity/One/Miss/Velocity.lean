module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# From displacement to velocity

Paper IV. Uniformly small fraction of binary-scale times can have small
projected velocity given the projected displacement and upper speed
estimates of `Signal`. This allows simultaneous velocity readings
(multiple bodies, times, sides, directions).

This is a variant of the sublevel estimate used when sweeping
(see Paper IV, proof of the signed result and reference there to
Corollary 26.4 of Paper I). We need only qualitative uniform
smallness, not a power bound. Instead of controlling phases with
the Kepler velocity circle we use analyticity plus compactness in
binary-scale units (similarity with parameter the speed scale).
After scaling, velocities are bounded by hypothesis. Pair reciprocal
distances are also bounded, via energy and virial. Thus an arc can
be encoded in a bounded region of state space for a polynomial ODE;
in any limit we can still read the velocities. On a fixed interval of
sufficient length, projected velocity is analytic and must hit
absolute value bounded below, by the displacement estimate. These
properties survive limits, so as threshold goes to zero, sublevel
sets uniformly have vanishing measure.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Miss
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι]

namespace Velocity

open Filter Topology
open scoped ENNReal

/-! ## Analytic sublevel-set lemma -/

/-- If continuous functions converge pointwise on an interval, and
the limit is analytic and not identically zero there, then shrinking
sublevel sets have measure tending to zero. -/
lemma sublevel {f : ℝ → ℝ} {T : ℝ} {t : ℝ}
    (ha : AnalyticOnNhd ℝ f (Icc 0 T)) (ht : t ∈ Icc 0 T) (hne : f t ≠ 0)
    {g : ℕ → ℝ → ℝ} (hc : ∀ n, ContinuousOn (g n) (Icc 0 T))
    (hg : ∀ s ∈ Icc 0 T, Tendsto (fun n => g n s) atTop (𝓝 (f s)))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => volume {s ∈ Icc 0 T | |g n s| ≤ u n}) atTop (𝓝 0) := by
  have hz := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_Icc).resolve_left (fun h => hne (h ht))
  rw [← measure_empty (μ := (volume : Measure ℝ))]
  refine tendsto_measure_of_ae_tendsto_indicator _ MeasurableSet.empty
    (fun n => ((hc n).abs.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic).measurableSet)
    (measurableSet_Icc (a := 0) (b := T)) measure_Icc_lt_top.ne
    (Eventually.of_forall fun _ _ h => h.1) ?_
  filter_upwards [compl_mem_ae_iff.mpr ((isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin
    hz).measure_zero volume)] with s hs
  by_cases h : s ∈ Icc 0 T
  · have ne : f s ≠ 0 := fun e => hs ⟨h, fun he => he e⟩
    filter_upwards [hu.eventually_lt (hg s h).abs (abs_pos.mpr ne)] with n hn
    exact iff_of_false (fun hm => hn.not_ge hm.2) (notMem_empty s)
  · exact Eventually.of_forall fun _ => iff_of_false (fun hm => h hm.1) (notMem_empty s)

/-- Uniform version, for linear observations of a compact family of arcs. -/
lemma sparse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : VF E) (ha : AnalyticOnNhd ℝ X.vec X.dom)
    {K : Set E} (hK : IsCompact K) (hKD : K ⊆ X.dom)
    {T ε δ : ℝ} (hT : 0 ≤ T) (he : 0 < ε) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (γ : ℝ → E) (L : E →L[ℝ] ℝ), X.SolvesOn γ (Icc 0 T) →
      MapsTo γ (Icc 0 T) K → ‖L‖ ≤ 1 →
      ∀ t ∈ Icc 0 T, δ ≤ |L (γ t)| →
        volume {s ∈ Icc 0 T | |L (γ s)| < r} ≤ ENNReal.ofReal ε := by
  by_contra! bad
  obtain ⟨r, -, pos, hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose γ L hγ hmap hL t ht hw large using fun n => bad (r n) (pos n)

  -- Take a convergent subsequence (launch, observation, witness time).
  obtain ⟨⟨y, P, w⟩, ⟨hy, -, hw'⟩, φ, hφ, lim⟩ :=
    (hK.prod ((isCompact_closedBall (0 : E →L[ℝ] ℝ) 1).prod
      (isCompact_Icc (a := 0) (b := T)))).tendsto_subseq
      (x := fun n => (γ n 0, L n, t n)) (fun n =>
        ⟨hmap n (left_mem_Icc.mpr hT), mem_closedBall_zero_iff.mpr (hL n), ht n⟩)

  have arc {s} (hs : s ∈ X.times y) {u} (hu : Tendsto u atTop (𝓝 s))
      (hm : ∀ n, u n ∈ Icc 0 T) :
      Tendsto (fun n => γ (φ n) (u n)) atTop (𝓝 (X.flow s y)) :=
    ((X.continuousAt_flow hs).tendsto.comp (hu.prodMk_nhds lim.fst_nhds)).congr fun n =>
      ((hγ (φ n)).flow ordConnected_Icc (left_mem_Icc.mpr hT) rfl (hm n)).2

  -- The limiting solution exists throughout by continuation.
  have memT : T ∈ X.times y := by
    refine X.mem_times_of_compact (hKD hy) hK hKD ?_
    rw [uIoo_of_le hT]
    exact fun u hu hm => hK.isClosed.mem_of_tendsto
      (arc hm tendsto_const_nhds fun _ => Ioo_subset_Icc_self hu)
      (Eventually.of_forall fun n => hmap _ (Ioo_subset_Icc_self hu))
  have mem := Icc_subset_uIcc.trans (X.uIcc_subset_times memT)
  let f s := P (X.flow s y)
  let g n s := L (φ n) (γ (φ n) s)
  have obs {s} (hs : s ∈ Icc 0 T) {u} (hu : Tendsto u atTop (𝓝 s))
      (hm : ∀ n, u n ∈ Icc 0 T) :
      Tendsto (fun n => g n (u n)) atTop (𝓝 (f s)) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
      (lim.snd_nhds.fst_nhds.prodMk_nhds (arc (mem hs) hu hm))

  -- Analyticity and witness survive.
  have analytic : AnalyticOnNhd ℝ f (Icc 0 T) := fun s hs =>
    (P.analyticAt _).comp ((X.analyticAt_flow ha (mem hs)).comp (f := fun s => (s, y))
      (analyticAt_id.prod analyticAt_const))
  have ne : f w ≠ 0 := abs_pos.mp (hd.trans_le (ge_of_tendsto
    (obs hw' lim.snd_nhds.snd_nhds (fun n => ht (φ n))).abs
    (Eventually.of_forall fun n => hw (φ n))))
  have cont n : ContinuousOn (g n) (Icc 0 T) :=
    (L _).continuous.comp_continuousOn (hγ _).continuousOn
  have small := sublevel analytic hw' ne cont
    (fun _ hs => obs hs tendsto_const_nhds fun _ => hs)
    (hr.comp hφ.tendsto_atTop)
  exact (ENNReal.ofReal_pos.mpr he).not_ge
    (ge_of_tendsto small (Eventually.of_forall fun n => (large (φ n)).le.trans
      (measure_mono fun _ h => ⟨h.1, h.2.le⟩)))

/-! ## Bounded state for Newtonian tails

Instead of positions, keep all pair directions and reciprocal radii.
Together with velocities, they satisfy a polynomial ODE.
-/

variable {d : ℕ}

open scoped FastNormed FastBox

def polar (q : V d) := (‖q‖⁻¹, ‖q‖⁻¹ • q)

def gravity (p : ℝ × V d) := (p.1 ^ 2) • p.2

def rate (p : ℝ × V d) (w : V d) :=
  (-(p.1 ^ 2) * ⟪p.2, w⟫, p.1 • (w - ⟪p.2, w⟫ • p.2))

lemma gravity_polar (q : V d) : gravity (polar q) = grav q := by
  unfold gravity polar grav
  vector

lemma polar_deriv {q : ℝ → V d} {w : V d} {t : ℝ}
    (hq : HasDerivAt q w t) (hne : q t ≠ 0) :
    HasDerivAt (fun s => polar (q s)) (rate (polar (q t)) w) t := by
  have h := norm_ne_zero_iff.mpr hne
  have dn := hq.norm_sq.sqrt (pow_ne_zero _ h)
  simp only [Real.sqrt_sq (norm_nonneg _)] at dn
  have dr := dn.inv h
  refine (dr.prodMk (dr.smul hq)).congr_deriv ?_
  simp only [polar, rate, Pi.inv_apply]
  vector

abbrev State (ι : Type) (d : ℕ) := (ι × ι → ℝ × V d) × Config ι d

def encode (z : Phase ι d) : State ι d :=
  (fun ij => polar (z.1 ij.2 - z.1 ij.1), z.2)

def rhs (m : Mass ι) (x : State ι d) : State ι d :=
  (fun ij => rate (x.1 ij) (x.2 ij.2 - x.2 ij.1),
    fun i => ∑ j, m j • gravity (x.1 (i, j)))

lemma polynomial (m : Mass ι) : ContDiff ℝ ⊤ (rhs (d := d) m) := by
  have hp ij : ContDiff ℝ ⊤ (fun x : State ι d => x.1 ij) :=
    (contDiff_apply _ _ ij).comp contDiff_fst
  have hv i : ContDiff ℝ ⊤ (fun x : State ι d => x.2 i) :=
    (contDiff_apply _ _ i).comp contDiff_snd
  unfold rhs
  refine ContDiff.prodMk (contDiff_pi.mpr (fun ij => ?_)) (contDiff_pi.mpr (fun i => ?_))
  · have hw := (hv ij.2).sub (hv ij.1)
    have hi := (hp ij).snd.inner ℝ hw
    exact (((hp ij).fst.pow 2).neg.mul hi).prodMk
      ((hp ij).fst.smul (hw.sub (hi.smul (hp ij).snd)))
  · exact ContDiff.sum (fun j _ =>
      contDiff_const.fun_smul (((hp (i, j)).fst.pow 2).smul (hp (i, j)).snd))

def field (m : Mass ι) (d : ℕ) : VF (State ι d) where
  dom := univ
  vec := rhs m
  isOpen := isOpen_univ
  contDiff := ((polynomial m).of_le le_top).contDiffOn

variable {m : Mass ι} {x : Phase ι d}

lemma solves :
    (field m d).SolvesOn (fun t => encode ((m.vf d).flow t x)) ((m.vf d).times x) := by
  refine ⟨fun _ _ => mem_univ _, fun t ht => HasDerivAt.hasDerivWithinAt ?_⟩
  change HasDerivAt _ (rhs m _) _
  unfold rhs encode
  simp only [gravity_polar]
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr ?_) (m.hasDerivAt_flow_snd ht)
  rintro ⟨i, j⟩
  by_cases h : j = i
  · subst j
    simp only [sub_self]
    exact (hasDerivAt_const _ _).congr_deriv (by unfold rate; vector)
  · have deriv := m.hasDerivAt_flow_pos ht
    exact polar_deriv ((deriv j).sub (deriv i))
      (sub_ne_zero.mpr (mem_regularConfig.mp (m.flow_ordinary ht) h))

/-! ## Compact containment from a speed bound -/

lemma slope_point {f f' : ℝ → ℝ} {a b} (hd : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (h : a < b) :
    ∃ t ∈ Ioo a b, f' t = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f f' h
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt) (fun t ht => hd t ht.1.le)

lemma falling {f f' : ℝ → ℝ} (hd : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    {c} (hc : c < 0) (h : ∀ᶠ t in atTop, f' t ≤ c) :
    ∀ᶠ t in atTop, f t ≤ -1 := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h.and hd)
  filter_upwards [eventually_gt_atTop a, eventually_ge_atTop ((-1 - f a) / c + a)]
    with b hb hl
  obtain ⟨t, ht, eq⟩ := slope_point (fun u hu => (ha u hu).2) hb
  have h₁ : f b - f a ≤ c * (b - a) :=
    (div_le_iff₀ (sub_pos.mpr hb)).mp (eq ▸ (ha t ht.1.le).1)
  est [h₁, hl, hc]

/-- Virial controls the energy from below if speed stays bounded on a tail. -/
lemma energy (hm : m.Pos) (hx : ∀ᶠ t in atTop, t ∈ (m.vf d).times x) {B : ℝ}
    (h : ∀ᶠ t in atTop, m.K ((m.vf d).flow t x).2 ≤ B) :
    0 ≤ B + m.H x := by
  by_contra! hn
  have hp := falling (hx.mono fun _ => m.hasDerivAt_pairing) hn
    (h.mono fun _ ht => add_le_add ht le_rfl)
  obtain ⟨t, ht⟩ := (falling (hx.mono fun _ => m.hasDerivAt_inertia)
    (c := 2 * -1) (by est)
    (hp.mono fun _ ht => mul_le_mul_of_nonneg_left ht zero_le_two)).exists
  exact (neg_neg_of_pos zero_lt_one).not_ge ((hm.inertia_nonneg _).trans ht)

lemma polar_bound (q : V d) {R : ℝ} (h : 1 ≤ R) (hq : ‖q‖⁻¹ ≤ R) :
    ‖polar q‖ ≤ R := by
  simp only [polar, Prod.norm_def, norm_smul, Real.norm_eq_abs]
  est [h, hq]

lemma compact_box (hm : m.Pos) (d : ℕ) (C : ℝ) :
    ∃ K : Set (State ι d), IsCompact K ∧
    ∀ x, (∀ᶠ t in atTop, t ∈ (m.vf d).times x) → ∀ a,
      (∀ t, a ≤ t → ‖((m.vf d).flow t x).2‖ ≤ C) →
      ∀ t, a ≤ t → encode ((m.vf d).flow t x) ∈ K := by
  -- Energy bound plus positive masses controls each pair potential.
  let B := m.total * C ^ 2 / 2
  obtain ⟨A, hA⟩ := Finite.exists_le (fun ij : ι × ι => 2 * B / (m ij.2 * m ij.1))
  let R := max (max C A) 1
  have hR : 1 ≤ R := le_max_right ..
  refine ⟨_, isCompact_closedBall 0 R, fun x hx a hv t ht => mem_closedBall_zero_iff.mpr ?_⟩
  have hk b (hb : a ≤ b) : m.K ((m.vf d).flow b x).2 ≤ B :=
    div_le_div_of_nonneg_right ((hm.inertia_le _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv b hb) _)
        (hm.weight_nonneg _))) zero_le_two
  let z := (m.vf d).flow t x
  have e : m.K z.2 - m.U z.1 = m.H x := m.H_flow ..
  have he := energy hm hx ((eventually_ge_atTop a).mono hk)
  have hz : m.K z.2 ≤ B := hk t ht
  have hu : m.U z.1 ≤ 2 * B := by est [e, he, hz]
  change ‖encode z‖ ≤ R
  rw [encode, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).mpr ?_)
    ((hv t ht).trans ((le_max_left ..).trans (le_max_left ..)))
  intro ij
  apply polar_bound _ hR
  refine le_trans ?_ ((hA ij).trans ((le_max_right ..).trans (le_max_left ..)))
  rw [le_div_iff₀' (mul_pos (hm _) (hm _)), ← div_eq_mul_inv]
  exact (hm.le_U ..).trans hu

/-! ## Normalized estimates -/

lemma extend_bad (S : Set ℝ) {ε t h : ℝ} (he : 0 ≤ ε) (hh : 1 ≤ h)
    (unit : ∀ b, t ≤ b → volume (Icc b (b + 1) ∩ S) ≤ ENNReal.ofReal (ε / 2)) :
    volume (Icc t (t + h) ∩ S) ≤ ENNReal.ofReal (ε * h) := by
  have cover (n : ℕ) :
      volume (Icc t (t + n) ∩ S) ≤ ENNReal.ofReal (ε / 2 * n) := by
    induction n with
    | zero =>
      refine (measure_mono inter_subset_left).trans ?_
      rw [Nat.cast_zero, add_zero, Icc_self, measure_singleton]
      exact zero_le
    | succ n ih =>
      have hb : t ≤ t + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
      rw [Nat.cast_succ, ← add_assoc,
        ← Icc_union_Icc_eq_Icc hb (le_add_of_nonneg_right zero_le_one),
        union_inter_distrib_right, mul_add, mul_one, ENNReal.ofReal_add (by est [he]) (by est [he])]
      exact (measure_union_le ..).trans (add_le_add ih (unit _ hb))
  exact le_trans
    (measure_mono (inter_subset_inter_left S
      (Icc_subset_Icc le_rfl (add_le_add le_rfl (Nat.le_ceil h)))))
    ((cover _).trans (ENNReal.ofReal_le_ofReal (by
      est [he, hh, Nat.ceil_lt_add_one (zero_le_one.trans hh)])))

/-- A time witness on a block of length C+1. -/
lemma witness {f f' : ℝ → ℝ} {C b : ℝ}
    (hd : ∀ t ≥ b, HasDerivAt f (f' t) t) (hC : 0 < C)
    (disp : ∀ c, b ≤ c → c - b ≤ C * (|f c - f b| + 1)) :
    ∃ s ∈ Icc 0 (C + 1), (1 / C) / (C + 1) ≤ |f' (s + b)| := by
  have hb : b < C + 1 + b := by est [hC]
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := slope_point hd hb
  have hp : 0 < C + 1 := by est [hC]
  refine ⟨t - b, ⟨sub_nonneg.mpr ht.le, sub_le_iff_le_add.mpr ht'.le⟩, ?_⟩
  rw [sub_add_cancel, he, abs_div, add_sub_cancel_right, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by est [disp _ hb.le, hC]) hp.le

open ContinuousLinearMap in
def probe (i : ι) (n : V d) : State ι d →L[ℝ] ℝ :=
  let p : Config ι d →L[ℝ] V d := proj i
  (innerSL ℝ n).comp (p.comp (snd ..))

lemma probe_le (i : ι) {n : V d} (hn : ‖n‖ = 1) : ‖probe i n‖ ≤ 1 := by
  refine (probe i n).opNorm_le_bound zero_le_one (fun x => ?_)
  change |⟪n, x.2 i⟫| ≤ _
  exact (abs_real_inner_le_norm ..).trans
    (mul_le_mul hn.le ((norm_le_pi_norm ..).trans (le_max_right ..))
      (norm_nonneg _) zero_le_one)

variable {C ε : ℝ}

lemma normalized (hm : m.Pos) (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x a, (∀ t ≥ a, t ∈ (m.vf d).times x) →
    ∀ (i : ι) (n : V d), ‖n‖ = 1 →
      (∀ b, a ≤ b → ‖((m.vf d).flow b x).2‖ ≤ C ∧
        ∀ c, b ≤ c → c - b ≤ C *
          (|⟪n, ((m.vf d).flow c x).1 i - ((m.vf d).flow b x).1 i⟫| + 1)) →
      ∀ t h, a ≤ t → 1 ≤ h →
        volume {u ∈ Icc t (t + h) | |⟪n, ((m.vf d).flow u x).2 i⟫| < r} ≤
          ENNReal.ofReal (ε * h) := by
  obtain ⟨K, hK, box⟩ := compact_box hm d C
  obtain ⟨r, hr, bound⟩ := sparse (field m d) (polynomial m).analyticOnNhd
    hK (subset_univ _) (T := C + 1) (by est [hC])
    (half_pos he) (δ := (1 / C) / (C + 1)) (by est [hC])

  refine ⟨r, hr, fun x a hx i n hn tail t h ht hh => ?_⟩
  let q u := ((m.vf d).flow u x).1 i
  let w u := ⟪n, ((m.vf d).flow u x).2 i⟫
  refine extend_bad {u | |w u| < r} he.le hh (fun b hb => ?_)

  -- Observe the velocity on the encoded arc.
  have deriv u (hu : b ≤ u) : HasDerivAt (fun s => ⟪n, q s⟫) (w u) u :=
    (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt u
      (m.hasDerivAt_flow_pos (hx u ((ht.trans hb).trans hu)) i)
  obtain ⟨s, hs, hw⟩ := witness deriv hC (b := b) (fun c hc => by
    rw [← inner_sub_right]
    exact (tail b (ht.trans hb)).2 c hc)
  let γ u := encode ((m.vf d).flow (u + b) x)
  have sol : (field m d).SolvesOn γ (Icc 0 (C + 1)) :=
    solves.shift b fun _ hu => hx _ ((ht.trans hb).trans (le_add_of_nonneg_left hu.1))
  have map : MapsTo γ (Icc 0 (C + 1)) K :=
    fun u hu => box x ((eventually_ge_atTop a).mono hx) a (fun c hc => (tail c hc).1) _
      ((ht.trans hb).trans (le_add_of_nonneg_left hu.1))

  rw [← measure_preimage_add_right volume b]
  refine le_trans (measure_mono ?_) (bound γ (probe i n) sol map (probe_le i hn) s hs hw)
  exact fun u ⟨⟨hl, hu⟩, hsmall⟩ => ⟨⟨by est [hl], by est [hu, hC]⟩, hsmall⟩

/-! ## Returning to physical scales -/

lemma transfer {S T : ℝ → Prop} {ε t h A : ℝ} (hA : 0 < A)
    (hst : ∀ u, S u → T (A * u))
    (bound : volume {u ∈ Icc (A * t) (A * t + A * h) | T u} ≤ ENNReal.ofReal (ε * (A * h))) :
    volume {u ∈ Icc t (t + h) | S u} ≤ ENNReal.ofReal (ε * h) := by
  let f u := A * u
  have maps : MapsTo f (Icc t (t + h)) (Icc (A * t) (A * t + A * h)) := by
    rw [← mul_add]
    exact fun u hu => ⟨mul_le_mul_of_nonneg_left hu.1 hA.le, mul_le_mul_of_nonneg_left hu.2 hA.le⟩
  have hst' : MapsTo f {u | S u} {u | T u} := fun u => hst u
  refine le_trans (measure_mono (maps.inter_inter hst').subset_preimage) ?_
  rw [Real.volume_preimage_mul_left hA.ne', abs_of_pos (inv_pos.mpr hA)]
  refine (mul_le_mul' le_rfl bound).trans ?_
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hA).le,
    mul_left_comm ε, inv_mul_cancel_left₀ hA.ne']

lemma rescale_gap {v u b c : ℝ} (hv : 0 < v)
    (h : v * (c / v ^ 3 - b / v ^ 3) ≤ C * (u + (v ^ 2)⁻¹)) :
    c - b ≤ C * (v ^ 2 * u + 1) := by
  calc
    c - b = v ^ 2 * (v * (c / v ^ 3 - b / v ^ 3)) := by vector [hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by vector [hv]

lemma forward (hm : m.Pos) (d : ℕ) (hC : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ x a, (∀ t ≥ a, t ∈ (m.vf d).times x) →
    ∀ v : ℝ, 0 < v → ∀ (i : ι) (n : V d), ‖n‖ = 1 →
      (∀ b, a ≤ b → ‖((m.vf d).flow b x).2‖ ≤ C * v ∧
        ∀ c, b ≤ c → v * (c - b) ≤ C *
          (|⟪n, ((m.vf d).flow c x).1 i - ((m.vf d).flow b x).1 i⟫| + (v ^ 2)⁻¹)) →
      ∀ t h, a ≤ t → (v ^ 3)⁻¹ ≤ h →
        volume {u ∈ Icc t (t + h) | |⟪n, ((m.vf d).flow u x).2 i⟫| < v / K} ≤
          ENNReal.ofReal (ε * h) := by
  obtain ⟨r, hr, bound⟩ := normalized hm d hC he
  refine ⟨r⁻¹, inv_pos.mpr hr, fun x a hx v hv i n hn tail t h ht hh => ?_⟩
  have hp := pow_pos hv 3
  have hy u (hu : v ^ 3 * a ≤ u) :=
    (m.times_similarity hv (t := u)).mpr (hx _ ((le_div_iff₀' hp).mpr hu))
  refine transfer hp ?_ (bound (similarity v x) (v ^ 3 * a) hy i n hn ?_ _ _
    (mul_le_mul_of_nonneg_left ht hp.le) (by est [hh, hp]))
  · intro u hu
    rw [div_inv_eq_mul] at hu
    rw [m.flow_similarity hv, mul_div_cancel_left₀ _ hp.ne',
      similarity_snd, Pi.smul_apply, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hv)]
    exact (inv_mul_lt_iff₀ hv).mpr hu
  · intro b hb
    obtain ⟨vh, gap⟩ := tail _ ((le_div_iff₀' hp).mpr hb)
    simp only [m.flow_similarity hv, similarity_snd, similarity_fst, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), Pi.smul_apply]
    refine ⟨(inv_mul_le_iff₀ hv).mpr ((mul_comm C v) ▸ vh), fun c hc => ?_⟩
    rw [← smul_sub, inner_smul_right, abs_mul, abs_of_pos (pow_pos hv _)]
    exact rescale_gap hv (gap _ (div_le_div_of_nonneg_right hc hp.le))

end Velocity

/-- Sweep the observation time over an interval of length `h` at least
`v⁻³`. The fraction reading velocity component of magnitude less than
`v / K` is at most `ε`, uniformly for a sufficiently large `K`.
`a` is the tail start, in signed time. -/
public theorem velocity (m : Mass ι) (d : ℕ) (hm : m.Pos) {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : Side) x a, (∀ t ≥ a, s.time t ∈ (m.vf d).times x) →
    ∀ v : ℝ, 0 < v → ∀ (i : ι) (n : V d), ‖n‖ = 1 →
      (∀ b, a ≤ b → ‖((m.vf d).flow (s.time b) x).2‖ ≤ C * v ∧
        ∀ c, b ≤ c → v * (c - b) ≤ C *
          (|⟪n, ((m.vf d).flow (s.time c) x).1 i - ((m.vf d).flow (s.time b) x).1 i⟫| +
            (v ^ 2)⁻¹)) →
      ∀ t h, a ≤ t - h → (v ^ 3)⁻¹ ≤ h →
        volume {u ∈ Icc 0 h | |⟪n, ((m.vf d).flow (s.time t + u) x).2 i⟫| < v / K} ≤
          ENNReal.ofReal (ε * h) := by
  obtain ⟨K, hK, bound⟩ := Velocity.forward hm d hC he
  refine ⟨K, hK, fun s x a hx v hv i n hn tail t h ht hh => ?_⟩
  have hp : 0 ≤ h := (inv_pos.mpr (pow_pos hv _)).le.trans hh
  cases s with
  | future =>
    have b := bound x a hx v hv i n hn tail t h (ht.trans (sub_le_self _ hp)) hh
    rw [← measure_preimage_add_right volume t] at b
    refine le_trans (measure_mono ?_) b
    rintro u ⟨⟨lo, hi⟩, uw⟩
    refine ⟨⟨le_add_of_nonneg_left lo, (add_comm ..).trans_le (add_le_add le_rfl hi)⟩, ?_⟩
    beta_reduce
    rw [add_comm]
    exact uw
  | past =>
    specialize bound (reversePhase x) a (fun _ h => m.times_reversePhase.mpr (hx _ h)) v hv i n hn
    simp only [m.flow_reversePhase, reversePhase_snd, reversePhase_fst, norm_neg, Pi.neg_apply,
      inner_neg_right, abs_neg] at bound
    specialize bound tail (t - h) h ht hh
    have neg (A : Set ℝ) : volume (Neg.neg ⁻¹' A) = volume A := by
      simpa using Real.volume_preimage_mul_left (a := -1) (by est) A
    rw [← measure_preimage_add_right volume t, ← neg] at bound
    refine le_trans (measure_mono ?_) bound
    rintro u ⟨⟨lo, hi⟩, uw⟩
    refine ⟨⟨by est [hi], by est [lo]⟩, ?_⟩
    beta_reduce
    rw [neg_add_rev, neg_neg]
    exact uw

end OAI.MathematicalPhysics.NewtonianGravity.One.Miss
