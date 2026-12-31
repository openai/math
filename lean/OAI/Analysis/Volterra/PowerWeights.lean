module

public import OAI.Analysis.Volterra.Equation
public import Mathlib.Topology.ContinuousMap.Compact
import OAI.Analysis.Volterra.Duhamel
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-! # Volterra estimates with power weights at zero

For Kato's theory (Paper IV, "Openness in the critical velocity space"). Use a
vanishing condition and a scale-invariant norm on `(0,T]`:

`gauge p T u = sup t^p ‖u(t)‖`.

We prove the basic convolution estimate (including vanishing) and a contraction
lemma with this norm. Paths here are unbundled total functions.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

open scoped NormEstimates.FastNormed
open Set _root_.MeasureTheory Filter
open scoped Topology

namespace Volterra

/-! ### Convolution of two powers -/

section

/-- Normalization for exponents `p,q` (right and left, respectively). -/
def beta (p q : ℝ) : ℝ := ∫ r in 0..1, (1 - r) ^ p * r ^ q

variable {p q s t : ℝ}

theorem beta_nonneg (p q : ℝ) : 0 ≤ beta p q :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hr =>
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _) (Real.rpow_nonneg hr.1 _)

theorem intervalIntegrable_beta (hp : -1 < p) (hq : -1 < q) (hst : s ≤ t) :
    IntervalIntegrable (fun r => (t - r) ^ p * (r - s) ^ q) volume s t := by
  rcases hst.eq_or_lt with rfl | h
  · exact IntervalIntegrable.refl
  obtain ⟨m, hm, hm'⟩ := exists_between h
  apply IntervalIntegrable.trans (b := m)
  · apply IntervalIntegrable.continuousOn_mul
    · simpa using
        (intervalIntegral.intervalIntegrable_rpow' hq (a := 0) (b := m - s)).comp_sub_right s
    · rw [uIcc_of_le hm.le]
      apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      exact fun _ hr => .inl (sub_pos.mpr (hr.2.trans_lt hm')).ne'
  · apply IntervalIntegrable.mul_continuousOn
    · simpa using
        (intervalIntegral.intervalIntegrable_rpow' hp (a := t - m) (b := 0)).comp_sub_left t
    · rw [uIcc_of_le hm'.le]
      apply ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
      exact fun _ hr => .inl (sub_pos.mpr (hm.trans_le hr.1)).ne'

theorem integral_beta (p q : ℝ) (hst : s < t) :
    (∫ r in s..t, (t - r) ^ p * (r - s) ^ q) = (t - s) ^ (1 + p + q) * beta p q := by
  have eqn := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun r => (t - r) ^ p * (r - s) ^ q) (t - s) s
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at eqn
  rw [← eqn, ← intervalIntegral.integral_const_mul, beta,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  simp only
  have pos := sub_pos.mpr hst
  rw [show t - ((t - s) * r + s) = (t - s) * (1 - r) by ring, add_sub_cancel_right,
    Real.mul_rpow pos.le (sub_nonneg.mpr hr.2), Real.mul_rpow pos.le hr.1,
    Real.rpow_add pos, Real.rpow_add pos, Real.rpow_one]
  ring

variable {E : Type} [NormedAddCommGroup E] {f : ℝ → E} {M : ℝ}

theorem norm_integral_le_beta [NormedSpace ℝ E] (hp : -1 < p) (hq : -1 < q) (hst : s < t)
    (h : ∀ r ∈ Ioo s t, ‖f r‖ ≤ M * ((t - r) ^ p * (r - s) ^ q)) :
    ‖∫ r in s..t, f r‖ ≤ M * ((t - s) ^ (1 + p + q) * beta p q) := by
  rw [← integral_beta _ _ hst, ← intervalIntegral.integral_const_mul]
  exact norm_integral_le_Ioo hst.le ((intervalIntegrable_beta hp hq hst.le).const_mul M) h

end

/-! ### Vanishing and gauge -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuity, and vanishing in the `p`-weighted norm. -/
structure Vanishes (p T : ℝ) (u : ℝ → E) : Prop where
  cont : ContinuousOn u (Ioc 0 T)
  lim : Tendsto (fun t => t ^ p • u t) (𝓝[Ioc 0 T] 0) (𝓝 0)

variable {p T : ℝ} {u v : ℝ → E}

namespace Vanishes

theorem norm_eq {t p : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖t ^ p • x‖ = t ^ p * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]

theorem lim_iff :
    Tendsto (fun t => t ^ p • u t) (𝓝[Ioc 0 T] 0) (𝓝 0) ↔
      Tendsto (fun t => t ^ p * ‖u t‖) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_congr' (eventually_mem_nhdsWithin.mono fun _ ht => norm_eq ht.1.le _)

theorem congr (h : Vanishes p T u) (eq : EqOn v u (Ioc 0 T)) : Vanishes p T v :=
  ⟨h.cont.congr eq, h.lim.congr' (eventually_mem_nhdsWithin.mono
    fun _ ht => congrArg (_ • ·) (eq ht).symm)⟩

theorem mono (h : Vanishes p T u) {S} (le : S ≤ T) : Vanishes p S u :=
  ⟨h.cont.mono (Ioc_subset_Ioc_right le),
    h.lim.mono_left (nhdsWithin_mono _ (Ioc_subset_Ioc_right le))⟩

theorem zero : Vanishes p T (0 : ℝ → E) :=
  ⟨continuousOn_const, by simp [tendsto_const_nhds]⟩

theorem add (hu : Vanishes p T u) (hv : Vanishes p T v) : Vanishes p T (u + v) :=
  ⟨hu.cont.add hv.cont, by
    simpa only [Pi.add_apply, smul_add, add_zero] using hu.lim.add hv.lim⟩

theorem sub (hu : Vanishes p T u) (hv : Vanishes p T v) : Vanishes p T (u - v) :=
  ⟨hu.cont.sub hv.cont, by
    simpa only [Pi.sub_apply, smul_sub, sub_zero] using hu.lim.sub hv.lim⟩

end Vanishes

theorem weight_lim (hp : 0 < p) : Tendsto (fun t : ℝ => t ^ p) (𝓝 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    (continuousAt_id (x := (0 : ℝ))).rpow_const (.inr hp.le) |>.tendsto

theorem Traj.vanishes (hu : Traj 0 T u) (hp : 0 < p) : Vanishes p T u := by
  obtain ⟨B, hB⟩ := hu.bdd
  exact ⟨hu.cont,
    ((weight_lim hp).mono_left nhdsWithin_le_nhds).zero_smul_isBoundedUnder_le
      ⟨B, eventually_mem_nhdsWithin.mono fun _ ht => hB (Ioc_subset_Icc_self ht)⟩⟩

theorem closed_interval {F : Type*} [TopologicalSpace F] {g : ℝ → F}
    (hg : ContinuousOn g (Ioc 0 T)) (lim : Tendsto g (𝓝[Ioc 0 T] 0) (𝓝 (g 0))) :
    ContinuousOn g (Icc 0 T) := by
  intro t ht
  rw [← Ioc_insert_left (ht.1.trans ht.2), continuousWithinAt_insert]
  rcases ht.1.eq_or_lt with rfl | lt
  · exact lim
  · exact hg t ⟨lt, ht.2⟩

theorem continuousOn_rpow (p T : ℝ) :
    ContinuousOn (fun t => t ^ p) (Ioc 0 T) :=
  continuousOn_id.rpow_const (fun _ ht => .inl ht.1.ne')

namespace Vanishes

theorem ends (hu : Vanishes 0 T u) (hz : u 0 = 0) : ContinuousOn u (Icc 0 T) :=
  closed_interval hu.cont (by simpa [hz] using hu.lim)

/-- The weighted representative on the closed interval. -/
def rep (h : Vanishes p T u) : C(Icc 0 T, E) :=
  ⟨(Icc 0 T).domRestrict (fun t => if t = 0 then 0 else t ^ p • u t),
    continuousOn_iff_continuous_domRestrict.mp (closed_interval
      (((continuousOn_rpow p T).smul h.cont).congr (fun _ ht => ite_eq_right ht.1.ne')) (by
        rw [ite_eq_left rfl]
        exact h.lim.congr' (eventually_mem_nhdsWithin.mono fun _ ht =>
          (ite_eq_right ht.1.ne').symm)))⟩

theorem rep_eq (h : Vanishes p T u) (t : Icc 0 T) :
    h.rep t = if t.val = 0 then 0 else t.val ^ p • u t := rfl

theorem rep_sub (hu : Vanishes p T u) (hv : Vanishes p T v) :
    (hu.sub hv).rep = hu.rep - hv.rep := by
  refine ContinuousMap.ext fun t => ?_
  rw [ContinuousMap.sub_apply, rep_eq, rep_eq, rep_eq]
  split
  · exact (sub_zero _).symm
  · exact smul_sub ..

end Vanishes

open Classical in
/-- Supremum with time weight, on paths satisfying `Vanishes`. -/
def gauge (p T : ℝ) (u : ℝ → E) : ℝ :=
  if h : Vanishes p T u then ‖h.rep‖ else 0

theorem gauge_nonneg (p T : ℝ) (u : ℝ → E) : 0 ≤ gauge p T u := by
  unfold gauge
  split
  · exact norm_nonneg _
  · exact le_rfl

namespace Vanishes

theorem gauge_eq (h : Vanishes p T u) : gauge p T u = ‖h.rep‖ := dite_eq_left h

theorem bound (h : Vanishes p T u) {t} (ht : t ∈ Ioc 0 T) : t ^ p * ‖u t‖ ≤ gauge p T u := by
  have le := h.rep.norm_coe_le_norm (⟨t, ht.1.le, ht.2⟩ : Icc 0 T)
  rwa [rep_eq, ite_eq_right ht.1.ne', norm_eq ht.1.le, ← gauge_eq] at le

theorem le (h : Vanishes p T u) {t} (ht : t ∈ Ioc 0 T) :
    ‖u t‖ ≤ gauge p T u * t ^ (-p) := by
  rw [Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
  exact (le_div_iff₀' (Real.rpow_pos_of_pos ht.1 p)).mpr (h.bound ht)

end Vanishes

theorem gauge_le {C} (hn : 0 ≤ C) (hb : ∀ t ∈ Ioc 0 T, t ^ p * ‖u t‖ ≤ C) :
    gauge p T u ≤ C := by
  unfold gauge
  split
  · rename_i h
    refine (h.rep.norm_le hn).mpr ?_
    rintro ⟨t, ht⟩
    rw [h.rep_eq]
    rcases ht.1.eq_or_lt with rfl | lt
    · simpa
    · rw [ite_eq_right lt.ne', Vanishes.norm_eq ht.1]
      exact hb t ⟨lt, ht.2⟩
  · exact hn

namespace Vanishes

theorem gauge_mono (h : Vanishes p T u) {S} (hS : S ≤ T) :
    gauge p S u ≤ gauge p T u :=
  gauge_le (gauge_nonneg ..) (fun _ ht => h.bound ⟨ht.1, ht.2.trans hS⟩)

theorem gauge_add_of_eq (hu : Vanishes p T u) (hv : Vanishes p T v) {w : ℝ → E}
    (eq : EqOn w (u + v) (Ioc 0 T)) :
    gauge p T w ≤ gauge p T u + gauge p T v := by
  refine gauge_le (add_nonneg (gauge_nonneg ..) (gauge_nonneg ..)) ?_
  intro t ht
  rw [eq ht]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.rpow_nonneg ht.1.le _)).trans
    (by rw [mul_add]; exact add_le_add (hu.bound ht) (hv.bound ht))

theorem gauge_add (hu : Vanishes p T u) (hv : Vanishes p T v) :
    gauge p T (u + v) ≤ gauge p T u + gauge p T v :=
  hu.gauge_add_of_eq hv (fun _ _ => rfl)

theorem gauge_triangle (hu : Vanishes p T u) (hv : Vanishes p T v) :
    gauge p T u ≤ gauge p T (u - v) + gauge p T v :=
  (hu.sub hv).gauge_add_of_eq hv (by rw [sub_add_cancel]; exact fun _ _ => rfl)

theorem gauge_le_of_eq (hu : Vanishes p T u) (e : EqOn u v (Ioc 0 T)) :
    gauge p T v ≤ gauge p T u :=
  gauge_le (gauge_nonneg ..) fun _ ht => by rw [← e ht]; exact hu.bound ht

theorem limit (h : Vanishes p T u) :
    Tendsto (fun t => gauge p t u) (𝓝[Ioc 0 T] 0) (𝓝 0) := by
  refine tendsto_order.mpr
    ⟨fun _ hb => .of_forall fun _ => hb.trans_le (gauge_nonneg ..), ?_⟩
  intro ε hε
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    ((lim_iff.mp h.lim).eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht lt
  refine lt_of_le_of_lt (gauge_le (half_pos hε).le ?_) (half_lt_self hε)
  intro s hs
  have mem : s ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2.trans_lt lt
  exact le_of_lt (hδ ⟨mem, hs.1, hs.2.trans ht.2⟩)

/-- Inclusion for weaker weights. -/
theorem weight (h : Vanishes p T u) {q} (le : p ≤ q) : Vanishes q T u := by
  have c : ContinuousAt (fun x : ℝ => x ^ (q - p)) 0 :=
    continuousAt_id.rpow_const (.inr (sub_nonneg.mpr le))
  refine ⟨h.cont, ?_⟩
  have l := c.continuousWithinAt.tendsto.smul h.lim
  rw [smul_zero] at l
  exact l.congr' (eventually_mem_nhdsWithin.mono fun _ ht => by
    rw [smul_smul, ← Real.rpow_add ht.1, sub_add_cancel])

theorem gauge_weight (h : Vanishes p T u) {q} (le : p ≤ q) (hT : 0 ≤ T) :
    gauge q T u ≤ T ^ (q - p) * gauge p T u := by
  refine gauge_le (mul_nonneg (Real.rpow_nonneg hT _) (gauge_nonneg ..)) fun t ht => ?_
  have eq : t ^ q = t ^ (q - p) * t ^ p := by rw [← Real.rpow_add ht.1, sub_add_cancel]
  rw [eq, mul_assoc]
  exact mul_le_mul_of_nonneg (Real.rpow_le_rpow ht.1.le ht.2 (sub_nonneg.mpr le))
    (h.bound ht) (Real.rpow_nonneg ht.1.le _) (gauge_nonneg ..)

theorem eq (hu : Vanishes p T u) (hv : Vanishes p T v)
    (hz : gauge p T (u - v) ≤ 0) : EqOn u v (Ioc 0 T) := by
  intro t ht
  replace hz := (gauge_nonneg ..).antisymm' hz
  have h := (hu.sub hv).le ht
  rwa [hz, zero_mul, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero] at h

theorem rep_surj (p : ℝ) (hT : 0 ≤ T) (f : C(Icc 0 T, E)) (hf : f ⟨0, le_rfl, hT⟩ = 0) :
    ∃ u, ∃ h : Vanishes p T u, h.rep = f := by
  let g t := f (projIcc 0 T hT t)
  have cg : Continuous g := f.continuous.comp continuous_projIcc
  have gz : g 0 = 0 := by
    rw [show g 0 = f (projIcc 0 T hT 0) by rfl, projIcc_of_mem hT ⟨le_rfl, hT⟩, hf]
  let u t := t ^ (-p) • g t
  have eq {t : ℝ} (ht : 0 < t) : t ^ p • u t = g t := by
    simp only [u, Real.rpow_neg ht.le, smul_inv_smul₀ (Real.rpow_pos_of_pos ht p).ne']
  have h : Vanishes p T u := by
    refine ⟨(continuousOn_rpow _ _).smul cg.continuousOn, ?_⟩
    rw [← gz]
    exact (cg.continuousWithinAt (x := 0)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun _ ht => (eq ht.1).symm)
  refine ⟨u, h, ContinuousMap.ext ?_⟩
  rintro ⟨t, ht⟩
  rw [rep_eq]
  rcases ht.1.eq_or_lt with rfl | lt
  · simpa using hf.symm
  · rw [ite_eq_right lt.ne', eq lt]
    exact congrArg f (projIcc_of_mem hT ht)

end Vanishes

/-- Banach fixed point, for use with the vanishing path space. -/
theorem gauge_fixed [CompleteSpace E] (hT : 0 ≤ T) (F : (ℝ → E) → ℝ → E)
    {A : ℝ} (hA : 0 ≤ A)
    (maps : ∀ u, Vanishes p T u → gauge p T u ≤ A →
      Vanishes p T (F u) ∧ gauge p T (F u) ≤ A)
    (lip : ∀ u v, Vanishes p T u → gauge p T u ≤ A →
      Vanishes p T v → gauge p T v ≤ A →
      gauge p T (F u - F v) ≤ (1 / 2) * gauge p T (u - v)) :
    ∃ u, Vanishes p T u ∧ gauge p T u ≤ A ∧ EqOn u (F u) (Ioc 0 T) := by
  let s := {f : C(Icc 0 T, E) | f ⟨0, le_rfl, hT⟩ = 0 ∧ ‖f‖ ≤ A}
  have : IsClosed s := (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_le continuous_norm continuous_const)
  have : Nonempty s := ⟨⟨0, rfl, by simpa⟩⟩
  -- Transport closed ball map to representatives on the closed interval.
  have surj (f : s) := Vanishes.rep_surj p hT f.val f.prop.1
  choose u hu eq using surj
  have b (f : s) : gauge p T (u f) ≤ A := by
    rw [(hu f).gauge_eq, eq]
    exact f.prop.2
  have hv (f : s) := (maps _ (hu f) (b f)).1
  let G (f : s) : s := ⟨(hv f).rep, by simp [Vanishes.rep_eq],
    by rw [← (hv f).gauge_eq]; exact (maps _ (hu f) (b f)).2⟩
  have contract : ContractingWith ⟨1 / 2, by norm_num⟩ G := by
    refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, .of_dist_le_mul ?_⟩
    intro f g
    have h := lip _ _ (hu f) (b f) (hu g) (b g)
    rw [((hv f).sub (hv g)).gauge_eq, ((hu f).sub (hu g)).gauge_eq,
      (hv f).rep_sub (hv g), (hu f).rep_sub (hu g), eq, eq, ← dist_eq_norm, ← dist_eq_norm] at h
    exact h
  let f := contract.fixedPoint G
  refine ⟨u f, hu f, b f, (hu f).eq (hv f) ?_⟩
  have fix : (hv f).rep = f.val := congrArg Subtype.val contract.fixedPoint_isFixedPt
  rw [((hu f).sub (hv f)).gauge_eq, (hu f).rep_sub (hv f), eq, fix, sub_self, norm_zero]

/-! ### The weighted convolution estimate -/

theorem Vanishes.integrable (h : Vanishes p T u) (hp : p < 1) : IntegrableOn u (Icc 0 T) := by
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact Integrable.mono'
    ((intervalIntegral.intervalIntegrable_rpow' (neg_lt_neg hp)).const_mul _).1
    (h.cont.aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht => h.le ht)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace KernelOn

variable {K : ℝ → ℝ → E →L[ℝ] F} {q C a : ℝ}
variable (h : KernelOn 0 T C q K)
include h

private theorem integrand_le (hu : Vanishes p T u) {t} (ht : t ≤ T)
    (s) (hs : s ∈ Ioo 0 t) :
    ‖K t s (u s)‖ ≤ (C * gauge p T u) * ((t - s) ^ q * (s - 0) ^ (-p)) := by
  rw [sub_zero, mul_mul_mul_comm]
  exact h.le hs.1.le hs.2 ht (hu.le ⟨hs.1, hs.2.le.trans ht⟩)

theorem integrable_power (hp : p < 1) (hu : Vanishes p T u) {t} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => K t s (u s)) volume 0 t :=
  h.integrable_of_bound (hu.integrable hp).aestronglyMeasurable ht
    ((intervalIntegrable_beta h.order (neg_lt_neg hp) ht.1).const_mul _)
    (h.integrand_le hu ht.2)

theorem estimate (hp : p < 1) (ha : a = p - q - 1) (hu : Vanishes p T u)
    {t} (ht : t ∈ Ioc 0 T) :
    t ^ a * ‖duhamel 0 K u t‖ ≤ C * beta q (-p) * gauge p T u := by
  have le := norm_integral_le_beta h.order (neg_lt_neg hp) ht.1 (h.integrand_le hu ht.2)
  apply (mul_le_mul_of_nonneg_left le (Real.rpow_nonneg ht.1.le a)).trans
  rw [sub_zero, mul_left_comm, ← mul_assoc (t ^ a), ← Real.rpow_add ht.1,
    show a + (1 + q + -p) = 0 by rw [ha]; ring,
    Real.rpow_zero, one_mul, mul_right_comm]

theorem vanishes (hp : p < 1) (ha : a = p - q - 1) (hu : Vanishes p T u) :
    Vanishes a T (duhamel 0 K u) := by
  constructor
  · intro t ht
    obtain ⟨z, hz, hzt⟩ := exists_between ht.1
    obtain ⟨_, hB⟩ := (Traj.of_continuousOn
      (hu.cont.mono (Icc_subset_Ioc_left hz))).bdd
    exact (h.duhamel_continuousWithinAt (hu.integrable hp) (fun _ => h.integrable_power hp hu)
      hB hz.le hzt ht.2).mono Ioc_subset_Icc_self
  · refine squeeze_zero_norm' (a := fun t => C * beta q (-p) * gauge p t u)
      (eventually_mem_nhdsWithin.mono fun _ ht => ?_) ?_
    · rw [Vanishes.norm_eq ht.1.le]
      exact (h.mono le_rfl ht.2).estimate hp ha (hu.mono ht.2) ⟨ht.1, le_rfl⟩
    · simpa using hu.limit.const_mul (C * beta q (-p))

theorem gauge_difference (hp : p < 1) (ha : a = p - q - 1)
    (hu : Vanishes p T u) (hv : Vanishes p T v) :
    gauge a T (duhamel 0 K u - duhamel 0 K v) ≤
      C * beta q (-p) * gauge p T (u - v) := by
  refine gauge_le (mul_nonneg (mul_nonneg h.nonneg (beta_nonneg ..)) (gauge_nonneg ..)) ?_
  intro t ht
  have ht' := Ioc_subset_Icc_self ht
  have eq : duhamel 0 K u t - duhamel 0 K v t = duhamel 0 K (u - v) t := by
    unfold duhamel
    rw [← intervalIntegral.integral_sub (h.integrable_power hp hu ht') (h.integrable_power hp hv ht')]
    simp only [Pi.sub_apply, map_sub]
  rw [Pi.sub_apply, eq]
  exact h.estimate hp ha (hu.sub hv) ht

end KernelOn

/-! ### Quadratic nonlinearities -/

namespace Vanishes

variable (B : E →L[ℝ] E →L[ℝ] F)

private lemma square_eq {t : ℝ} (ht : 0 < t) (x : E) :
    t ^ (p + p) • B x x = B (t ^ p • x) (t ^ p • x) := by
  rw [Real.rpow_add ht, map_smul, map_smul, smul_apply, smul_smul]

theorem square (hu : Vanishes p T u) : Vanishes (p + p) T (fun t => B (u t) (u t)) := by
  have c : Continuous (fun x => B x x) := B.continuous.clm_apply continuous_id
  refine ⟨c.comp_continuousOn hu.cont, ?_⟩
  have h := (c.tendsto _).comp hu.lim
  rw [map_zero] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (square_eq B ht.1 _).symm)

theorem gauge_square (hu : Vanishes p T u) (hv : Vanishes p T v)
    {A} (bu : gauge p T u ≤ A) (bv : gauge p T v ≤ A) :
    gauge (p + p) T ((fun t => B (u t) (u t)) - (fun t => B (v t) (v t))) ≤
      ‖B‖ * (2 * A) * gauge p T (u - v) := by
  have h := quadraticBall 0 T B ((gauge_nonneg ..).trans bu)
  refine gauge_le (mul_nonneg h.nonneg (gauge_nonneg ..)) ?_
  intro t ht
  rw [← norm_eq ht.1.le, Pi.sub_apply, smul_sub, square_eq B ht.1, square_eq B ht.1]
  apply (h.lip (Ioc_subset_Icc_self ht) _ _).trans
  · rw [← smul_sub, norm_eq ht.1.le]
    exact mul_le_mul_of_nonneg_left ((hu.sub hv).bound ht) h.nonneg
  · exact (norm_eq ht.1.le _).trans_le ((hu.bound ht).trans bu)
  · exact (norm_eq ht.1.le _).trans_le ((hv.bound ht).trans bv)

end Vanishes

structure QuadraticBound (p a : ℝ) (N : (ℝ → E) → ℝ → F) (C T : ℝ) : Prop where
  vanishes {u : ℝ → E} : Vanishes p T u → Vanishes a T (N u)
  zero : N 0 = 0
  lip {u v : ℝ → E} : Vanishes p T u → Vanishes p T v →
    {A : ℝ} → gauge p T u ≤ A → gauge p T v ≤ A →
    gauge a T (N u - N v) ≤ C * A * gauge p T (u - v)

theorem quadratic {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℝ → ℝ → F →L[ℝ] G} {q C a}
    (h : ∀ T, KernelOn 0 T C q K) (B : E →L[ℝ] E →L[ℝ] F)
    (hp : p + p < 1) (ha : a = (p + p) - q - 1) :
    ∃ D > 0, ∀ T, QuadraticBound p a (fun u => duhamel 0 K (fun t => B (u t) (u t))) D T := by
  let c := C * beta q (-(p + p))
  refine ⟨max 1 (c * ‖B‖ * 2), lt_max_of_lt_left zero_lt_one, fun T =>
    ⟨fun hu => (h T).vanishes hp ha (hu.square B), ?_, ?_⟩⟩
  · funext t
    simp [duhamel]
  intro u v hu hv A bu bv
  refine ((h T).gauge_difference hp ha (hu.square B) (hv.square B)).trans
    ((mul_le_mul_of_nonneg_left (hu.gauge_square B hv bu bv)
      (mul_nonneg (h T).nonneg (beta_nonneg ..))).trans ?_)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) ((gauge_nonneg ..).trans bu)) (gauge_nonneg ..)

namespace QuadraticBound

/-- Subcritical gain by relaxing the output weight. -/
theorem relax {N : (ℝ → E) → ℝ → F} {C a b}
    (h : QuadraticBound p a N C T) (le : a ≤ b) (hT : 0 ≤ T) :
    QuadraticBound p b N (T ^ (b - a) * C) T where
  vanishes hu := (h.vanishes hu).weight le
  zero := h.zero
  lip hu hv _ bu bv := by
    refine (((h.vanishes hu).sub (h.vanishes hv)).gauge_weight le hT).trans ?_
    rw [mul_assoc _ C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.lip hu hv bu bv) (Real.rpow_nonneg hT _)

theorem bound {N : (ℝ → E) → ℝ → F} {C A a} (h : QuadraticBound p a N C T)
    (hu : Vanishes p T u) (bu : gauge p T u ≤ A) :
    gauge a T (N u) ≤ C * A * gauge p T u := by
  have hn := (gauge_nonneg ..).trans bu
  have le := h.lip hu .zero bu (gauge_le hn (fun _ _ => by simpa))
  rwa [h.zero, sub_zero, sub_zero] at le

variable {N : (ℝ → E) → ℝ → E} {C A : ℝ} (h : QuadraticBound p p N C T)
include h

theorem contract (ha : C * A ≤ 1 / 2)
    (hu : Vanishes p T u) (hv : Vanishes p T v)
    (bu : gauge p T u ≤ A) (bv : gauge p T v ≤ A) :
    gauge p T (N u - N v) ≤ (1 / 2) * gauge p T (u - v) :=
  (h.lip hu hv bu bv).trans (mul_le_mul_of_nonneg_right ha (gauge_nonneg ..))

theorem compare (ha : C * A ≤ 1 / 2) {f g} (hfg : Vanishes p T (f - g))
    (hu : Vanishes p T u) (hv : Vanishes p T v)
    (bu : gauge p T u ≤ A) (bv : gauge p T v ≤ A)
    (eu : EqOn u (f + N u) (Ioc 0 T)) (ev : EqOn v (g + N v) (Ioc 0 T)) :
    gauge p T (u - v) ≤ 2 * gauge p T (f - g) := by
  have eq : EqOn (u - v) ((f - g) + (N u - N v)) (Ioc 0 T) := by
    intro t ht
    rw [Pi.sub_apply, eu ht, ev ht]
    exact add_sub_add_comm ..
  have le := hfg.gauge_add_of_eq ((h.vanishes hu).sub (h.vanishes hv)) eq
  linarith only [le, h.contract ha hu hv bu bv]

theorem exists_solution [CompleteSpace E] (ha : C * A ≤ 1 / 2) (hT : 0 ≤ T)
    {f} (hf : Vanishes p T f) (bf : gauge p T f ≤ A / 2) :
    ∃ u, Vanishes p T u ∧ gauge p T u ≤ A ∧ EqOn u (f + N u) (Ioc 0 T) := by
  have nonneg : 0 ≤ A := by linarith only [bf, gauge_nonneg p T f]
  refine gauge_fixed hT (fun u => f + N u) nonneg ?_ ?_
  · intro u hu bu
    refine ⟨hf.add (h.vanishes hu), (hf.gauge_add (h.vanishes hu)).trans ?_⟩
    linarith only [bf, h.bound hu bu, mul_le_mul_of_nonneg_right ha (gauge_nonneg p T u), bu]
  · intro u v hu bu hv bv
    rw [add_sub_add_left_eq_sub]
    exact h.contract ha hu hv bu bv

end QuadraticBound
end Volterra

end

end OAI.Analysis
