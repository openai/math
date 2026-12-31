module
public import OAI.NumberTheory.Langlands.BT.AptAPI
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness
public import OAI.NumberTheory.Langlands.CAT0Ray
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Snipping a BT ray

Coupons in Gauss construction of P5 §Specialization of section lattices.
Instead of constructing generic objects in a further local system,
work directly with a ray in a tight ultralimit of BT spaces. Its
threshold coupons in each window are compatible through layers; this
suffices for generic subobjects in the display geometry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter Topology MeasureTheory BT

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

/-- Preserve out-of-window assignment by clipping; in physical units. -/
def see (o : X) (h : ℝ) (x : X) : X := x ⊓ shift o h ⊔ o

variable {o : X} {h : ℝ}

lemma see_mono (o : X) (h : ℝ) : Monotone (see o h) :=
  fun _ _ h => sup_le_sup_right (inf_le_inf h le_rfl) _

lemma le_see (o : X) (h : ℝ) (x : X) : o ≤ see o h x := le_sup_right

lemma see_le (o : X) (hh : 0 ≤ h) (x : X) : see o h x ≤ shift o h :=
  sup_le inf_le_right (by simpa using shift_mono (le_refl o) hh)

lemma see_eq {x : X} (hl : o ≤ x) (hr : x ≤ shift o h) : see o h x = x := by
  rw [see, inf_eq_left.mpr hr, sup_eq_left.mpr hl]

lemma see_see {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hfits : b + v ≤ h)
    (x : X) : see o v (shift (see o h x) (-b)) = see o v (shift x (-b)) := by
  have h₁ : shift o (-b) ≤ o := by simpa using shift_mono (le_refl o) (neg_nonpos.mpr hb)
  have h₂ : shift o (-b) ≤ shift o v :=
    shift_mono le_rfl ((neg_nonpos.mpr hb).trans hv)
  have h₃ : shift o v ≤ shift o (h + -b) := shift_mono le_rfl (by linarith)
  rw [see, see, see, shift_sup, shift_inf, shift_shift,
    sup_comm _ (shift o _), sup_inf_assoc_of_le _ h₂, inf_assoc,
    inf_eq_right.mpr h₃, sup_comm (shift o _), sup_assoc, sup_eq_right.mpr h₁]

/-- Looking into ray endpoint at duration s. -/
def peep (o : X) (q : ℝ → X) (k h a s : ℝ) : X :=
  see o h (shift (q s) (a - k*s))

/-- A saturated coupon of probability (or rate) p. -/
structure Snip (o : X) (p : ℝ) (c : ℝ → X) : Prop where
  lo {h : ℝ} : 0 ≤ h → o ≤ c h
  hi {h : ℝ} : 0 ≤ h → c h ≤ shift o h
  count {h : ℝ} : 0 ≤ h → rk (c h) = rk o + h*p
  layer {h b v : ℝ} : 0 ≤ b → 0 ≤ v → b + v ≤ h →
    see o v (shift (c h) (-b)) = c v

/-- A coupon from ray q at velocity k. -/
structure Shears (o : X) (q : ℝ → X) (k p : ℝ) (c : ℝ → X) : Prop extends Snip o p c where
  below {h s : ℝ} : 0 ≤ h → 0 < s → peep o q k h 0 s ≤ c h
  above {h s : ℝ} : 0 ≤ h → 0 < s → c h ≤ peep o q k h h s

/-- Canonical coupon from ray at velocity k. -/
def snip (o : X) (q : ℝ → X) (k h : ℝ) : X :=
  letI : Nonempty X := ⟨o⟩
  Classical.epsilon (IsLUB (peep o q k h 0 '' Set.Ioi 0))

variable [MetricSpace X]

/-- Velocity law of a ray. -/
structure Spear (o : X) (q : ℝ → X) (P : Measure ℝ) : Prop where
  zero : q 0 = o
  ray : IsGeoRay q
  law {s} : 0 < s → displacement o (q s) = P.map (fun r => s*r)

namespace Spear

variable [BTMetric X] [Flat X] {q : ℝ → X} {P : Measure ℝ}

private lemma peep_eq (S : Spear o q P) (k h a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    peep o q k h a s = apt o (q t)
      ((((0 : Ramp).mix .id (s/t)).add (a-k*s)) ⊓ Ramp.const h ⊔ 0) := by
  have := BT.cat X
  rw [apt_sup, apt_inf, apt_add, apt_const, apt_zero, ← interp_eq_apt,
    ← S.zero, S.ray.interp_zero hs hst]
  rfl

lemma sandwich (S : Spear o q P) (k : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    peep o q k h 0 s ≤ peep o q k h h t := by
  let u := s + t
  have hsu : s ≤ u := le_add_of_nonneg_right ht
  have htu : t ≤ u := le_add_of_nonneg_left hs
  have hu := hs.trans hsu
  rw [S.peep_eq _ _ _ hs hsu, S.peep_eq _ _ _ ht htu]
  apply monotone_apt
  rw [Ramp.le_def]
  intro x
  simp only [Ramp.sup_apply, Ramp.inf_apply, Ramp.add_apply,
    Ramp.mix_apply _ _ (div_nonneg hs hu) (div_le_one_of_le₀ hsu hu),
    Ramp.mix_apply _ _ (div_nonneg ht hu) (div_le_one_of_le₀ htu hu),
    Ramp.zero_apply, Ramp.id_apply, mul_zero, zero_add, Ramp.const_apply]
  rcases le_total (x/u) k with hx|hx
  · refine max_le ((min_le_left ..).trans (le_trans ?_ (le_max_right ..))) (le_max_right ..)
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [mul_le_mul_of_nonneg_right hx hs]
  · refine max_le_max (le_trans (min_le_right ..) (le_min ?_ le_rfl)) le_rfl
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [mul_le_mul_of_nonneg_right hx ht]

lemma isLUB_snip [CompleteSpace X] (S : Spear o q P) (k h : ℝ) :
    IsLUB (peep o q k h 0 '' Set.Ioi 0) (snip o q k h) := by
  have := BTMetric.rankCC X
  apply Classical.epsilon_spec
  apply Ranked.exists_isLUB _ (Set.nonempty_Ioi.image _)
  refine ⟨peep o q k h h 0, ?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact S.sandwich k (le_of_lt hs) le_rfl

lemma rk_peep (S : Spear o q P) (k h a : ℝ) {s : ℝ} (hs : 0 < s) :
    rk (peep o q k h a s) = rk o + ∫ x, max (min (s*(x-k)+a) h) 0 ∂P := by
  rw [S.peep_eq _ _ _ hs.le le_rfl, rk_apt, S.law hs, integral_map
    (by fun_prop) ((Ramp.continuous _).aestronglyMeasurable), div_self hs.ne']
  congr 2
  ext x
  simp only [Ramp.sup_apply, Ramp.inf_apply, Ramp.add_apply,
    Ramp.mix_apply _ _ zero_le_one le_rfl, Ramp.zero_apply, Ramp.id_apply,
    mul_zero, zero_add, Ramp.const_apply, one_mul]
  rw [show s * x + (a - k*s) = s*(x-k)+a by ring]

variable [IsFiniteMeasure P] {k : ℝ}

lemma peep_count (S : Spear o q P) (hk : P {k} = 0) (hh : 0 ≤ h) (a : ℝ) :
    Tendsto (fun s => rk (peep o q k h a s)) atTop
      (𝓝 (rk o + h * P.real (Set.Ioi k))) := by
  have ae : ∀ᵐ x ∂P, x ≠ k := by rw [ae_iff]; simpa
  let f (s x : ℝ) := max (min (s*(x-k)+a) h) 0
  have ht : Tendsto (fun s => ∫ x, f s x ∂P) atTop (𝓝 (h * P.real (Set.Ioi k))) := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => h)
    · exact .of_forall fun _ => (by unfold f; fun_prop)
    · refine .of_forall fun _ => .of_forall fun _ => ?_
      unfold f
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
      exact max_le (min_le_right ..) hh
    · exact integrable_const _
    · filter_upwards [ae] with x hx
      rcases lt_or_gt_of_ne hx with l|l
      · rw [Set.indicator_of_notMem (by simpa using l.le)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (a/(k-x))] with s hs
        exact (max_eq_right ((min_le_left ..).trans (by
          linarith [(div_le_iff₀ (by linarith)).mp hs]))).symm
      · rw [Set.indicator_of_mem (by simpa)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ((h-a)/(x-k))] with s hs
        unfold f
        rw [min_eq_right (by linarith [(div_le_iff₀ (by linarith)).mp hs]), max_eq_left hh]
  refine (ht.const_add (rk o)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (S.rk_peep _ _ _ hs).symm

variable [CompleteSpace X]

omit [IsFiniteMeasure P] in
lemma lower (S : Spear o q P) {s : ℝ} (hs : 0 < s) :
    peep o q k h 0 s ≤ snip o q k h :=
  (S.isLUB_snip _ _).1 ⟨s,hs,rfl⟩

omit [IsFiniteMeasure P] in
lemma upper (S : Spear o q P) {s : ℝ} (hs : 0 < s) :
    snip o q k h ≤ peep o q k h h s := by
  apply (S.isLUB_snip _ _).2
  rintro _ ⟨t,ht,rfl⟩
  exact S.sandwich k (le_of_lt ht) hs.le

omit [IsFiniteMeasure P] in
lemma snip_mem (S : Spear o q P) (hh : 0 ≤ h) :
    snip o q k h ∈ Set.Icc o (shift o h) :=
  ⟨(le_see ..).trans (S.lower zero_lt_one), (S.upper zero_lt_one).trans (see_le _ hh _)⟩

lemma rk_snip (S : Spear o q P) (hk : P {k} = 0) (hh : 0 ≤ h) :
    rk (snip o q k h) = rk o + h * P.real (Set.Ioi k) := by
  apply le_antisymm
  · apply ge_of_tendsto (S.peep_count hk hh h)
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact rk_mono (S.upper hs)
  · apply le_of_tendsto (S.peep_count hk hh 0)
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact rk_mono (S.lower hs)

lemma tendsto_snip (S : Spear o q P) (hk : P {k} = 0) (hh : 0 ≤ h) {a : ℝ} (ha : a ≤ 0) :
    Tendsto (peep o q k h a) atTop (𝓝 (snip o q k h)) := by
  rw [tendsto_iff_dist_tendsto_zero, BTMetric.tendsto_dist_iff_of_mem_Icc _
    (.of_forall fun _ => S.snip_mem hh)]
  · have H := (S.peep_count hk hh a).const_sub (rk (snip o q k h))
    rw [← S.rk_snip hk hh, sub_self] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    refine (rdist_of_le (le_trans ?_ (S.lower hs))).symm
    exact see_mono _ _ (shift_mono le_rfl (by linarith))
  · exact .of_forall fun _ => ⟨le_see .., see_le _ hh _⟩

theorem shears (S : Spear o q P) (hk : P {k} = 0) :
    Shears o q k (P.real (Set.Ioi k)) (snip o q k) where
  lo hh := (S.snip_mem hh).1
  hi hh := (S.snip_mem hh).2
  count := S.rk_snip hk
  below _ := S.lower
  above _ := S.upper
  layer {h b v} hb hv fits := by
    have := BTMetric.topologicalLattice X
    have cf : Continuous fun x => see o v (shift x (-b)) :=
      ((BTMetric.continuous_shift.comp (continuous_id.prodMk continuous_const)).inf
        continuous_const).sup continuous_const
    refine tendsto_nhds_unique
      ((cf.tendsto _).comp (S.tendsto_snip hk (by linarith) le_rfl))
      ((S.tendsto_snip hk hv (neg_nonpos.mpr hb)).congr ?_)
    intro s
    rw [Function.comp_apply, peep, peep, see_see hb hv fits, shift_shift,
      show 0 - k*s + -b = -b - k*s by ring]

end Spear

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
