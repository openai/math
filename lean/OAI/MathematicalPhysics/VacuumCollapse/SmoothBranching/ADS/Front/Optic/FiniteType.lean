module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Azimuth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Incidence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastFrontOpticPartition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Finite type estimates at an early caustic

This file handles the small-scale measure argument of
ADS, on a momentum annulus in three dimensions,
in terms of profiles at a nonzero return. We apply it to
incidence of rays with tubes, and finish the full incidence
contract (including the larger-scale argument).

* `FiniteType.Arrival.volume_le`: given time-indexed sets
  respecting the model diameter constraint, the volume of
  their union in momentum space is small. Uses shear to control
  the sublevel set of simultaneous smallness of curvature in
  all directions, then a one-sided Taylor test elsewhere.
* `Crossing.large_bound`, `Crossing.small_bound`: area bounds
  on the launch label sphere. The former by ray separation,
  the latter by passing to the model using `caustic`.
* `Crossing.makeIncidence`: incidence contract.

For this calculation `B` will be a large root of the inverse
relative tube width, so we can always use integer powers.
We use two main packing arguments, both implemented by
translating copies of a set in one direction; we can work
with open sets by using slack in the incidence tolerances.
There is no measurability assumption on the tube path.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter Ultra WGeo MeasureTheory
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed
open WGeo.Ray (FlowTheory height EarlyMark)

/-! ## Polar budgets

These elementary budgets are also useful later for symbols.
-/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Stamp.sum {k : ℕ} {ι : Type*} [Fintype ι] {f : ι → E → F}
    {x : E} {C : ℝ} (h : ∀ i, Stamp k (f i) x C) :
    Stamp k (fun y => ∑ i, f i y) x (Fintype.card ι * C) := by
  refine ⟨ContDiffAt.sum (fun i _ => (h i).cd), ?_⟩
  rw [show (fun y => ∑ i, f i y) = ∑ i, f i from funext fun _ => (Finset.sum_apply ..).symm]
  refine (jnorm_sum (fun i _ => (h i).finite)).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).bound)

lemma Stamp.mul {k : ℕ} {f g : E → ℝ} {x : E} {C D : ℝ}
    (h : Stamp k f x C) (h' : Stamp k g x D) :
    Stamp k (fun y => f y * g y) x (2 ^ k * C * D) :=
  h.smul h'

lemma Stamp.pds {k m : ℕ} {f : V 3 → F} {x : V 3} {C : ℝ}
    (h : Stamp m f x C) (l : List (Fin 3)) (hle : k + l.length ≤ m) :
    Stamp k (pds l f) x C := by
  have lo := h.lower hle
  refine ⟨h.cd.pds l (show (↑(⊤ + (l.length : ℕ∞) : ℕ∞) : ℕ∞ω) ≤ ∞
    from WithTop.coe_le_coe.mpr le_top), (jnorm_pds ?_).trans lo.bound⟩
  simpa only [Nat.cast_add] using lo.finite

lemma Stamp.hess {k : ℕ} {f : V 3 → F} {x : V 3} {C : ℝ}
    (h : Stamp K f x C) (i j : Fin 3) (hle : k + 2 ≤ K) :
    Stamp k (pd i (pd j f)) x C :=
  h.pds [i, j] hle

lemma compact_stamp [Request] [Design] [Scene] [Sparse] {f : E → F}
    {s : Set E} (hs : IsCompact s) (hf : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    Ev (∀ x ∈ s, Stamp K f x height) := by
  have hc : ContinuousOn (jnorm K f) s := fun x hx =>
    ((hf x hx).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C, hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  filter_upwards [height_huge C] with _ h x hx
  exact ⟨hf x hx, (hC (mem_image_of_mem _ hx)).trans h⟩

end

section

variable [Request] [Design]

class IrisBudget [Moment] : Prop where
  sphere (p : V 3) (hp : rad p = 1) :
    Stamp K (fun x => (rad x, dir x, Real.sqrt (rad x))) p height

lemma ev_irisBudget [Scene] [Sparse] : Ev IrisBudget := by
  have hc (x : V 3) (hx : rad x = 1) :
      ContDiffAt ℝ ∞ (fun y => (rad y, dir y, Real.sqrt (rad y))) x :=
    let hv := nonzero_of_unit hx
    (contDiffAt_rad hv).prodMk ((contDiffAt_dir hv).prodMk
      ((contDiffAt_rad hv).sqrt (rad_eq_zero.not.mpr hv)))
  filter_upwards [compact_stamp (isCompact_rad_eq _) hc] with _ h
  exact ⟨h⟩

open Years

variable [Moment] [Tempo] [Bright] [IrisBudget]

lemma polar_stamp (p : V 3) (hp : rad p ∈ Icc (height ^ 8)⁻¹ (height ^ 8)) :
    Stamp K (fun x => (rad x, dir x, Real.sqrt (rad x))) p (bill 1) := by
  have hr : 0 < rad p := by toll [hp.1]
  have hu := inv_pos.mpr hr
  let L := (rad p)⁻¹ • ContinuousLinearMap.id ℝ (V 3)
  have hL : ‖L‖ ≤ (rad p)⁻¹ := by
    unfold L
    rw [norm_smul, Real.norm_of_nonneg hu.le]
    exact mul_le_of_le_one_right hu.le ContinuousLinearMap.norm_id_le
  have h := Stamp.pre (y := p) L (IrisBudget.sphere _ (rad_dir (rad_pos_iff.mp hr)))
  refine (((h.fst.scale (rad p)).prod (h.snd.fst.prod (h.snd.snd.scale (Real.sqrt (rad p))))).mono
    (D := bill 1) ?_).congr ?_
  · rw [abs_of_pos hr, abs_of_nonneg (Real.sqrt_nonneg _)]
    toll [hL, hp.1, hp.2]
  · refine Eventually.of_forall fun y => ?_
    change (_, _, _) = (rad p * rad (L y), dir (L y), Real.sqrt (rad p) * Real.sqrt (rad (L y)))
    have he : L y = (rad p)⁻¹ • y := rfl
    rw [← Real.sqrt_mul hr.le, he, dir_smul hu, rad_smul, abs_of_pos hu,
      mul_inv_cancel_left₀ hr.ne']

end

namespace FiniteType

/-! ## Hessian tests -/

def axis (i : Fin 3) : V 3 := Pi.single i 1
def ray (i j : Fin 3) := axis i + axis j

lemma norm_axis (i : Fin 3) : ‖axis i‖ = 1 := (Pi.norm_single _).trans (norm_one)

lemma norm_ray (i j : Fin 3) : ‖ray i j‖ ≤ 2 :=
  (norm_add_le ..).trans (by rw [norm_axis, norm_axis, one_add_one_eq_two])

-- The axis sums span for testing curvature

def test (f : V 3 → ℝ) (v p : V 3) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p v v

section

variable {f : V 3 → ℝ} {p : V 3}

lemma test_cont (hf : ContDiffAt ℝ 2 f p) (v : V 3) :
    ContinuousAt (test f v) p :=
  (((hf.fderiv_right (show 1+1 ≤ 2 from le_refl (2:ℕ∞ω))).continuousAt_fderiv
    one_ne_zero).clm_apply continuousAt_const).clm_apply continuousAt_const

lemma test_val (hf : ContDiffAt ℝ 2 f p) (i j : Fin 3) :
    test f (ray i j) p =
      pd i (pd i f) p + pd j (pd j f) p + 2 * pd i (pd j f) p := by
  rw [two_mul, pd_pd_eq hf, pd_pd_eq hf, test, ray, axis, axis]
  nth_rw 2 [pd_comm hf i j]
  rw [pd_pd_eq hf, pd_pd_eq hf, map_add, map_add]
  simp only [add_apply]
  abel

lemma entry_le (hf : ContDiffAt ℝ 2 f p) {C : ℝ}
    (h : ∀ i j, |test f (ray i j) p| ≤ C) (i j : Fin 3) :
    |pd i (pd j f) p| ≤ C := by
  simp only [test_val hf, abs_le] at h
  exact abs_le.mpr
    ⟨by rarith [(h i j).1, (h i i).2, (h j j).2, (h i j).2],
      by rarith [(h i j).2, (h i i).1, (h j j).1, (h i j).1]⟩

lemma rad_hess (hp : p ≠ 0) (i j : Fin 3) :
    rad p * pd i (pd j rad) p = axis i j - dir p i * dir p j := by
  have h : pd j rad =ᶠ[𝓝 p] fun y => dir y j := (eventually_ne_nhds hp).mono fun y hy => by
    rw [pd, fderiv_rad hy, dotProduct_single, mul_one]
  rw [h.pd_eq, pd_apply (differentiableAt_dir hp), pd, fderiv_dir hp,
    dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (rad_pos_iff.mpr hp).ne']
  rfl

lemma rad_trace (hp : p ≠ 0) :
    rad p * (∑ i, pd i (pd i rad) p) = 2 := by
  rw [Finset.mul_sum]
  simp only [rad_hess hp, axis, Pi.single_eq_same, Finset.sum_sub_distrib]
  rw [← dotProduct, rad_eq_one.mp (rad_dir hp)]
  norm_num

lemma rad_hess_le (hp : p ≠ 0) (i j : Fin 3) : |rad p * pd i (pd j rad) p| ≤ 2 := by
  have ha : |axis i j| ≤ 1 := (norm_le_pi_norm _ _).trans (norm_axis i).le
  have hd k : |dir p k| ≤ 1 :=
    (norm_le_pi_norm _ _).trans ((norm_le_rad _).trans (rad_dir hp).le)
  rw [rad_hess hp]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  toll [ha, hd i, hd j]

end

section

open Years
variable [Request] [Design] [Scene] [Pace] [UIdx] [Bright] [Yard]

-- Shear of the reverse momentum map

def shear (j : ℤ) := Ray.shear (bend j 0)

omit [Pace] [Bright] in
lemma shear_def (j : ℤ) (i k : Fin 3) (p : V 3) :
    shear j i k p =
      pd i (pd k (swell j)) p - (∑ a, pd a (pd a (swell j)) p) / 2 *
      (rad p * pd i (pd k rad) p) := rfl

variable [Sunny] [FlowTheory] {j : ℤ} {p : V 3}

lemma shear_identity (hj : EarlyMark j) (hp : p ≠ 0) (r : ℝ) (i k : Fin 3) :
    shear j i k p =
      (∑ a, pd a (pd a (front j r)) p) / 2 * (rad p * pd i (pd k rad) p)
      - pd i (pd k (front j r)) p := by
  have e a b :
      pd a (pd b (front j r)) p = r * pd a (pd b rad) p - pd a (pd b (swell j)) p := by
    change pds [a, b] ((fun y => r * rad y) - swell j) p = _
    rw [pds_sub (contDiffAt_const.mul (contDiffAt_rad hp))
      ((swell_smooth hj hp).of_le (WithTop.coe_le_coe.mpr le_top)), pds_const_mul]
    rfl
  simp only [shear_def, e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rarith [rad_trace hp * (r * pd i (pd k rad) p)]

lemma shear_le (hj : EarlyMark j) (hp : p ≠ 0) (r : ℝ) {C : ℝ}
    (h : ∀ i k, |test (front j r) (ray i k) p| ≤ C) (i k : Fin 3) :
    |shear j i k p| ≤ 10 * C := by
  have ent := entry_le ((front_smooth hj r hp).of_le (WithTop.coe_le_coe.mpr (le_top (a := 2)))) h
  have tr : |∑ a, pd a (pd a (front j r)) p| ≤ 3 * C := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => ent a a)
  rw [shear_identity hj hp r]
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
  toll [tr, ent i k, rad_hess_le hp i k]

end

/-! ## Bounds for higher derivatives -/

def ringSet : Set (V 3) := {p | rad p ∈ Ioo (1/2) 4}
def thick : Set (V 3) := {p | rad p ∈ Icc (1/4) 8}

section

variable {p : V 3}

lemma ring_thick (hp : p ∈ ringSet) : p ∈ thick :=
  ⟨(le_of_lt hp.1).trans' (by norm_num), hp.2.le.trans (by norm_num)⟩

lemma ring_open : IsOpen ringSet := isOpen_Ioo.preimage continuous_rad

lemma thick_ne (hp : p ∈ thick) : p ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hp.1)

lemma thick_band (hp : p ∈ thick) : Ray.InBand p :=
  ⟨le_trans (by norm_num) hp.1, hp.2.trans (by norm_num)⟩

lemma ring_norm (hp : p ∈ ringSet) : ‖p‖ ≤ 4 :=
  (norm_le_rad _).trans hp.2.le

lemma ring_ne (hp : p ∈ ringSet) : p ≠ 0 := thick_ne (ring_thick hp)

lemma thick_shift (hp : p ∈ ringSet) {q : V 3} (h : ‖q-p‖ ≤ 1/8) : q ∈ thick := by
  have hd := abs_le.mp ((abs_rad_sub_rad_le q p).trans (show _ ≤ 1/4 by toll [h]))
  exact ⟨by rarith [hp.1, hd.1], by rarith [hp.2, hd.2]⟩

open Years

variable [Request] [Design] [Scene] [Pace] [UIdx] [Bright] [IrisBudget]

lemma rad_stamp (hp : p ∈ thick) : Stamp K rad p (bill 1) :=
  (polar_stamp p ⟨by toll [hp.1], by toll [hp.2]⟩).fst

variable [Yard] [Sunny] [FlowTheory] {j : ℤ}

lemma swell_stamp (hj : EarlyMark j) (hp : p ∈ thick) :
    Stamp K (swell j) p (bill 6) := by
  have hb := bend_stamp hj early_zero p ⟨by toll [hp.1], by toll [hp.2]⟩
  have hv := thick_ne hp
  have hu : rad (bend j 0 p) ∈ Icc (height ^ 8)⁻¹ (height ^ 8) :=
    ⟨by toll [bend_lower hj early_zero hv, hp.1], by toll [bend_upper hj early_zero hv, hp.2]⟩
  exact ((polar_stamp _ hu).fst.comp hb).mono (by toll [Toll.factorial K (Nat.le_add_right ..)])

lemma front_stamp (hj : EarlyMark j) (hp : p ∈ thick) (r : ℝ) :
    Stamp K (front j r) p (bill 7 * (1 + |r|)) :=
  (((rad_stamp hp).scale r).sub (swell_stamp hj hp)).mono (by toll [])

lemma shear_stamp (hj : EarlyMark j) (hp : p ∈ thick) (i k : Fin 3) :
    Stamp 6 (shear j i k) p (bill 7) := by
  have hle : 6 + 2 ≤ K := by rw [K_eq]; decide
  have hs a b := (swell_stamp hj hp).hess a b hle
  have hr := rad_stamp hp
  have hh := (hr.lower (show 6 ≤ K by rw [K_eq]; decide)).mul (hr.hess i k hle)
  rw [funext (shear_def j i k)]
  simp only [div_eq_inv_mul]
  refine ((hs i k).sub (((Stamp.sum (fun a => hs a a)).scale _).mul hh)).mono ?_
  rw [Fintype.card_fin, Nat.cast_ofNat, abs_of_pos (by positivity)]
  toll []

lemma derivative_stamp (hj : EarlyMark j) (hp : p ∈ thick) (i k : Fin 3)
    (l : List (Fin 3)) (hl : l.length ≤ 4) :
    Stamp 2 (pds l (shear j i k)) p (bill 7) :=
  (shear_stamp hj hp i k).pds l (by omega)

end

lemma cubic {p w : V 3} {f : V 3 → ℝ} {C : ℝ}
    (h : ∀ x ∈ Metric.closedBall p ‖w‖, Stamp K f x C) :
    |f (p+w) - f p - fderiv ℝ f p w - test f w p/2| ≤ C * ‖w‖^3 := by
  let u (r : ℝ) := p + r • w
  let d := fderiv ℝ f p w
  let c := test f w p
  let F (r : ℝ) := f (u r) - f p - r * d - r^2 * (c / 2)
  have hp : p ∈ Metric.closedBall p ‖w‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hu r (hr : r ∈ Icc (0:ℝ) 1) : u r ∈ Metric.closedBall p ‖w‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, show u r-p = r • w from add_sub_cancel_left ..,
      norm_smul, Real.norm_of_nonneg hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have hd r (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt F (fderiv ℝ f (u r) w - d - r*c) r := by
    have hw : HasDerivAt u w r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).smul_const w).const_add p)

    have h' := ((((h _ (hu r hr)).diff.hasFDerivAt.comp_hasDerivAt r hw).sub_const (f p)).sub
      ((hasDerivAt_id' r).mul_const d)).sub ((hasDerivAt_pow 2 r).mul_const (c/2))
    norm_num at h'
    rw [show 2*r*(c/2) = r*c by ring] at h'
    exact h'
  have hb r (hr : r ∈ Icc (0:ℝ) 1) :
      ‖fderiv ℝ f (u r) w - d - r*c‖ ≤ C * ‖w‖^3 := by
    have hd (x) (hx) := ((h x hx).lower (show 2+1 ≤ K by rw [K_eq]; decide)).d
    have hq := (quadratic_bound (convex_closedBall ..)
      (fun x hx => ⟨(hd x hx).finite, (hd x hx).bound⟩) hp (hu r hr)).2
    have he := (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    rw [show u r-p = r • w from add_sub_cancel_left .., map_smul, norm_smul] at he
    exact he.trans (by toll [(h _ hp).nonneg, Real.norm_of_nonneg hr.1, hr.2])
  have e := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hd r hr).hasDerivWithinAt) hb (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  simpa only [F, u, one_smul, zero_smul, add_zero, one_mul, one_pow, zero_mul,
    zero_pow (NeZero.ne _),
    sub_self, sub_zero, norm_one, mul_one] using! e

/-! ## Packing by translations -/

lemma ring_vol {S : Set (V 3)} (hs : S ⊆ ringSet) : volume S < ⊤ :=
  (measure_mono (t := Metric.closedBall 0 4)
    (fun _ hp => mem_closedBall_zero_iff.mpr (ring_norm (hs hp)))).trans_lt
    measure_closedBall_lt_top

lemma ball_volume (x : V 3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = (2*r)^3 := by
  rw [Measure.real, Real.volume_pi_closedBall _ hr, Fintype.card_fin, ENNReal.toReal_ofReal]
  positivity

private lemma gap_pack {S : Set (V 3)} (hs : S ⊆ ringSet) (hm : MeasurableSet S)
    {B : ℝ} (hB : 1000000 ≤ B) {v : V 3} (hv : ‖v‖ ≤ 2)
    (d : ℝ) (hd : 0 < d) (hh : d * B^32 ≤ 1)
    (gap : ∀ p ∈ S, ∀ s, d ≤ |s| → |s| ≤ d * B^32 → p + s • v ∉ S) :
    volume.real S ≤ (B^31)⁻¹ := by
  let n := ⌈B^32⌉₊
  have hi (i : Fin n) : 0 ≤ (i.val:ℝ) ∧ (i.val:ℝ) ≤ B^32 :=
    ⟨Nat.cast_nonneg _, (Nat.lt_ceil.mp i.isLt).le⟩
  let T (i : Fin n) := {x | x + (d * i.val) • v ∈ S}
  have vol i : volume (T i) = volume S := measure_preimage_add_right ..
  have dis : Pairwise (Function.onFun Disjoint T) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    have hl : 1 ≤ |(j.val:ℝ)-i.val| := by
      exact_mod_cast (show (1:ℤ) ≤ |(j.val:ℤ)-i.val| by rw [le_abs]; omega)
    have hu : |(j.val:ℝ)-i.val| ≤ B^32 :=
      abs_le.mpr ⟨by rarith [(hi i).2, (hi j).1], by rarith [(hi j).2, (hi i).1]⟩
    refine gap _ hx (d * ((j.val:ℝ)-i.val)) ?_ ?_ ?_
    · rw [abs_mul, abs_of_pos hd]; toll [hd, hl]
    · rw [abs_mul, abs_of_pos hd]; toll [hd, hu, hB]
    · rw [add_assoc, ← add_smul, mul_sub, add_sub_cancel]
      exact hy
  have bound : (⋃ i, T i) ⊆ Metric.closedBall 0 6 := by
    refine iUnion_subset fun i x hx => mem_closedBall_zero_iff.mpr ?_
    have h₁ := (norm_sub_le_norm_add ..).trans (ring_norm (hs hx))
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hd.le (hi i).1)] at h₁
    have h₂ : d * i.val * ‖v‖ ≤ 2 := by toll [hi i, hh, hd, hv, hB]
    rarith [h₁, h₂]
  have h := measureReal_mono (μ := volume) bound measure_closedBall_lt_top.ne
  rw [measureReal_iUnion_fintype dis (fun _ => hm.preimage (measurable_id'.add_const _))
    (fun i => (vol i).trans_lt (ring_vol hs) |>.ne), ball_volume _ (by norm_num)] at h
  simp only [show ∀ i, volume.real (T i) = volume.real S
    from fun i => congrArg ENNReal.toReal (vol i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hn : B^32 ≤ (n:ℝ) := Nat.le_ceil _
  toll [hn, hB, h, show 0 ≤ volume.real S from measureReal_nonneg]

/-! ## Sublevel estimate

The shear partials through order four can't all be small, by the
early shear test. Price each level more leniently than the next:
at a jump across thresholds we can translate in the witnessing
direction for a whole range of strides, by Taylor on the smaller
partial (and avoiding any need to count intervals of smallness).
-/

private def threshold (B : ℝ) : ℕ → ℝ
  | 0 => B⁻¹
  | k+1 => (threshold B k)^2 / B^64

private def level (B : ℝ) (i : ℕ) := threshold B (4-i)

private lemma level_size {B : ℝ} (hb : 1 ≤ B) (i : ℕ) :
    0 < level B i ∧ level B i ≤ B⁻¹ := by
  unfold level
  induction 4-i with
  | zero => rw [threshold]; exact ⟨by toll [hb], le_rfl⟩
  | succ n ih => rw [threshold]; exact ⟨by toll [hb, ih], by toll [hb, ih]⟩

private lemma level_charge (B : ℝ) {i : ℕ} (hi : i < 4) :
    level B i = level B (i+1) ^ 2 / B^64 := by
  unfold level
  rw [show 4-i = 4-(i+1)+1 by omega, threshold]

private lemma level_low {B : ℝ} (hb : 1 ≤ B) : (B^976)⁻¹ ≤ level B 0 := by
  simp only [level, Nat.sub_zero, threshold]
  toll [hb]

open Years

variable [Request] [Design] [Scene] [Pace] [UIdx] [Bright] [IrisBudget] [Yard]
  [Sunny] [FlowTheory]

variable {B : ℝ} {j : ℤ}

private def jump (B : ℝ) (j : ℤ) (i k a : Fin 3) (l : List (Fin 3)) : Set (V 3) :=
  {p | p ∈ ringSet ∧
    |pds l (shear j i k) p| < level B l.length ∧
    level B (l.length+1) / 2 < |pds (a :: l) (shear j i k) p|}

private lemma jump_volume (hj : EarlyMark j) (hb : nu ≤ B) (i k a : Fin 3)
    (l : List (Fin 3)) (hl : l.length < 4) :
    volume.real (jump B j i k a l) ≤ (B^31)⁻¹ := by
  let t := level B (l.length+1)
  have ht : 0 < t ∧ t ≤ B⁻¹ := level_size (by toll [hb]) _
  let F := pds l (shear j i k)
  have hf p (hp : p ∈ thick) : Stamp 2 F p (bill 7) := derivative_stamp hj hp i k l hl.le
  have op : IsOpen (jump B j i k a l) := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hx := ring_thick hp.1
    have c := (derivative_stamp hj hx i k (a :: l) hl).cd.continuousAt
    filter_upwards [ring_open.mem_nhds hp.1, (hf p hx).cd.continuousAt.abs.eventually
      (gt_mem_nhds hp.2.1), c.abs.eventually (lt_mem_nhds hp.2.2)] with q hq hu hv
    exact ⟨hq, hu, hv⟩
  refine gap_pack (fun _ hp => hp.1) op.measurableSet (by toll [hb])
    (v := axis a) (by toll [norm_axis a]) (t / B^48) (by toll [hb, ht]) (by toll [hb, ht]) ?_
  intro p hp s hs hu hq
  have h₁ : |F p| < t^2 / B^64 := (level_charge B hl) ▸ hp.2.1
  have h₂ : |F (p+s • axis a)| < t^2 / B^64 := (level_charge B hl) ▸ hq.2.1
  have hd : t / 2 < |fderiv ℝ F p (axis a)| := hp.2.2
  have he := (quadratic_bound (convex_closedBall p (1/8))
    (fun x hx => let h := hf x (thick_shift hp.1 (by rw [← dist_eq_norm]; exact hx))
                 ⟨h.finite, h.bound⟩)
    (Metric.mem_closedBall_self (by norm_num))
    (y := p+s • axis a) (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_axis, mul_one,
        Real.norm_eq_abs]
      toll [hb, hu, ht])).2
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, norm_axis, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs] at he
  have hi := abs_sub_le 0 (F (p+s • axis a)-F p) (s * fderiv ℝ F p (axis a))
  rw [zero_sub, abs_neg, abs_mul, zero_sub, abs_neg] at hi
  exact lt_irrefl (1:ℝ)
    (by toll [hb, h₁, h₂, hd, he, hi, hs, hu, ht, abs_sub (F (p+s • axis a)) (F p)])

private def low (B : ℝ) (j : ℤ) : Set (V 3) :=
  {p | p ∈ ringSet ∧ ∀ i k, |shear j i k p| ≤ (B^1000)⁻¹}

omit [IrisBudget] [FlowTheory] in
private lemma low_jump (hj : EarlyMark j) (hpos : 0 < j) (hb : nu ≤ B)
    {p : V 3} (hp : p ∈ low B j) :
    ∃ i k a l, l.length < 4 ∧ p ∈ jump B j i k a l := by
  obtain ⟨l, i, k, hl, h⟩ := Sunny.test.shear hj hpos p (thick_band (ring_thick hp.1))
  refine ⟨i, k, ?_⟩
  by_contra! hn
  have hb' : 1 ≤ B := by toll [hb]
  have small (l : List (Fin 3)) (hl : l.length ≤ 4) :
      |pds l (shear j i k) p| < level B l.length := by
    induction l with
    | nil => exact (hp.2 i k).trans_lt (lt_of_lt_of_le (by toll [hb]) (level_low hb'))
    | cons a l ih =>
      by_contra! hu
      have hlen : l.length < 4 := hl
      exact hn a l hlen ⟨hp.1, ih hlen.le, lt_of_lt_of_le
        (half_lt_self (level_size hb' _).1) hu⟩
  have hv := (small l hl).trans_le (level_size hb' _).2
  exact (h.trans_lt hv).not_ge (by toll [hb])

private abbrev Slots := Fin 3 × Fin 3 × Fin 3 × (Σ n : Fin 4, List.Vector (Fin 3) n.val)

private lemma low_volume (hj : EarlyMark j) (hpos : 0 < j) (hb : nu ≤ B) :
    volume.real (low B j) ≤ (B^30)⁻¹ := by
  let S (z : Slots) := jump B j z.1 z.2.1 z.2.2.1 z.2.2.2.2.val
  have hs : low B j ⊆ ⋃ z, S z := by
    intro p hp
    obtain ⟨i, k, a, l, hl, h⟩ := low_jump hj hpos hb hp
    exact mem_iUnion.mpr ⟨(i, k, a, ⟨⟨_, hl⟩, ⟨l, rfl⟩⟩), h⟩
  have hu (z : Slots) : volume.real (S z) ≤ (B^31)⁻¹ :=
    jump_volume hj hb _ _ _ _ (z.2.2.2.2.property.trans_lt z.2.2.2.1.isLt)
  have hc : Fintype.card Slots = 1080 := by
    norm_num [Slots, Fintype.card_sigma, Fin.sum_univ_succ]
  refine (measureReal_mono hs (ring_vol (iUnion_subset fun _ _ hp => hp.1)).ne).trans
    ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun z _ => hu z)).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_ofNat]
  toll [hb]

/-! ## Incidence argument

We are given sets of directions arriving at respective times
along a narrow causal tube. The profile gradients at these
directions respect the same diameter bound as the causal path,
up to a small error.

The key is to test this diameter bound with one direction itself,
exploiting homogeneity. At a point of positive directional
curvature this forbids a second hit after a suitable momentum step,
if its arrival time is not earlier. Thus translation packing
works on such sets (and similarly on the negative sets).
-/

structure Arrival (B : ℝ) (j : ℤ) (r : ℝ → ℝ) (S : ℝ → Set (V 3)) : Prop where
  ring (t) : S t ⊆ ringSet
  opens (t) : IsOpen (S t)
  span {t p} (hp : p ∈ S t) : |r t| ≤ B^300
  diameter {t u p q} (hp : p ∈ S t) (hq : q ∈ S u) (v : V 3) :
    |fderiv ℝ (front j (r u)) q v - fderiv ℝ (front j (r t)) p v| ≤
      (|r u - r t| + (B^9000)⁻¹) * rad v

variable {r : ℝ → ℝ} {S : ℝ → Set (V 3)}

omit [IrisBudget] in
private lemma Arrival.one_sided (h : Arrival B j r S) (hj : EarlyMark j) {t u p q}
    (hp : p ∈ S t) (hq : q ∈ S u) {a : ℝ} (ha : |a| = 1) (ht : a * r t ≤ a * r u) :
    a * (front j (r t) q - front j (r t) p - fderiv ℝ (front j (r t)) p (q-p)) ≤
      (B^9000)⁻¹ * rad q := by
  have hd := (le_abs_self (a * (fderiv ℝ (front j (r u)) q q - fderiv ℝ (front j (r t)) p q)))
  rw [abs_mul, ha, one_mul] at hd
  have hi := hd.trans (h.diameter hp hq q)
  have e : |r u - r t| = a * r u - a * r t := by
    rw [← abs_of_nonneg (sub_nonneg.mpr ht), ← mul_sub, abs_mul, ha, one_mul]
  rw [e, euler_front hj _ (ring_ne (h.ring _ hq)), front] at hi
  rw [map_sub, euler_front hj _ (ring_ne (h.ring _ hp)), front]
  rarith [hi]

private lemma Arrival.rigid (h : Arrival B j r S) (hj : EarlyMark j) (hb : nu ≤ B)
    {t u p} (hp : p ∈ S t) {v : V 3} (hv : ‖v‖ ≤ 2) {a : ℝ} (ha : |a| = 1)
    (hc : (B^1200)⁻¹ < a * test (front j (r t)) v p)
    {s : ℝ} (hs : (B^3000)⁻¹ ≤ |s|) (hs' : |s| ≤ (B^3000)⁻¹ * B^32)
    (hq : p+s • v ∈ S u) (ht : a * r t ≤ a * r u) : False := by
  let f := front j (r t)
  let D := f (p+s • v) - f p - fderiv ℝ f p (s • v)
  have hD : a * D ≤ (B^9000)⁻¹ * rad (p+s • v) := by
    have hh := h.one_sided hj hp hq ha ht
    rwa [add_sub_cancel_left] at hh
  have hw : ‖s • v‖ ≤ 2 * |s| := by rw [norm_smul, Real.norm_eq_abs]; toll [hv]
  have hstamp x (hx : x ∈ Metric.closedBall p ‖s • v‖) : Stamp K f x (B^302) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact (front_stamp hj (thick_shift (h.ring _ hp) (by toll [hb, hx, hw, hs'])) (r t)).mono
      (by toll [hb, h.span hp])
  have he : test f (s • v) p = |s| ^ 2 * test f v p := by
    rw [test, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, sq_abs, sq, mul_assoc]; rfl
  have hl : |a * (D - |s| ^ 2 * test f v p / 2)| ≤ B^302 * ‖s • v‖^3 := by
    rw [abs_mul, ha, one_mul, ← he]
    exact cubic hstamp
  change _ < a * test f v p at hc
  have herr : |s| ^ 2 * (B^1200)⁻¹ / 2 ≤
      (B^9000)⁻¹ * rad (p+s • v) + B^302 * ‖s • v‖^3 := by
    rarith [hc.le * sq_nonneg |s|, hD, (abs_le.mp hl).1]
  exact lt_irrefl (1:ℝ) (by toll [hb, herr, hs, hs', hw, (h.ring _ hq).2])

theorem Arrival.volume_le (h : Arrival B j r S) (hj : EarlyMark j)
    (hpos : 0 < j) (hb : nu ≤ B) :
    volume.real (⋃ t, S t) ≤ (B^29)⁻¹ := by
  -- Pack the sets of curvature of one sign
  let Z (v : V 3) (a : ℝ) := {p | ∃ t, p ∈ S t ∧ (B^1200)⁻¹ < a * test (front j (r t)) v p}
  have sub v a : Z v a ⊆ ringSet := fun _ ⟨t, hp, _⟩ => h.ring t hp
  have op v a : IsOpen (Z v a) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro p ⟨t, hp, hv⟩
    have hc := test_cont ((front_stamp hj (ring_thick (h.ring _ hp)) (r t)).two.1) v
    filter_upwards [(h.opens t).mem_nhds hp, (continuousAt_const.mul hc).eventually
      (lt_mem_nhds hv)] with q hq hq'
    exact ⟨t, hq, hq'⟩
  have budget v a (hv : ‖v‖ ≤ 2) (ha : |a| = 1) : volume.real (Z v a) ≤ (B^31)⁻¹ := by
    refine gap_pack (sub ..) (op ..).measurableSet (by toll [hb]) hv (B^3000)⁻¹
      (by toll [hb]) (by toll [hb]) ?_
    rintro p ⟨t, hp, hp'⟩ s hs hs' ⟨u, hq, hq'⟩
    rcases le_total (a * r t) (a * r u) with htu | hut
    · exact h.rigid hj hb hp hv ha hp' hs hs' hq htu
    · exact h.rigid hj hb hq hv ha hq' (s := -s) (by rwa [abs_neg]) (by rwa [abs_neg])
        (by rwa [neg_smul, add_neg_cancel_right]) hut
  -- Everything left has small shear
  let Y (z : Fin 3 × Fin 3) := Z (ray z.1 z.2) 1 ∪ Z (ray z.1 z.2) (-1)
  have cover : (⋃ t, S t) ⊆ low B j ∪ ⋃ z, Y z := by
    refine iUnion_subset fun t p hp => ?_
    by_cases ht : ∀ i k, |test (front j (r t)) (ray i k) p| ≤ (B^1200)⁻¹
    · exact Or.inl ⟨h.ring _ hp, fun i k =>
        (shear_le hj (ring_ne (h.ring _ hp)) (r t) ht i k).trans (by toll [hb])⟩
    push Not at ht
    obtain ⟨i, k, hd⟩ := ht
    refine Or.inr (mem_iUnion.mpr ⟨(i, k), ?_⟩)
    rcases lt_abs.mp hd with hv|hv
    · exact Or.inl ⟨t, hp, by rwa [one_mul]⟩
    · exact Or.inr ⟨t, hp, by rwa [neg_one_mul]⟩
  have bound (z : Fin 3 × Fin 3) : volume.real (Y z) ≤ (B^31)⁻¹ + (B^31)⁻¹ :=
    (measureReal_union_le ..).trans (add_le_add
      (budget _ _ (norm_ray ..) abs_one)
      (budget _ _ (norm_ray ..) (by rw [abs_neg, abs_one])))
  refine (measureReal_mono cover (ring_vol ?_).ne).trans ?_
  · exact union_subset (fun _ hp => hp.1) (iUnion_subset (fun z => union_subset (sub ..) (sub ..)))
  refine (measureReal_union_le ..).trans ((add_le_add (low_volume hj hpos hb)
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum (fun z _ => bound z)))).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin 3 × Fin 3) = 9 by decide,
    nsmul_eq_mul, Nat.cast_ofNat]
  toll [hb]

end FiniteType

/-! ## Area and volume -/

namespace FiniteType

open scoped NNReal

lemma image_cost {S : Set (V 3)} {f : V 3 → V 3} {B : ℝ≥0}
    (h : LipschitzOnWith B f S) (hs : volume S < ⊤) :
    volume.real (f '' S) ≤ (B : ℝ)^3 * volume.real S := by
  have hh := h.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card (Fin 3)))
  rw [hausdorffMeasure_pi_real, Fintype.card_fin, ENNReal.rpow_natCast] at hh
  have := ENNReal.toReal_mono (by finiteness) hh
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at this

lemma shell {d : ℝ} (hd : 0 ≤ d) {S : Set (V 3)} (hs : MeasurableSet S) :
    d * (roundArea 3).real S ≤ volume.real {p | rad p ∈ Ico 1 (1+d) ∧ dir p ∈ S} := by
  have h := Round.split.measure_preimage
    (measurableSet_Ico (a := 1) (b := 1+d) |>.prod hs).nullMeasurableSet
  rw [Measure.prod_prod] at h
  have hi : 1 ≤ 1+d := le_add_of_nonneg_right hd
  have hr : d ≤ (radialLaw 3).real (Ico 1 (1+d)) := by
    rw [← Iio_sdiff_Iio, Measure.real, measure_sdiff
      (Iio_subset_Iio hi) measurableSet_Iio.nullMeasurableSet,
      Round.radial_Iio zero_le_one, Round.radial_Iio (by positivity),
      ENNReal.toReal_sub_of_le, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    · norm_num
      rarith [sq_nonneg d, pow_nonneg hd 3]
    · rw [← Round.radial_Iio zero_le_one, ← Round.radial_Iio (by positivity)]
      exact measure_mono (Iio_subset_Iio hi)
    · finiteness
    · rw [Round.radial_Iio zero_le_one]
      finiteness
  refine (mul_le_mul_of_nonneg_right hr measureReal_nonneg).trans ?_
  rw [Measure.real, Measure.real, ← ENNReal.toReal_mul, ← h]
  exact le_rfl

lemma cap (x : V 3) {d : ℝ} (hd : 0 < d) :
    (roundArea 3).real (Metric.closedBall x d) ≤ 64 * d^2 := by
  apply le_of_mul_le_mul_left _ hd
  refine (shell hd.le measurableSet_closedBall).trans ?_
  have hu : volume.real (Metric.closedBall x (2*d)) ≤ d * (64 * d^2) := by
    rw [ball_volume _ (by positivity)]
    exact le_of_eq (by ring)
  refine (measureReal_mono ?_ measure_closedBall_lt_top.ne).trans hu
  rintro p ⟨⟨hl, hr⟩, hx⟩
  have hp := rad_pos_iff.mp (zero_lt_one.trans_le hl)
  have e : p - dir p = (rad p - 1) • dir p := by rw [sub_smul, rad_smul_dir, one_smul]
  have h : dist p (dir p) ≤ d := by
    rw [dist_eq_norm, e]
    refine (norm_le_rad _).trans ?_
    rw [rad_smul, rad_dir hp, mul_one, abs_of_nonneg (sub_nonneg.mpr hl)]
    rarith [hr]
  exact Metric.mem_closedBall.mpr ((dist_triangle p (dir p) x).trans
    ((add_le_add h (Metric.mem_closedBall.mp hx)).trans (two_mul _).ge))

open Years

variable [Request] [Design] [Scene] [Pace] [UIdx] [Bright] [Yard] [Sunny] [FlowTheory]
  {i j : ℤ}

/-- Transport angles while preserving radius. -/
def turnCone (i j : ℤ) (p : V 3) := rad p • wheel i j p

omit [Bright] in
lemma turnCone_rad (i j : ℤ) (p : V 3) (hp : p ≠ 0) :
    rad (turnCone i j p) = rad p := by
  rw [turnCone, rad_smul, abs_of_nonneg (rad_nonneg _), wheel_unit _ _ hp, mul_one]

lemma wheel_turnCone (hi : EarlyMark i) (hj : EarlyMark j) (p : V 3) (hp : p ≠ 0) :
    wheel j i (turnCone i j p) = dir p := by
  have h : turnCone i j p ≠ 0 :=
    rad_pos_iff.mp (by rw [turnCone_rad i j p hp]; exact rad_pos_iff.mpr hp)
  rw [← wheel_dir _ _ h, turnCone, dir_smul (rad_pos_iff.mpr hp),
    dir_eq (wheel_unit _ _ hp), wheel_cancel hi hj hp]

lemma area_turn (hi : EarlyMark i) (hj : EarlyMark j)
    {S T : Set (V 3)} (hs : MeasurableSet S) (ht : T ⊆ ringSet)
    (h : ∀ p ∈ ringSet, wheel j i p ∈ S → p ∈ T) :
    (roundArea 3).real S ≤ nu^3 * volume.real T := by
  have sub : {p | rad p ∈ Ico 1 (1+1) ∧ dir p ∈ S} ⊆ turnCone j i '' T := by
    rintro p ⟨⟨hl, hr⟩, hd⟩
    have hv := rad_pos_iff.mp (zero_lt_one.trans_le hl)
    have er := turnCone_rad i j p hv
    have ed := wheel_turnCone hi hj p hv
    have he : turnCone i j p ∈ ringSet := ⟨by rarith [hl, er], by rarith [hr, er]⟩
    exact ⟨_, h _ he (ed.symm ▸ hd), by rw [turnCone, er, ed, rad_smul_dir]⟩
  have bound : turnCone j i '' T ⊆ ringSet := by
    rintro _ ⟨p, hp, rfl⟩
    change rad _ ∈ Ioo _ _
    rw [turnCone_rad j i p (ring_ne (ht hp))]
    exact ht hp

  rw [← one_mul ((roundArea 3).real _)]
  refine (shell zero_le_one hs).trans ((measureReal_mono sub (ring_vol bound).ne).trans
    (image_cost (B := ⟨nu, nu_pos.le⟩) ?_ (ring_vol ht)))
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  have hx := ring_ne (ht hp)
  have hy := ring_ne (ht hq)
  rw [dist_eq_norm, dist_eq_norm, turnCone, turnCone]
  refine (norm_le_rad _).trans ((rad_tri _ (rad q • wheel j i p) _).trans ?_)
  rw [← sub_smul, ← smul_sub, rad_smul, rad_smul, abs_of_nonneg (rad_nonneg q),
    wheel_unit _ _ hx]
  change _ ≤ nu * ‖p-q‖
  toll [wheel_lip hj hi hx hy, abs_rad_sub_rad_le p q]

end FiniteType

/-! ## Tube incidence -/

namespace Crossing
open scoped Ultra.Auction

open Years FiniteType

lemma slot_radius {c : ESU} {R t : ℝ} (ht : t ∈ slot c R) :
    |t-c.1| ≤ R/1000 := by
  change _ ≤ 0.001 * R at ht
  rwa [show (0.001:ℝ) = 1/1000 by norm_num, one_div_mul_eq_div] at ht

lemma slot_sine {c : ESU} {R t : ℝ} (ht : t ∈ slot c R) :
    abs (|Real.sin t| - |Real.sin c.1|) ≤ R/1000 :=
  (abs_abs_sub_abs_le_abs_sub ..).trans ((Real.abs_sin_sub_sin_le ..).trans (slot_radius ht))

variable [Request] [Design]

structure Aperture [Moment] (δ B : ℝ) : Prop where
  big : nu ≤ B
  width : N ^ (-δ) = (B^10000)⁻¹
  offset : 1 ≤ N ∧ A * B^30000 ≤ N⁻¹

section

variable [Scene] [Pace] [Yard] [UIdx] [Bright] [Sunny] [FlowTheory]

/-- Hit at a time with loosened tolerance. -/
def Arrives (q : ℝ → S3) (R B : ℝ) (a : Bool) (n : V 3) (t : ℝ) : Prop :=
  rad ((off a n t).1.1 - (q t).1) < R / B^9990

variable {δ B : ℝ} {c : ESU} {R : ℝ} {q : ℝ → S3}
  {a : Bool} {n n' : V 3} {t : ℝ}

lemma thickening (w : Ward c R δ q) (h : Aperture δ B)
    (hn : rad n = 1) (ho : Hit c R δ q a n') (hd : dist n n' < (B^20000)⁻¹) :
    ∃ t ∈ slot c R, Arrives q R B a n t := by
  obtain ⟨t, ht, hx⟩ := ho.meeting
  rw [Subtype.dist_eq, dist_eq_norm, h.width] at hx
  have hx' := (Toll.charge4 _).2.trans (mul_le_mul_of_nonneg_left hx zero_le_two)
  rw [dist_eq_norm] at hd
  have hs : |Real.sin t| ≤ 9*R := by
    rarith [w.width, (abs_le.mp (slot_sine ht)).2, w.radius.1, norm_nonneg (S3.xyz c.2)]
  refine ⟨t, ht, (rad_tri _ (off a n' t).1.1 _).trans_lt ?_⟩
  toll [w.low, w.radius.1, h.big, hs, hx', hd, (off_angle (w.day t ht).light a hn ho.unit).1]

/-! ### Large regime

Relevance forces separation of times from the marks; then each
small time bin can contain only a small angular cap of labels
by the crude ray separation.
-/

lemma relevance (w : Ward c R δ q) (h : Aperture δ B)
    (large : A * B^256 ≤ R) (ho : Hit c R δ q a n) (ht : t ∈ slot c R) :
    R/250 ≤ |Real.sin t| := by
  obtain ⟨s, hs, hd⟩ := ho.relevant
  rw [show (0.01:ℝ) = 1/100 by norm_num, one_div_mul_eq_div,
    dist_comm, Subtype.dist_eq, dist_eq_norm] at hd
  have ground := w.ground.resolve_left (not_le.mpr (by toll [h.big, large]))
  rw [show (0.08:ℝ) = 8/100 by norm_num] at ground
  let x := (off a n s).1
  have hd' : rad (c.2.1 - x.1) ≤ 2*(R/100) :=
    (Toll.charge4 _).2.trans (mul_le_mul_of_nonneg_left hd zero_le_two)
  have hi : ‖S3.xyz c.2‖ ≤ (nu * A + 4 * |Real.sin s|) + 2*(R/100) :=
    (norm_le_rad _).trans ((rad_step (S3.xyz x) _).trans (add_le_add
      (off_latitude (w.day s hs).light a ho.unit)
      ((rad_im_le (c.2.1-x.1)).trans hd')))
  have ha : nu * A ≤ R/1000 := by toll [large, h.big]
  rarith [ground, hi, ha, (abs_le.mp (slot_sine hs)).2, (abs_le.mp (slot_sine ht)).1, w.radius.1]

lemma bin_close (w : Ward c R δ q) (h : Aperture δ B) (large : A * B^256 ≤ R)
    (ht : t ∈ slot c R) (hn : rad n = 1)
    {s : ℝ} (hs : s ∈ slot c R) (hd : dist s t ≤ R / B^128) (ha : Arrives q R B a n s) :
    rad ((mark a n t).1.1 - (q t).1) ≤ R / B^126 := by
  have h₁ : rad ((q s).1 - (q t).1) ≤ 100 * |s-t| + R * (B^10000)⁻¹ := by
    refine (w.speed s hs t ht).trans ?_
    rw [h.width]
    exact add_le_add (mul_le_mul_of_nonneg_right (by split; norm_num; exact le_rfl)
      (abs_nonneg _)) le_rfl
  have h₂ : rad ((mark a n t).1.1 - (mark a n s).1.1) ≤ 11/10 * |s-t| := by
    rw [abs_sub_comm]
    exact trip_chord 0 t s (z := (pole a, n)) (nonzero_of_unit hn)
  have h₃ : rad ((mark a n s).1.1 - (off a n s).1.1) ≤ bill 7 * A := by
    rw [rad_sub_comm]
    exact (off_close (w.day s hs).light a hn).1
  rw [Real.dist_eq] at hd
  unfold Arrives at ha
  toll [h.big, large, h₁, h₂, h₃, hd, ha,
    rad_tri (mark a n t).1.1 (mark a n s).1.1 (q t).1,
    rad_tri (mark a n s).1.1 (off a n s).1.1 (q t).1,
    rad_tri (off a n s).1.1 (q s).1 (q t).1]

lemma large_bound (w : Ward c R δ q) (h : Aperture δ B) (large : A * B^256 ≤ R)
    (ho : Hit c R δ q a n) :
    (roundArea 3).real {v | rad v = 1 ∧ ∃ s ∈ slot c R, Arrives q R B a v s} ≤
      (B^10)⁻¹ := by
  have hr := w.radius.1
  have hb := h.big
  have hd : 0 < R / B^128 := by toll [hb, hr]
  have hs t (ht : t ∈ slot c R) : dist t c.1 ≤ R := by
    rw [Real.dist_eq]; exact (slot_radius ht).trans (by toll [hr])
  obtain ⟨I, hI, hsep, hnet⟩ := Ribbon.net (Metric.isBounded_closedBall.subset
    (fun t ht => Metric.mem_closedBall.mpr (hs t ht))) hd
  have hc := Ribbon.packing hd hsep hr.le (fun t ht => hs t (hI ht))
  rw [Module.finrank_self, pow_one] at hc
  let Z (t : ℝ) := {v | rad v = 1 ∧ rad ((mark a v t).1.1 - (q t).1) ≤ R / B^126}
  have hz t (ht : t ∈ slot c R) : (roundArea 3).real (Z t) ≤ (B^239)⁻¹ := by
    rcases (Z t).eq_empty_or_nonempty with e|⟨v, hv⟩
    · rw [e, measureReal_empty]; toll [hb]
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      ((cap v (d := (B^120)⁻¹) (by toll [hb])).trans (by toll [hb]))
    intro u hu
    have hgap := mark_separation (w.day t ht).light a hu.1 hv.1
    have hsin := relevance w h large ho ht
    have he := rad_tri (mark a u t).1.1 (q t).1 (mark a v t).1.1
    rw [rad_sub_comm (q t).1] at he
    rw [Metric.mem_closedBall, dist_eq_norm]
    toll [hb, hr, hsin, hgap, he, hv.2, hu.2]
  refine (measureReal_mono (s₂ := ⋃ t ∈ I, Z t) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun t ht => hz t (hI ht))).trans ?_))
  · rintro v ⟨hv, s, hs, ha⟩
    obtain ⟨t, ht, hst⟩ := hnet s hs
    exact mem_iUnion₂.mpr ⟨t, ht, hv, bin_close w h large (hI ht) hv hs hst ha⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    toll [hb, hr, hc, Nat.cast_nonneg (α := ℝ) I.card]

/-! ### Small regime -/

open WGeo.Yard (time)

omit [Sunny] [FlowTheory] [Yard] in
lemma event (w : Ward c R δ q) (h : Aperture δ B) (small : R ≤ A*B^256) :
    ∃ j, EarlyMark j ∧ 0 < j ∧ ∀ t ∈ slot c R, |t-time j| ≤ A * B^257 := by
  have hr := w.radius.1
  have hc : c.1 ∈ slot c R := by
    change |c.1-c.1| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) hr.le
  obtain ⟨j, hj, hd⟩ := (w.day _ hc).light.step
  have ht (t) (ht : t ∈ slot c R) : |t-time j| ≤ A*B^257 := by
    toll [abs_sub_le t c.1 (time j), slot_radius ht, gap_floor hd, w.width, small, h.big]
  refine ⟨j, hj, lt_of_le_of_ne hj.1 ?_, ht⟩
  rintro rfl
  have hh := ht _ hc
  rw [time_zero, sub_zero] at hh
  have ha : A*B^257 + R < rho := by toll [h.big, small, h.offset]
  rarith [ha, w.onset, (abs_le.mp hh).2]

variable {j : ℤ}

/-- Factoring out a precise diameter error at a single hit. -/
lemma alignment (h : Aperture δ B) (small : R ≤ A*B^256) (hj : EarlyMark j)
    (ht : |t-time j| ≤ A*B^257) {p : V 3} (hp : p ≠ 0)
    (ha : Arrives q R B a (wheel j 0 p) t) (v : V 3) :

    |shadow (turn 0 j (pole a)) v (q t).1 -
      A * fderiv ℝ (front j ((t-time j)/A)) p v| ≤
      A * (B^9500)⁻¹ * rad v := by
  have hb := h.big
  refine (abs_sub_le _ (shadow (turn 0 j (pole a)) v (off a (wheel j 0 p) t).1.1) _).trans ?_
  rw [abs_sub_comm (shadow _ _ (q t).1), ← map_sub]
  unfold Arrives at ha
  have hs : |t-time j| ≤ 1/5 := by toll [hb, h.offset, ht]
  exact (add_le_add (shadow_le ..) (caustic hj hs a hp v)).trans
    (by toll [ha, ht, small, hb, h.offset])

lemma diameter (w : Ward c R δ q) (h : Aperture δ B) (small : R ≤ A*B^256)
    (hj : EarlyMark j) (hs : ∀ t ∈ slot c R, |t-time j| ≤ A*B^257)
    {u : ℝ} (ht : t ∈ slot c R) (hu : u ∈ slot c R)
    {p p' : V 3} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (ha : Arrives q R B a (wheel j 0 p) t)
    (ha' : Arrives q R B a (wheel j 0 p') u) (v : V 3) :
    let r := fun s => (s-time j)/A
    |fderiv ℝ (front j (r u)) p' v - fderiv ℝ (front j (r t)) p v| ≤
      (|r u - r t| + (B^9000)⁻¹) * rad v := by
  intro r
  have hr : |u-t| = A * |r u - r t| := by
    unfold r
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos A_pos, mul_div_cancel₀ _ A_pos.ne']
  let L := shadow (turn 0 j (pole a)) v
  have hl : |L (q u).1 - L (q t).1| ≤
      rad v * (A * |r u - r t| + R * (B^10000)⁻¹) := by
    rw [← map_sub]
    have hq := w.speed u hu t ht
    rw [ite_eq_left (by toll [h.big, h.offset, small]), one_mul, h.width, hr] at hq
    exact (shadow_le ..).trans (mul_le_mul_of_nonneg_left hq (rad_nonneg _))
  apply le_of_mul_le_mul_left _ A_pos
  rw [← abs_of_pos A_pos, ← abs_mul, abs_of_pos A_pos, mul_sub]
  refine (abs_sub_le _ (L (q u).1) _).trans ?_
  rw [abs_sub_comm (_ * _)]
  refine (add_le_add (alignment h small hj (hs u hu) hp' ha' v)
    ((abs_sub_le _ (L (q t).1) _).trans
      (add_le_add hl (alignment h small hj (hs t ht) hp ha v)))).trans ?_
  have he : 2 * A * (B^9500)⁻¹ + R * (B^10000)⁻¹ ≤ A * (B^9000)⁻¹ := by
    toll [h.big, small, w.radius.1]
  rarith [he * rad_nonneg v]

lemma arrives_open (w : Ward c R δ q) (hj : EarlyMark j) (a : Bool) (t : ℝ) (B : ℝ) :
    IsOpen {p | p ∈ ringSet ∧ t ∈ slot c R ∧ Arrives q R B a (wheel j 0 p) t} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨hp, ht, ha⟩
  have hc : ContinuousAt (wheel j 0) p :=
    (differentiableAt_dir (bend_ne j 0 (ring_ne hp))).continuousAt.comp
      (bend_smooth hj early_zero (ring_ne hp)).continuousAt
  let x := (off a (wheel j 0 p) t).1.1
  let F v := nu * (A+|Real.sin t|) * rad (wheel j 0 v-wheel j 0 p) + rad (x-(q t).1)
  have hh : ContinuousAt F p :=
    (continuousAt_const.mul (continuous_rad.continuousAt.comp
      (hc.sub continuousAt_const))).add continuousAt_const
  have hF : F p < R/B^9990 := by simpa [F, x, Arrives] using ha
  filter_upwards [ring_open.mem_nhds hp, hh.eventually (gt_mem_nhds hF)] with v hv hf
  exact ⟨hv, ht, (rad_tri _ x _).trans_lt ((add_le_add
    (off_angle (w.day _ ht).light a (wheel_unit j 0 (ring_ne hv))
      (wheel_unit j 0 (ring_ne hp))).1 le_rfl).trans_lt hf)⟩

variable [IrisBudget]

lemma small_bound (w : Ward c R δ q) (h : Aperture δ B) (small : R ≤ A*B^256)
    {S : Set (V 3)} (hm : MeasurableSet S)
    (hall : ∀ n ∈ S, rad n = 1 → ∃ t ∈ slot c R, Arrives q R B a n t) :
    (roundArea 3).real S ≤ (B^10)⁻¹ := by
  obtain ⟨j, hj, hpos, hs⟩ := event w h small
  let T t := {p | p ∈ ringSet ∧ t ∈ slot c R ∧ Arrives q R B a (wheel j 0 p) t}
  have he : Arrival B j (fun t => (t-time j)/A) T := {
    ring := fun _ _ hp => hp.1
    opens := fun t => arrives_open w hj a t B
    span := by
      rintro t p ⟨_, ht, _⟩
      rw [abs_div, abs_of_pos A_pos]
      toll [h.big, hs t ht]
    diameter := by
      rintro t u p p' ⟨hp, ht, ha⟩ ⟨hp', hu, ha'⟩ v
      exact diameter w h small hj hs ht hu (ring_ne hp) (ring_ne hp') ha ha' v
  }
  refine (area_turn early_zero hj hm (iUnion_subset he.ring) ?_).trans ?_
  · intro p hp hw
    obtain ⟨t, ht, ha⟩ := hall _ hw (wheel_unit j 0 (ring_ne hp))
    exact mem_iUnion.mpr ⟨t, hp, ht, ha⟩
  · exact (mul_le_mul_of_nonneg_left (he.volume_le hj hpos h.big) (by toll [])).trans
      (by toll [h.big])

/-! ### Cutoff -/

lemma area_bound (w : Ward c R δ q) (h : Aperture δ B) (a : Bool)
    {S : Set (V 3)} (hm : MeasurableSet S)
    (hall : ∀ n ∈ S, ∃ v, Hit c R δ q a v ∧ dist n v < (B^20000)⁻¹) :
    (roundArea 3).real S ≤ (B^10)⁻¹ := by
  have hd (n) (hn : n ∈ S) (hv : rad n = 1) :
      ∃ t ∈ slot c R, Arrives q R B a n t := by
    obtain ⟨x, ho, hx⟩ := hall n hn
    exact thickening w h hv ho hx
  rcases le_total R (A*B^256) with small|large
  · exact small_bound w h small hm hd
  rcases S.eq_empty_or_nonempty with e|⟨n, hn⟩
  · rw [e, measureReal_empty]; toll [h.big]
  obtain ⟨_, ho, _⟩ := hall n hn
  refine le_trans ?_ (large_bound w h large ho)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Round.ae_unit] with x hx hv using ⟨hx, hd x hv hx⟩

end

variable [Scene] [Sparse]

def scale [UIdx] (δ : ℝ) : ℝ := N ^ (δ / 10000)
def margin [UIdx] (δ : ℝ) := (scale δ ^ 20000)⁻¹

attribute [local price_def] scale margin alpha N tau nu A

private lemma ev_scale (δ : ℝ) (lo : 10 ^ 9 * tau ≤ δ) (hi : δ ≤ 0.01) :
    Ev (Aperture δ (scale δ)) := by
  have h₁ : Ev (nu ≤ scale δ) := by price [lo]
  have h₂ : Ev (N ^ (-δ) = (scale δ ^ 10000)⁻¹) := by price []
  have h₃ : Ev (1 ≤ N ∧ A * scale δ ^ 30000 ≤ N⁻¹) := by price [lo, hi]
  filter_upwards [h₁, h₂, h₃] with _ h g k
  exact ⟨h, g, k⟩

private lemma ev_loss (δ : ℝ) (lo : 10 ^ 9 * tau ≤ δ) (C : ℝ) (k : ℕ) :
    Ev (C / margin δ ^ k ≤ N ^ (4 * δ * ((k : ℝ) + 1))) := by
  price [lo]

variable [Pace] [Yard]

private structure Test [UIdx] (C : ℕ → ℝ) (δ : ℝ) (c : ESU) (R : ℝ)
    (q : ℝ → S3) (a : Bool) (f : V 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  jet (x : V 3) (k : ℕ) : ‖iteratedFDeriv ℝ k f x‖ ≤ C k / margin δ ^ k
  bound : ∀ x, |f x| ≤ 1
  one : ∀ n, Hit c R δ q a n → f n = 1
  area : (roundArea 3).real (Function.support f) ≤ (scale δ ^ 10)⁻¹

theorem makeIncidence [PaceOK] [YardOK] [YardOptics] [FlowTheory] [Ray.ShortTheory]
    [Ray.CrossTheory] : Incidence where
  cutoff δ lo hi c R q w := by
    obtain ⟨C, hC⟩ := ribbon (V 3)
    have he : Ev (∃ f : Bool → V 3 → ℝ, ∀ a, Test C δ c R q a (f a)) := by
      filter_upwards [ev_bright, ev_sunny, ev_irisBudget, w, ev_scale δ lo hi]
        with i hb hs he hw h
      refine Classical.skolem.mp (fun a => ?_)
      let S := {n | Hit c R δ q a n}
      have hm : 0 < margin δ := by unfold margin; toll [h.big]
      have hS : Bornology.IsBounded S := Metric.isBounded_closedBall.subset
        (fun n hn => mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans
          (Hit.unit hn).le))
      obtain ⟨_, _, hr⟩ := hC hS hm
      obtain ⟨f, hf, hb, ho, ha, hj⟩ := hr.cutoff

      refine ⟨f, hf, hj, (fun x => (abs_of_nonneg (hb x).1).le.trans (hb x).2),
        (fun n hn => ho n n hn (by rw [dist_self]; toll [hm])),
        area_bound hw h a hf.continuous.isOpen_support.measurableSet ha⟩
    obtain ⟨f, hf⟩ := ev_exists.mp he
    refine ⟨f, ⟨?_, fun k => ?_⟩, ?_, ?_, ?_⟩
    · filter_upwards [hf] with _ h a using (h a).smooth
    · filter_upwards [hf, ev_loss δ lo (C k) k] with _ h hd a x using ((h a).jet x k).trans hd
    · filter_upwards [hf] with _ h a using (h a).bound
    · filter_upwards [hf] with _ h a using (h a).one
    · have h₀ : Ev ((scale δ ^ 10)⁻¹ ≤ N ^ (-δ / 1000)) := by price []
      filter_upwards [hf, h₀] with _ h he a using (h a).area.trans he

end Crossing

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Optic.Crossing.makeIncidence

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
