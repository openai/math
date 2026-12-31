module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport -- internal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

-- internal

/-!
# Smoothing in a window

For positive width `h`, inner locality follows from the kernel support
lying inside the stencil. The result is smooth as soon as the input
is continuous on the sampled set; no measurability needed outside.
We include identities for the operator on values wherever possible.
Also all kernel-specific facts for the power estimates:
jet bounds (`smoke_sym`), `average`, exact reproduction of polynomial
data through each fixed degree (`reproduce`).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

open MeasureTheory Filter Topology
open scoped ContDiff
open Set Paint -- internal

variable {d : ℕ}

namespace BlurWindow

/-- Where to sample for width `h` at `x`. -/
@[expose] def reads (w : BlurWindow d) (h : ℝ) (x : X d) : Set (X d) :=
  {y | ∃ v ∈ w.stencil, y = x + h • v}

/-- Also include the segments to `x`. -/
@[expose] def reach (w : BlurWindow d) (h : ℝ) (x : X d) : Set (X d) :=
  {y | ∃ z ∈ w.reads h x, y ∈ segment ℝ x z}

variable {w : BlurWindow d} {h : ℝ} {x y : X d}

lemma reads_reach : w.reads h x ⊆ w.reach h x := /-impl-/
  fun _ hy => ⟨_, hy, right_mem_segment ..⟩

lemma Valid.center (hw : w.Valid) : x ∈ w.reach h x := /-impl-/
  ⟨_, ⟨_, ⟨1, ⟨by norm_num, le_rfl⟩, w.v, by simpa using hw.2.1.le, rfl⟩, rfl⟩,
    left_mem_segment ..⟩

lemma compact_stencil (w : BlurWindow d) : IsCompact w.stencil := /-impl-/ by
  have h : w.stencil = (fun z => z.1 • z.2) ''
      (Icc (1/2:ℝ) 1 ×ˢ Metric.closedBall w.v w.a) := by
    ext y
    constructor
    · rintro ⟨t, ht, u, hu, rfl⟩
      exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, u, hu, rfl⟩
  rw [h]
  exact (isCompact_Icc.prod (isCompact_closedBall ..)).image (by fun_prop)

lemma compact_reads (w : BlurWindow d) (h : ℝ) (x : X d) :
    IsCompact (w.reads h x) := /-impl-/ by
  have e : w.reads h x = (fun u => x + h • u) '' w.stencil := by
    ext
    simp [reads, eq_comm]
  rw [e]
  exact w.compact_stencil.image (by fun_prop)

lemma compact_reach (w : BlurWindow d) (h : ℝ) (x : X d) :
    IsCompact (w.reach h x) := /-impl-/ by
  have e : w.reach h x = (fun z => (1-z.2) • x + z.2 • z.1) ''
      (w.reads h x ×ˢ Icc (0:ℝ) 1) := by
    ext
    simp [reach, segment_eq_image, and_assoc, exists_and_left]
  rw [e]
  exact ((w.compact_reads h x).prod isCompact_Icc).image (by fun_prop)

lemma stencil_norm (hy : y ∈ w.stencil) : ‖y‖ ≤ ‖w.v‖ + w.a := /-impl-/ by
  obtain ⟨t, ⟨ht, ht'⟩, u, hu, rfl⟩ := hy
  rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ t by linarith)]
  refine (mul_le_of_le_one_left (norm_nonneg _) ht').trans ?_
  rw [add_comm]
  exact (norm_le_norm_sub_add u w.v).trans (add_le_add_left hu _)

lemma stencil_below {i : Fin d} (hy : y ∈ w.stencil) (hi : w.v i + w.a ≤ 0) :
    y i ≤ (w.v i + w.a)/2 := /-impl-/ by
  obtain ⟨t, ⟨ht, _⟩, u, hu, rfl⟩ := hy
  have hs : u i ≤ w.v i + w.a :=
    sub_le_iff_le_add'.mp ((le_abs_self _).trans ((norm_le_pi_norm (u-w.v) i).trans hu))
  rw [div_eq_inv_mul]
  refine (mul_le_mul_of_nonneg_left hs (le_trans (by norm_num) ht)).trans ?_
  exact mul_le_mul_of_nonpos_right (by simpa only [one_div] using ht) hi

-- begin internal

private lemma dist_add {v : X d} (hh : 0 ≤ h) :
    dist (x + h • v) x = h * ‖v‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh]

private lemma back_small : ‖(@back d).v‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (Fin.cases ?_ (fun i => ?_))
  · norm_num [back, X.cons]
  · norm_num [back, X.cons]

-- end internal

lemma Valid.stencil_bound (hw : w.Valid) (hy : y ∈ w.stencil) :
    ‖y‖ ≤ 2 := /-impl-/ by
  linarith [stencil_norm hy, hw.1, hw.2.2]

lemma Valid.reach_bound (hw : w.Valid) (hh : 0 ≤ h) (hy : y ∈ w.reach h x) :
    dist y x ≤ 2*h := /-impl-/ by
  obtain ⟨_, ⟨v, hv, rfl⟩, hs⟩ := hy
  refine (convex_closedBall x (2*h)).segment_subset
    (Metric.mem_closedBall_self (by positivity)) ?_ hs
  rw [Metric.mem_closedBall, dist_add hh, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (hw.stencil_bound hv) hh

lemma omni_valid : (@omni d).Valid := /-impl-/ by
  norm_num [omni, Valid]

lemma back_valid : (@back d).Valid := /-impl-/
  ⟨back_small.trans (by norm_num), by norm_num [back]⟩

lemma omni_stencil : (@omni d).stencil = Metric.closedBall 0 1 := /-impl-/ by
  ext y
  refine ⟨fun hy => ?_, fun hy => ⟨1, by norm_num, y, hy, (one_smul _ _).symm⟩⟩
  simpa [omni] using stencil_norm hy

lemma omni_reads (hh : 0 ≤ h) (x : X d) :
    omni.reads h x = Metric.closedBall x h := /-impl-/ by
  ext y
  simp only [reads, omni_stencil, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [dist_add hh]
    exact mul_le_of_le_one_right hh hv
  · intro hy
    rcases hh.eq_or_lt with rfl | hp
    · exact ⟨0, by simp, by simpa using hy⟩
    refine ⟨h⁻¹ • (y-x), ?_, ?_⟩
    · rwa [norm_smul, norm_inv, Real.norm_of_nonneg hh, inv_mul_le_iff₀ hp, mul_one,
        ← dist_eq_norm]
    · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]

lemma omni_reach (hh : 0 ≤ h) (x : X d) :
    omni.reach h x = Metric.closedBall x h := /-impl-/ by
  refine Subset.antisymm ?_ ((omni_reads hh x).symm.subset.trans reads_reach)
  rintro y ⟨z, hz, hy⟩
  rw [omni_reads hh] at hz
  exact (convex_closedBall ..).segment_subset (Metric.mem_closedBall_self hh) hz hy

lemma back_stencil {y : X (d+1)} (hy : y ∈ back.stencil) :
    ‖y‖ ≤ 3/4 ∧ y 0 ≤ -(1/8) := /-impl-/ by
  refine ⟨(stencil_norm hy).trans ?_, ?_⟩
  · exact (add_le_add back_small (le_refl (1/4:ℝ))).trans (by norm_num)
  · refine (stencil_below hy ?_).trans ?_ <;> norm_num [back, X.cons]

lemma back_reads {x y : X (d+1)} (hh : 0 ≤ h) (hy : y ∈ back.reads h x) :
    dist y x ≤ h ∧ y 0 ≤ x 0 - h/8 := /-impl-/ by
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨hn, hv⟩ := back_stencil hv
  rw [dist_add hh]
  refine ⟨mul_le_of_le_one_right hh (hn.trans (by norm_num)), ?_⟩
  change x 0 + h * v 0 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hv hh]

lemma back_reach {x y : X (d+1)} (hh : 0 ≤ h) (hy : y ∈ back.reach h x) :
    dist y x ≤ h ∧ y 0 ≤ x 0 := /-impl-/ by
  obtain ⟨z, hz, hy⟩ := hy
  obtain ⟨hd, hz⟩ := back_reads hh hz
  refine ⟨(convex_closedBall x h).segment_subset (Metric.mem_closedBall_self hh) hd hy,
    ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  change a * x 0 + b * z 0 ≤ _
  calc
    _ ≤ a * x 0 + b * x 0 := by gcongr; linarith only [hz, hh]
    _ = x 0 := by rw [← add_mul, hab, one_mul]

end BlurWindow

namespace Scale

variable (K : Scale)

lemma blurry_const {w : BlurWindow d} (hw : w.Valid) : K.Blurry w := /-impl-/
  ⟨Ev.all hw, (K.const_mag hw.2.1.ne').lo⟩

lemma blurry_omni : K.Blurry (d := d) .omni := /-impl-/
  K.blurry_const BlurWindow.omni_valid

lemma blurry_back : K.Blurry (d := d+1) .back := /-impl-/
  K.blurry_const BlurWindow.back_valid

-- begin internal

/-! ## The moment rule -/

private lemma tick_inj {n : ℕ} : Function.Injective (@tick n) := by
  intro i j h
  apply Poly.node_injective
  unfold tick at h
  linarith

private lemma tick_mem {n : ℕ} (i : Fin (n+1)) : tick i ∈ Icc (1/2:ℝ) 1 := by
  obtain ⟨hl, hu⟩ := Poly.node_mem n i
  unfold tick
  constructor <;> linarith

private lemma degree_spec (m : ℕ) :
    Ev (m ≤ degree K ∧ fee (degree K) ≤ Real.log K.val) := by
  have h (a : ℝ) : Ev (a ≤ Real.log K.val) :=
    K.log_tendsto.eventually (eventually_ge_atTop a)
  evt [h m, h (fee m)] with hm hf
  exact ⟨Nat.le_findGreatest (Nat.le_floor hm) hf,
    Nat.findGreatest_spec (P := fun n => fee n ≤ Real.log K.val) (Nat.le_floor hm) hf⟩

private lemma fee_bd : K.Bd 0 (fee (degree K)) := by
  refine K.log_mag.bd.mono_left ?_
  evt [K.degree_spec 0] with h
  rw [Real.norm_of_nonneg (by unfold fee; positivity)]
  exact h.2.trans (le_abs_self _)

/-! ## The contract-and-translate kernels -/

section

variable {w : BlurWindow d} {t : ℝ}
variable (hw : w.Valid) (ht : t ∈ Icc (1/2:ℝ) 1)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma stamp_affine :
    stamp w t = fun y => ((t*w.a)^d)⁻¹ * dye d ((t*w.a)⁻¹ • y + -(w.a⁻¹ • w.v)) := by
  funext y
  rw [stamp, smul_sub, smul_smul, mul_inv_rev, sub_eq_add_neg]

private lemma stamp_smooth : ContDiff ℝ ∞ (stamp w t) :=
  contDiff_const.mul ((dye_kernel d).smooth.comp (by fun_prop))

include hw ht

private lemma stamp_support : tsupport (stamp w t) ⊆ interior w.stencil := by
  have hp : 0 < t := by linarith [ht.1]
  have hs : {y | dist (t⁻¹ • y) w.v < w.a} ⊆ interior w.stencil := by
    refine interior_maximal (fun y hy => ⟨t, ht, _, le_of_lt hy,
      (smul_inv_smul₀ hp.ne' y).symm⟩)
      (isOpen_lt (by fun_prop) continuous_const)
  have hc : Continuous (fun y => w.a⁻¹ • (t⁻¹ • y - w.v)) := by fun_prop
  refine tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage (dye d) hc).trans ?_)
  intro y hy
  have hd := dye_support d hy
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
    Real.norm_of_nonneg hw.2.1.le, inv_mul_le_iff₀ hw.2.1, ← dist_eq_norm] at hd
  exact hs (hd.trans_lt (by linarith only [hw.2.1]))

private lemma stamp_compact : HasCompactSupport (stamp w t) :=
  w.compact_stencil.of_isClosed_subset (isClosed_tsupport _)
    ((stamp_support hw ht).trans interior_subset)

private lemma stamp_integral (g : X d → F) :
    ∫ y, stamp w t y • g y = ∫ y, dye d y • g (t • (w.a • y + w.v)) := by
  have hp : 0 < t := by linarith [ht.1]
  have ha := hw.2.1
  have hj := mul_pos hp ha
  have he (y : X d) : t • (w.a • ((t*w.a)⁻¹ • y + -(w.a⁻¹ • w.v)) + w.v) = y := by
    rw [smul_add w.a, smul_neg, smul_inv_smul₀ ha.ne', neg_add_cancel_right,
      smul_smul t w.a, smul_inv_smul₀ hj.ne']
  let f (y : X d) := dye d y • g (t • (w.a • y + w.v))
  have hi := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => f (y + -(w.a⁻¹ • w.v))) hj.le
  have hn : Module.finrank ℝ (X d) = d := by simp [X]
  rw [hn, integral_add_right_eq_self] at hi
  calc
    _ = ((t*w.a)^d)⁻¹ • ∫ y, f ((t*w.a)⁻¹ • y + -(w.a⁻¹ • w.v)) := by
      simp_rw [f, he, stamp_affine, ← integral_smul, smul_smul]
    _ = _ := by rw [hi, inv_smul_smul₀ (pow_ne_zero _ hj.ne')]

end

/-! ## Exact moments -/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma reproduce_now [Cur] {w : BlurWindow d} (hw : w.Valid)
    {g : X d → F} (hg : Continuous g)
    (hp : ∀ u, Poly.Uni (degree K) (fun t => g (t • u))) :
    ∫ y, K.smoke w y • g y = g 0 := by
  have he (u) : ∑ i : Fin (degree K + 1), charge i • g (tick i • u) = g 0 := by
    simpa only [zero_smul, charge] using ((hp u).interp tick_inj 0).symm
  have hc (i : Fin (degree K + 1)) (y : X d) :
      (charge i * stamp w (tick i) y) • g y = stamp w (tick i) y • charge i • g y := by
    rw [mul_comm, smul_smul]
  simp_rw [smoke, Finset.sum_smul, hc]
  rw [integral_finsetSum]
  · -- Transport each integral to the common kernel, then pack the sum back in.
    simp_rw [stamp_integral hw (tick_mem _) (fun y => charge _ • g y)]
    rw [← integral_finsetSum]
    · simp_rw [← Finset.smul_sum, he]
      rw [integral_smul_const, dye_mass, one_smul]
    · exact fun i _ =>
        ((dye_kernel d).smooth.continuous.smul (by fun_prop)).integrable_of_hasCompactSupport
          (dye_kernel d).compact.smul_right
  · exact fun i _ => (stamp_smooth.continuous.smul (by fun_prop)).integrable_of_hasCompactSupport
      (stamp_compact hw (tick_mem i)).smul_right

private lemma reproduce (m : ℕ) :
    Ev (∀ (w : BlurWindow d), w.Valid → ∀ g : X d → F, Continuous g →
      (∀ u, Poly.Uni m (fun t => g (t • u))) → (∫ y, K.smoke w y • g y) = g 0) := by
  evt [K.degree_spec m] with h
  exact fun _ hw _ hg hp => K.reproduce_now hw hg (fun u => (hp u).mono h.1)
end

-- end internal

section
variable [Cur] {w : BlurWindow d}

lemma smoke_supp (hw : w.Valid) :
    tsupport (K.smoke w) ⊆ interior w.stencil := /-impl-/ by
  intro x hx
  by_contra hn
  have he : ∀ᶠ y in 𝓝 x, ∀ i : Fin (degree K + 1), stamp w (tick i) y = 0 := by
    refine eventually_all.mpr fun i => notMem_tsupport_iff_eventuallyEq.mp fun h =>
      hn (stamp_support hw (tick_mem i) h)
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [he] with y hy
  simp [smoke, hy]

-- Valid unnecessary just for smoothness

set_option linter.unusedVariables false in
lemma smoke_smooth (hw : w.Valid) : ContDiff ℝ ∞ (K.smoke w) := /-impl-/ by
  unfold smoke
  exact ContDiff.sum fun _ _ => contDiff_const.mul stamp_smooth

lemma smoke_mass (hw : w.Valid) : ∫ y, K.smoke w y = 1 := /-impl-/ by
  simpa using K.reproduce_now hw (g := fun _ => (1:ℝ)) continuous_const (fun _ => Poly.Uni.const _)

end

/-! ## Kernel estimates -/

namespace Blurry

variable {K} {w : ℋ (BlurWindow d)}

-- begin internal

open Gauge

private lemma jet_mul (v : List (Fin d)) (g : X d → ℝ) (x : X d) (a : ℝ) :
    pds v (fun y => a * g y) x = a * pds v g x :=
  congrFun (pds_const_real_smul v a g) x

private lemma stamp_bound {w : BlurWindow d} (hw : w.Valid) {t : ℝ} (ht : 1/2 ≤ t)
    (v : List (Fin d)) {b : ℝ} (hb : ∀ y, ‖pds v (dye d) y‖ ≤ b) (x : X d) :
    ‖pds v (stamp w t) x‖ ≤ (2*w.a⁻¹)^(d+v.length) * b := by
  have ha := hw.2.1
  have ht' : 0 < t := by linarith
  have hl : (t*w.a)⁻¹ ≤ 2*w.a⁻¹ := by
    rw [mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (inv_le_comm₀ ht' (by norm_num)).mpr (by simpa using ht)
  rw [stamp_affine, jet_mul,
    pds_comp_affine, norm_mul, norm_smul, ← inv_pow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), ← mul_assoc, ← pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hl _) (hb _) (norm_nonneg _) (by positivity)

-- end internal

/-- The smoke kernel has subpower derivative bounds. -/
lemma smoke_sym (hw : K.Blurry w) (x : ℋ (X d)) :
    K.g.Sym ⊤ (K.smoke w) x (fun _ => 1) 1 := /-impl-/ by
  refine ⟨fun i hi => hw.1.mono (fun h => CAt.lower (K.smoke_smooth h).contDiffAt hi),
    fun v _ _ => ?_⟩
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
  have hd := (dye_kernel d).jet v
  obtain ⟨b, hb⟩ := hd.compact.exists_bound_of_continuous hd.smooth.continuous
  rw [← Bd.zero_iff]
  have ha : K.Bd 0 ((2*w.a⁻¹)^(d+v.length)*b) := by
    simpa using (((K.const_bd (2:ℝ)).mul hw.2.inv).pow (d+v.length)).mul (K.const_bd b)
  refine ((K.fee_bd.mul ha).mono (by norm_num)).mono_left ?_
  evt [hw.1] with hw
  apply le_trans _ (le_abs_self _)
  unfold smoke fee
  rw [pds_sum, Finset.sum_mul]
  · refine norm_sum_le_of_le _ fun i _ => ?_
    rw [jet_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (stamp_bound hw (tick_mem i).1 _ hb _) (norm_nonneg _)
  · exact fun _ _ => CAt.lower (contDiff_const.mul stamp_smooth).contDiffAt le_top

-- begin internal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℋ ℝ}

private lemma average (hw : K.Blurry w) (v : List (Fin d)) {a : ℋ (X d → F)}
    (hb : ∀ y : ℋ (X d), Ev (y ∈ w.stencil) → K.g.Dom (a y) s) :
    K.g.Dom (∫ y, pds v (K.smoke w) y • a y) s := by
  let S := Metric.closedBall (0 : X d) 2
  have hs : IsCompact S := isCompact_closedBall ..
  obtain ⟨c, hc, hu⟩ := Dom.uniform (x := fun y => pds v (K.smoke w) y • a y)
    (a := fun _ => s) (p := fun y => y ∈ w.stencil) (G := K.g) (fun y hy => by
      simpa using ((hw.smoke_sym y).bound v le_top).smul (hb y hy))
  refine (hc.const_mul (volume.real S)).apply ?_
  evt [hw.1, hu] with hw hu
  let b := c * |s|
  have hb : 0 ≤ b := mul_nonneg (zero_le_one.trans hu.1) (abs_nonneg _)
  have hi : Integrable (S.indicator fun _ => b) :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const hs.measure_lt_top.ne)
  refine le_trans (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)) ?_
  · by_cases hy : pds v (K.smoke w) y = 0
    · simp [hy, Set.indicator_nonneg (s := S) (f := fun _ => b) (fun _ _ => hb) y]
    · have hz := interior_subset (K.smoke_supp hw (tsupport_pds_subset _ _ (subset_closure hy)))
      rw [Set.indicator_of_mem (show y ∈ S from by simpa [S] using hw.stencil_bound hz)]
      exact hu.2 y hz
  · rw [integral_indicator hs.measurableSet, setIntegral_const, mul_assoc]
    exact le_rfl

-- end internal

end Blurry

/-! ## Locality -/

variable [Cur] {w : BlurWindow d} {h : ℝ} {x : X d}

-- begin internal

private lemma smoke_kernel (hw : w.Valid) : Kernel (K.smoke w) :=
  ⟨w.compact_stencil.of_isClosed_subset (isClosed_tsupport _)
    ((K.smoke_supp hw).trans interior_subset), K.smoke_smooth hw⟩

private lemma sample (hw : w.Valid) {y : X d} (hy : y ∈ tsupport (K.smoke w)) :
    x + h • y ∈ w.reads h x :=
  ⟨_, interior_subset (K.smoke_supp hw hy), rfl⟩

private lemma inner (hw : w.Valid) (hh : 0 < h) {y : X d}
    (hy : y ∈ tsupport (K.smoke w)) :
    x + h • y ∈ interior (w.reads h x) := by
  have hc : Tendsto (fun z => h⁻¹ • (z-x)) (𝓝 (x+h • y)) (𝓝 y) := by
    have H : Continuous (fun z => h⁻¹ • (z-x)) := by fun_prop
    simpa [inv_smul_smul₀ hh.ne'] using H.tendsto (x+h • y)
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hc (mem_interior_iff_mem_nhds.mp (K.smoke_supp hw hy))] with z hz
  exact ⟨_, hz, by rw [smul_inv_smul₀ hh.ne', add_sub_cancel]⟩

private lemma tube (hw : w.Valid) {P : X d → Prop}
    (hh : ∀ y ∈ tsupport (K.smoke w), ∀ᶠ v in 𝓝 (x+h • y), P v) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ tsupport (K.smoke w), P (z+h • y) := by
  have hc : Continuous (fun z : X d × X d => z.1 + h • z.2) := by fun_prop
  exact IsCompact.eventually_forall_of_forall_eventually (K.smoke_kernel hw).compact
    fun y hy => (hc.tendsto _).eventually (hh y hy)

-- end internal

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : X d → F}

lemma blur_translate (w : BlurWindow d) (h : ℝ) (f : X d → F) (x z : X d) :
    K.blur w h f (x + z) = K.blur w h (fun y => f (y + z)) x := /-impl-/ by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [add_right_comm]

lemma blur_periodic (w : BlurWindow d) (h : ℝ) {z : X d}
    (hf : Function.Periodic f z) : Function.Periodic (K.blur w h f) z := /-impl-/ by
  intro x
  rw [K.blur_translate, funext hf]

lemma blur_zero (w : BlurWindow d) (h : ℝ) :
    K.blur w h (0 : X d → F) = 0 := /-impl-/ by
  funext x
  simp [blur]

-- begin internal

private lemma local_eq
    (he : ∀ y ∈ tsupport (K.smoke w), f (x+h • y) = g (x+h • y)) :
    K.blur w h f x = K.blur w h g x := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : K.smoke w y = 0
  · simp [hy]
  · simp [he y (subset_closure hy)]

private lemma local_germ (hw : w.Valid)
    (he : ∀ y ∈ tsupport (K.smoke w), f =ᶠ[𝓝 (x+h • y)] g) :
    K.blur w h f =ᶠ[𝓝 x] K.blur w h g :=
  (K.tube hw he).mono fun _ hz => K.local_eq hz

-- end internal

lemma blur_congr (hw : w.Valid) (he : Set.EqOn f g (w.reads h x)) :
    K.blur w h f x = K.blur w h g x := /-impl-/
  K.local_eq fun _ hy => he (K.sample hw hy)

lemma blur_eventuallyEq (hw : w.Valid) (hh : 0 < h)
    (he : Set.EqOn f g (w.reads h x)) :
    K.blur w h f =ᶠ[𝓝 x] K.blur w h g := /-impl-/
  K.local_germ hw fun _ hy => he.eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp (K.inner hw hh hy))

lemma blur_near (hw : w.Valid) (hh : 0 < h) (hx : x ∈ tsupport (K.blur w h f)) :
    ∃ y ∈ w.reads h x, f y ≠ 0 := /-impl-/ by
  by_contra! hn
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  rw [← K.blur_zero w h]
  exact K.blur_eventuallyEq hw hh (fun {y} hy => hn y hy)

/-! ## Linearity -/

-- begin internal

private lemma int_prod (hw : w.Valid) {a : X d → F}
    (ha : ∀ y ∈ tsupport (K.smoke w), ContinuousAt a y) :
    Integrable (fun y => K.smoke w y • a y) := by
  refine Continuous.integrable_of_hasCompactSupport
    (continuous_iff_continuousAt.mpr fun y => ?_) (K.smoke_kernel hw).compact.smul_right
  by_cases hy : y ∈ tsupport (K.smoke w)
  · exact (K.smoke_smooth hw).continuous.continuousAt.smul (ha y hy)
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    simp [hz]

private lemma int_near (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) :
    ∀ᶠ z in 𝓝 x, Integrable (fun y => K.smoke w y • f (z+h • y)) := by
  have hc := K.tube hw fun y hy =>
    isOpen_interior.eventually_mem (K.inner (x := x) hw hh hy)
  exact hc.mono fun _ hz => K.int_prod hw (fun y hy =>
    (hf.continuousAt (mem_interior_iff_mem_nhds.mp (hz y hy))).comp
      (f := fun y => _ + h • y) (by fun_prop))

-- end internal

lemma blur_integrable (hw : w.Valid) (hf : ContinuousOn f (w.reads h x)) :
    Integrable (fun y => K.smoke w y • f (x + h • y)) := /-impl-/ by
  refine K.int_prod hw fun y hy => ?_
  have hc : Continuous (fun y => x+h • y) := by fun_prop
  exact (hf.comp hc.continuousOn (show MapsTo _ w.stencil _
    from fun _ hy => ⟨_, hy, rfl⟩)).continuousAt
      (mem_interior_iff_mem_nhds.mp (K.smoke_supp hw hy))

section
variable [CompleteSpace F] [CompleteSpace G]

lemma blur_const (hw : w.Valid) (h : ℝ) (z : F) (x : X d) :
    K.blur w h (fun _ => z) x = z := /-impl-/ by
  rw [blur, integral_smul_const, K.smoke_mass hw, one_smul]

lemma blur_clm (hw : w.Valid)
    (hf : ContinuousOn f (w.reads h x)) (L : F →L[ℝ] G) :
    K.blur w h (fun y => L (f y)) x = L (K.blur w h f x) := /-impl-/ by
  simp only [blur]
  rw [← L.integral_comp_comm (K.blur_integrable hw hf)]
  simp

lemma blur_clm_germ (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) (L : F →L[ℝ] G) :
    K.blur w h (fun y => L (f y)) =ᶠ[𝓝 x]
      fun y => L (K.blur w h f y) := /-impl-/ by
  filter_upwards [K.int_near hw hh hf] with z hz
  simp only [blur]
  rw [← L.integral_comp_comm hz]
  simp

lemma blur_smul (hw : w.Valid)
    (hf : ContinuousOn f (w.reads h x)) (a : ℝ) :
    K.blur w h (fun y => a • f y) x = a • K.blur w h f x := /-impl-/
  K.blur_clm hw hf (a • ContinuousLinearMap.id ℝ F)

lemma blur_smul_germ (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) (a : ℝ) :
    K.blur w h (fun y => a • f y) =ᶠ[𝓝 x]
      fun y => a • K.blur w h f y := /-impl-/
  K.blur_clm_germ hw hh hf (a • ContinuousLinearMap.id ℝ F)

-- Uniform API: for these bounds completeness isn't strictly necessary

set_option linter.unusedSectionVars false

lemma blur_add (hw : w.Valid)
    (hf : ContinuousOn f (w.reads h x)) (hg : ContinuousOn g (w.reads h x)) :
    K.blur w h (fun y => f y + g y) x = K.blur w h f x + K.blur w h g x := /-impl-/ by
  simp only [blur, smul_add]
  exact integral_add (K.blur_integrable hw hf) (K.blur_integrable hw hg)

lemma blur_add_germ (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) (hg : ContinuousOn g (w.reads h x)) :
    K.blur w h (fun y => f y + g y) =ᶠ[𝓝 x]
      fun y => K.blur w h f y + K.blur w h g y := /-impl-/ by
  filter_upwards [K.int_near hw hh hf, K.int_near hw hh hg] with z hz hz'
  simp only [blur, smul_add]
  exact integral_add hz hz'

lemma blur_sub (hw : w.Valid)
    (hf : ContinuousOn f (w.reads h x)) (hg : ContinuousOn g (w.reads h x)) :
    K.blur w h (fun y => f y - g y) x = K.blur w h f x - K.blur w h g x := /-impl-/ by
  simp only [blur, smul_sub]
  exact integral_sub (K.blur_integrable hw hf) (K.blur_integrable hw hg)

lemma blur_sub_germ (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) (hg : ContinuousOn g (w.reads h x)) :
    K.blur w h (fun y => f y - g y) =ᶠ[𝓝 x]
      fun y => K.blur w h f y - K.blur w h g y := /-impl-/ by
  filter_upwards [K.int_near hw hh hf, K.int_near hw hh hg] with z hz hz'
  simp only [blur, smul_sub]
  exact integral_sub hz hz'

lemma blur_sum (hw : w.Valid)
    {I : Type*} (s : Finset I) {a : I → X d → F}
    (ha : ∀ i ∈ s, ContinuousOn (a i) (w.reads h x)) :
    K.blur w h (fun y => ∑ i ∈ s, a i y) x = ∑ i ∈ s, K.blur w h (a i) x := /-impl-/ by
  simp only [blur, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi => K.blur_integrable hw (ha i hi))

lemma blur_sum_germ (hw : w.Valid) (hh : 0 < h)
    {I : Type*} (s : Finset I) {a : I → X d → F}
    (ha : ∀ i ∈ s, ContinuousOn (a i) (w.reads h x)) :
    K.blur w h (fun y => ∑ i ∈ s, a i y) =ᶠ[𝓝 x]
      fun y => ∑ i ∈ s, K.blur w h (a i) y := /-impl-/ by
  have hv : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, Integrable (fun y => K.smoke w y • a i (z+h • y)) :=
    (eventually_all_finset s).mpr (fun i hi => K.int_near hw hh (ha i hi))
  filter_upwards [hv] with z hz
  simp only [blur, Finset.smul_sum]
  exact integral_finsetSum s hz

end

/-! ## Regularity

Fog patch to apply mollification theory to compactly supported input:
patch at order zero for regularization and differentiation via the kernel;
at higher orders to commute differentiation and blur.
-/

-- begin internal

private lemma patch (hw : w.Valid) (hh : 0 < h) {n : ℕ∞}
    (hf : COn n f (interior (w.reads h x))) :
    ∃ g, ContDiff ℝ n g ∧ HasCompactSupport g ∧
      ∀ y ∈ tsupport (K.smoke w), f =ᶠ[𝓝 (x+h • y)] g := by
  let t := (fun y => x+h • y) '' tsupport (K.smoke w)
  have ht : IsCompact t := (K.smoke_kernel hw).compact.image (by fun_prop)
  obtain ⟨r, hr, hs⟩ := ht.exists_thickening_subset_open isOpen_interior
    (image_subset_iff.mpr (fun _ hy => K.inner (x := x) hw hh hy))
  have hr' := half_pos hr
  let χ := fog t (r/2)
  have hs' : tsupport χ ⊆ interior (w.reads h x) :=
    (fog_tsupport hr' t).trans (by rwa [mul_div_cancel₀ _ (by norm_num)])
  have hc : HasCompactSupport χ := (w.compact_reads h x).of_isClosed_subset
    (isClosed_tsupport _) (hs'.trans interior_subset)
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.mpr (fun y => ?_), hc.smul_right,
    fun y hy => ?_⟩
  · by_cases h : y ∈ tsupport χ
    · exact (CAt.lower (fog_cAt hr' t y) le_top).smul (hf y (hs' h))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz using by simp [hz]
  · have hmem : x+h • y ∈ t := mem_image_of_mem _ hy
    filter_upwards [fog_eventually_one hr' hmem (by simpa using hr'.le)] with z hz
    simp [χ, hz]

private lemma patch_c (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) :
    ∃ g : X d → F, LocallyIntegrable (fun y => g (-h • y)) ∧
      ∀ y ∈ tsupport (K.smoke w), f =ᶠ[𝓝 (x+h • y)] g := by
  have hc : ContDiffOn ℝ 0 f (w.reads h x) := contDiffOn_zero.mpr hf
  obtain ⟨g, hg, _, he⟩ := K.patch hw hh (n := 0)
    (fun _ hy => hc.contDiffAt (mem_interior_iff_mem_nhds.mp hy))
  exact ⟨g, (hg.continuous.comp (by fun_prop)).locallyIntegrable, he⟩

-- end internal

-- Again completeness for API uniformity

set_option linter.unusedSectionVars false
variable [CompleteSpace F]

lemma blur_cAt (hw : w.Valid) (hh : 0 < h)
    (hf : ContinuousOn f (w.reads h x)) :
    CAt ⊤ (K.blur w h f) x := /-impl-/ by
  obtain ⟨g, hg, he⟩ := K.patch_c hw hh hf
  have hs : ContDiff ℝ ∞ (K.blur w h g) :=
    (K.smoke_kernel hw).moll_smooth hh hg
  exact hs.contDiffAt.congr_of_eventuallyEq (K.local_germ hw he)

lemma blur_smooth (hw : w.Valid) (hh : 0 < h) (hf : Continuous f) :
    ContDiff ℝ ∞ (K.blur w h f) := /-impl-/
  contDiff_iff_contDiffAt.mpr fun _ => K.blur_cAt hw hh hf.continuousOn

lemma pds_blur_germ (hw : w.Valid) (hh : 0 < h)
    (v : List (Fin d)) (hf : COn v.length f (w.reads h x)) :
    pds v (K.blur w h f) =ᶠ[𝓝 x] K.blur w h (pds v f) := /-impl-/ by
  obtain ⟨g, hg, hc, he⟩ := K.patch hw hh (n := v.length)
    (fun _ hy => hf _ (interior_subset hy))
  have hb : pds v (K.blur w h g) = K.blur w h (pds v g) :=
    (K.smoke_kernel hw).jet_moll' hh v hg hc
  refine EventuallyEq.trans ?_ (K.local_germ (f := pds v g) hw (fun y hy => ?_))
  · rw [← hb]
    exact pds_congr_ev v (K.local_germ hw he)
  · exact pds_congr_ev v (he y hy).symm

lemma pd_blur (hw : w.Valid) (hh : 0 < h)
    (hf : COn 1 f (w.reads h x)) (i : Fin d) :
    pd i (K.blur w h f) x = K.blur w h (pd i f) x := /-impl-/
  (K.pds_blur_germ hw hh [i] hf).self_of_nhds

lemma pds_blur (hw : w.Valid) (hh : 0 < h)
    (v : List (Fin d)) (hf : COn v.length f (w.reads h x)) :
    pds v (K.blur w h f) x = K.blur w h (pds v f) x := /-impl-/
  (K.pds_blur_germ hw hh v hf).self_of_nhds

lemma pds_blur_kernel (hw : w.Valid) (hh : 0 < h)
    (v : List (Fin d)) (hf : ContinuousOn f (w.reads h x)) :
    pds v (K.blur w h f) x = (-h⁻¹)^v.length •
      ∫ y, pds v (K.smoke w) y • f (x + h • y) := /-impl-/ by
  obtain ⟨g, hg, he⟩ := K.patch_c hw hh hf
  rw [pds_congr v (K.local_germ hw he)]
  refine ((K.smoke_kernel hw).jet_moll hh hg v x).trans ?_
  refine congrArg (_ • ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  by_cases hy : pds v (K.smoke w) y = 0
  · simp [hy]
  · simp [(he y (tsupport_pds_subset _ _ (subset_closure hy))).self_of_nhds]

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
