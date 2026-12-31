module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hour.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossPane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tilt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# Radial normalization and its jet cost; gauges and grade

Suppose `b` is the compactified metric of a reflecting slab chart in
marked coordinates, near background on some disk. The angular Dirichlet multiple
at the edge has a readout on the clock, `-b₀₀`. Reparametrize radius
in a collar with edge derivative equal to the square root of this number,
so for the new compactification this multiple is 1. Keep disk times.

Here we give the formula for the chart change H for any b, using a smooth
cap. The dependence of H on b is just through the edge readout. For
the jet cost we work on one disk at a time. We obtain Lipschitz dependence
with loss of one derivative; no need for interpolation.

We then prove two supplements: choosing just one gauge per datum;
the grade observable as a limiting scalar curvature (thus intrinsic).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hour

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

section
variable {t : ℝ} {p : V 4} {x : V 3} {b : Rep}

lemma mem_level : p ∈ level t ↔ p ∈ tube ∧ p 0 = t := by
  constructor
  · rintro ⟨_, hx, rfl⟩
    exact ⟨tx_mem_tube.mpr hx, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨_, hp, tx_sp _⟩

lemma convex_level (t : ℝ) : Convex ℝ (level t) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv he
  exact ⟨_, convex_disk hx hy hu hv he, by
    rw [← tx_smul, ← tx_smul, ← tx_add, ← add_mul, he, one_mul]⟩

lemma compact_level (t : ℝ) : IsCompact (level t) :=
  isCompact_disk.image (continuous_const.tx continuous_id')

open Real (smoothTransition)

local notation "ρ" x:max => x ⬝ᵥ x

/-- Smooth projection direction; everywhere disk-valued, equals true
direction wherever we need the edge metric. -/
def pole (x : V 3) : V 3 :=
  (√(ρ x + smoothTransition (2 - 4 * ρ x)))⁻¹ • x

/-- Clock probe location. -/
def ping (p : V 4) : V 4 := tx (p 0) (pole (sp p))

/-- Cap near one. -/
def cap (v : ℝ) := 1 + smoothTransition (2 - 32 * (v - 1) ^ 2) * (v - 1)

-- Build H globally from stamp observables. Grow has edge value 1
-- and is designed so radial transformation x ↦ grow • x has edge
-- derivative 1 + delta in the radial direction (recall the defining
-- function has radial derivative -1 there). Ratio is the smooth
-- quotient defZ∘H / defZ.

abbrev Stamp := V 3 × Mat 4 4

def stamp (b : Rep) (p : V 4) : Stamp := (sp p, b (ping p))

def delta (z : Stamp) : ℝ :=
  smoothTransition (8 * ρ z.1 - 5) * (√(cap (-z.2 0 0)) - 1)

def depth (z : Stamp) : ℝ := sph.factor z.1 - 1

def grow (z : Stamp) : ℝ := 1 - depth z * delta z

def shift (z : Stamp) : V 4 := tx 0 ((grow z - 1) • z.1)

def H (b : Rep) (p : V 4) : V 4 := p + shift (stamp b p)

def ratio (z : Stamp) : ℝ :=
  (1 + ρ z.1 + ρ z.1 * delta z * (1 + grow z)) / (1 + grow z ^ 2 * ρ z.1)

def J (b : Rep) := jac (flat 4) (flat 4) (H b)

def N (b : Rep) : Rep := fun p =>
  (ratio (stamp b p) ^ 2)⁻¹ • pull (b (H b p)) (J b p)

/-! ## Pointwise properties -/

lemma H_time (b : Rep) (p : V 4) : H b p 0 = p 0 :=
  add_zero _

lemma H_space (b : Rep) (p : V 4) : sp (H b p) = grow (stamp b p) • sp p := by
  rw [H, sp_add, shift, sp_tx, sub_smul, one_smul, add_comm]
  exact sub_add_cancel ..

lemma H_edge (b : Rep) (hp : defZ p = 0) : H b p = p := by
  change depth (stamp b p) = 0 at hp
  simp [H, shift, grow, hp]

lemma square_nonneg (x : V 3) : 0 ≤ ρ x := rad_sq x ▸ sq_nonneg _

lemma den_pos (z : Stamp) : 0 < 1 + grow z ^ 2 * ρ z.1 :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (square_nonneg _))

lemma depth_eq (z : Stamp) : depth z * (1 + ρ z.1) = 1 - ρ z.1 := by
  rw [depth, sph.factor, sub_mul, div_mul_cancel₀ _ (sph.one_add_dot_pos _).ne']
  ring

lemma defZ_H (b : Rep) (p : V 4) : defZ (H b p) = ratio (stamp b p) * defZ p := by
  let z := stamp b p
  have he : ρ (sp (H b p)) = grow z ^ 2 * ρ z.1 := by
    rw [H_space, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq]
    rfl
  rw [defZ, sph.factor, he, ratio, div_mul_eq_mul_div, div_sub_one (den_pos z).ne']
  congr 1
  change 2 - (1 + grow z ^ 2 * ρ z.1) =
    (1 + ρ z.1 + ρ z.1 * delta z * (1 + grow z)) * depth z
  unfold grow
  linear_combination -(depth_eq z)

open Real.smoothTransition

lemma cap_id {v : ℝ} (h : |v - 1| ≤ 1 / 8) : cap v = v := by
  rw [cap, one_of_one_le, one_mul]
  · ring
  · rw [abs_le] at h
    nlinarith

lemma cap_bound (v : ℝ) : |cap v - 1| ≤ 1 / 4 := by
  rw [cap, add_sub_cancel_left, abs_mul, abs_of_nonneg (nonneg _)]
  by_cases h : 2 - 32 * (v - 1) ^ 2 ≤ 0
  · rw [zero_of_nonpos h, zero_mul]
    norm_num
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (le_one _))
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

lemma cap_pos (v : ℝ) : 0 < cap v := by linarith [(abs_le.mp (cap_bound v)).1]

lemma delta_bound (z : Stamp) : |delta z| ≤ 1 / 4 := by
  rw [delta, abs_mul, abs_of_nonneg (nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (le_one _)).trans ?_
  generalize -z.2 0 0 = v
  have hc := abs_le.mp (cap_bound v)
  have := Real.sq_sqrt (cap_pos v).le
  exact abs_le.mpr ⟨by nlinarith [Real.sqrt_nonneg (cap v)], by nlinarith⟩

lemma ratio_pos (z : Stamp) : 0 < ratio z := by
  have hd : |depth z| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sph.one_add_dot_pos z.1)
    nth_rw 1 [← abs_of_pos (sph.one_add_dot_pos z.1)]
    rw [← abs_mul, depth_eq]
    rw [abs_le]
    constructor <;> linarith [square_nonneg z.1]
  have hf : |1 + grow z| ≤ 2 + 1 / 4 := by
    rw [grow, ← add_sub_assoc]
    refine (abs_sub ..).trans (add_le_add (by norm_num) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans (delta_bound _)
  have hg : |delta z * (1 + grow z)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (delta_bound _) hf (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact div_pos (by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hg).1 (square_nonneg z.1)]) (den_pos z)

lemma H_level_iff (b : Rep) : H b p ∈ level t ↔ p ∈ level t := by
  simp only [mem_level, ← defZ_nonneg, H_time, defZ_H,
    mul_nonneg_iff_of_pos_left (ratio_pos _)]

lemma pole_den_pos (x : V 3) : 0 < ρ x + smoothTransition (2 - 4 * ρ x) := by
  rcases (square_nonneg x).eq_or_lt with h | h
  · rw [← h, one_of_one_le (by norm_num)]
    norm_num
  · exact add_pos_of_pos_of_nonneg h (nonneg _)

lemma pole_mem (x : V 3) : pole x ∈ disk := by
  change ρ (pole x) ≤ 1
  rw [pole, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, inv_pow, Real.sq_sqrt (pole_den_pos x).le, inv_mul_le_iff₀ (pole_den_pos x), mul_one]
  exact le_add_of_nonneg_right (nonneg _)

lemma pole_edge (hx : ρ x = 1) : pole x = x := by
  rw [pole, hx, zero_of_nonpos (by norm_num), add_zero, Real.sqrt_one, inv_one, one_smul]

lemma maps_ping : MapsTo ping (level t) (level t) :=
  fun _ hp => mem_level.mpr ⟨tx_mem_tube.mpr (pole_mem _), (mem_level.mp hp).2⟩

lemma ratio_edge (hp : defZ p = 0) (hb : |-b p 0 0 - 1| ≤ 1 / 8) :
    ratio (stamp b p) = √(-b p 0 0) := by
  let z := stamp b p
  have hg : grow z = 1 := by rw [grow, show depth z = 0 from hp, zero_mul, sub_zero]
  have h : ρ (sp p) = 1 := rad_eq_one.mp (defZ_zero.mp hp)
  have hz : ρ z.1 = 1 := h
  have he : z.2 = b p := by simp only [z, stamp, ping, pole_edge h, tx_sp]
  change ratio z = _
  rw [ratio, delta, hz, hg, he, one_of_one_le (by norm_num), cap_id hb]
  ring

lemma at_rest (h : delta (stamp b p) = 0) : H b p = p ∧ ratio (stamp b p) = 1 := by
  constructor
  · simp [H, shift, grow, h]
  · exact (div_eq_one_iff_eq (den_pos _).ne').mpr (by simp [grow, h])

lemma near_rest (h : ∀ᶠ q in 𝓝 p, delta (stamp b q) = 0) :
    N b p = b p := by
  have he : H b =ᶠ[𝓝 p] id := h.mono fun _ h => (at_rest h).1
  rw [N, (at_rest h.self_of_nhds).1, (at_rest h.self_of_nhds).2, J, jac_congr he,
    jac_id, pull_one, one_pow, inv_one, one_smul]

lemma N_core (b : Rep) (hp : rad (sp p) < 2 / 3) : N b =ᶠ[𝓝 p] b := by
  suffices hz : ∀ᶠ q in 𝓝 p, delta (stamp b q) = 0 from
    hz.eventually_nhds.mono fun _ => near_rest
  have h : Continuous (fun q : V 4 => rad (sp q)) := continuous_rad.comp continuous_id'.sp
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  rw [delta, zero_of_nonpos, zero_mul]
  change 8 * ρ (sp q) - 5 ≤ 0
  nlinarith [rad_sq (sp q), rad_nonneg (sp q)]

lemma bg_time (p : V 4) : bg p 0 0 = -1 := by simp [bg]

lemma delta_bg (p : V 4) : delta (stamp bg p) = 0 := by
  simp [stamp, delta, bg_time, cap]

lemma N_bg : N bg = bg :=
  funext fun _ => near_rest (.of_forall delta_bg)

lemma H_bg : H bg = id :=
  funext fun p => (at_rest (delta_bg p)).1

/-! ## Smooth maps -/

lemma smooth_pole : ContDiff ℝ ∞ pole := by
  have h : ContDiff ℝ ∞ (fun x : V 3 => ρ x) := contDiff_id.dotProduct contDiff_id
  have hs := h.add (smoothTransition.contDiff.comp (contDiff_const (c := 2) |>.sub
    (contDiff_const (c := (4 : ℝ)) |>.mul h)))
  exact ((hs.sqrt (fun x => (pole_den_pos x).ne')).inv
    (fun x => (Real.sqrt_pos_of_pos (pole_den_pos x)).ne')).smul contDiff_id

lemma smooth_ping : ContDiff ℝ ∞ ping :=
  (contDiff_apply ..).tx (smooth_pole.comp contDiff_id.sp)

lemma smooth_cap : ContDiff ℝ ∞ cap :=
  contDiff_const.add ((smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))).mul
      (contDiff_id.sub contDiff_const))

lemma smooth_delta : ContDiff ℝ ∞ delta := by
  have hd : ContDiff ℝ ∞ (fun z : Stamp => cap (-z.2 0 0)) :=
    smooth_cap.comp (((Matrix.entryLinearMap ℝ ℝ (0 : Fin 4)
      (0 : Fin 4)).toContinuousLinearMap.contDiff.comp contDiff_snd).neg)
  exact (smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_fst.dotProduct
    contDiff_fst)).sub contDiff_const)).mul
      ((hd.sqrt (fun _ => (cap_pos _).ne')).sub contDiff_const)

lemma smooth_grow : ContDiff ℝ ∞ grow :=
  contDiff_const.sub ((((sph.contDiff_factor _).comp contDiff_fst).sub
    contDiff_const).mul smooth_delta)

lemma smooth_shift : ContDiff ℝ ∞ shift :=
  contDiff_const.tx ((smooth_grow.sub contDiff_const).smul contDiff_fst)

lemma smooth_ratio : ContDiff ℝ ∞ ratio := by
  have h : ContDiff ℝ ∞ (fun z : Stamp => ρ z.1) :=
    contDiff_fst.dotProduct contDiff_fst
  exact ((contDiff_const.add h).add ((h.mul smooth_delta).mul
    (contDiff_const.add smooth_grow))).div (contDiff_const.add
      ((smooth_grow.pow 2).mul h)) (fun z => (den_pos z).ne')

/-! ## Jet estimates on a single level -/

structure Small (B : ℝ) (k : ℕ) (t : ℝ) (b : Rep) : Prop where
  smooth : ∀ p ∈ level t, ContDiffAt ℝ ∞ b p
  size : ∀ p ∈ level t, jnorm k (b - bg) p ≤ B

def Cost (B : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ ⦃t : ℝ⦄ ⦃a b : Rep⦄ ⦃r : ℝ⦄, Small B (k + 1) t a → Small B (k + 1) t b →
    (∀ p ∈ level t, jnorm (k + 1) (a - b) p ≤ r) →
    ∀ p ∈ level t, jnorm (k + 1) (H a - H b) p ≤ C * r ∧
      jnorm k (N a - N b) p ≤ C * r

end

section
open Ultra

variable {s : Hy ℝ} {q : Hy (V 4)}
local notation "o" => tx s (0 : V 3)
local notation "base" => Budget.base

/- `pair_N`: at a fixed hyper-level s of time (possibly unbounded!),
the new metric jets compare with the same error scale A as for the old
ones. Center maps by o throughout. -/

lemma pair_center (k : ℕ) (A : Hy ℝ) (hq : Ev (q ∈ level s)) :
    PairAt base k A (fun z => z - o) (fun z => z - o) q q := by
  have hx : ‖q - o‖ ≲[base] 1 := by
    refine .of_le (.of_forall (norm_nonneg _)) (hq.mono fun h => ?_)
    obtain ⟨x, hx, he⟩ := h
    rw [← he, ← tx_sub, norm_tx, sub_self, norm_zero, sub_zero]
    exact max_le zero_le_one ((norm_le_rad x).trans (mem_disk.mp hx))
  apply PairAt.refl
  simp only [sub_eq_neg_add] at hx ⊢
  exact JetAt.comp_add_left (-o) (JetAt.id hx)

variable {k : ℕ} {A : Hy ℝ} {a b : Hy Rep}

lemma jet_small {B : ℝ} (ha : Ev (Small B k s a)) (hq : Ev (q ∈ level s)) :
    JetAt base k 1 a q := by
  have he (p : V 4) (t : ℝ) : bg (p - tx t 0) = bg p := by
    simp only [bg, sp_sub, sp_tx, sub_zero]
  have hb := ((pair_center k 1 hq).map_smooth (contDiff_bg _)).left
  simp only [he] at hb
  have hz : JetAt base k 1 (fun p => a p - bg p) q := by
    constructor
    · filter_upwards [ha, hq] with _ ha hq
      exact ((ha.smooth q hq).of_le (WithTop.coe_le_coe.mpr le_top)).sub (contDiff_bg _).contDiffAt
    · refine Budget.bound_base.mpr (.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (.const B))
      filter_upwards [ha, hq] with _ ha hq using ha.size q hq
  simpa only [sub_add_cancel] using hz.add hb

variable (h : ∀ p : Hy (V 4), Ev (p ∈ level s) → PairAt base (k + 1) A a b p p)
include h

lemma pair_stamp (hq : Ev (q ∈ level s)) :
    PairAt base (k + 1) A (stamp a) (stamp b) q q := by
  have hc := pair_center (k + 1) A hq
  have hs := hc.map_smooth contDiff_id.sp
  simp only [id_eq, sp_sub, sp_tx, sub_zero] at hs
  have he (p : V 4) (t : ℝ) : ping (p - tx t 0) = ping p - tx t 0 := by
    rw [ping, ping, sp_sub, sp_tx, ← tx_sub, sub_zero, sub_zero]
    rfl
  have hp := hc.map_smooth (smooth_ping.of_le (WithTop.coe_le_coe.mpr le_top))
  simp only [he] at hp
  exact hs.prodMk (PairAt.comp_sub o o (h (ping q) (hq.mono fun h => maps_ping h)) hp)

lemma pair_H (hq : Ev (q ∈ level s)) :
    PairAt base (k + 1) A (fun p => H a p - o) (fun p => H b p - o) q q := by
  simp only [H, add_sub_right_comm _ (shift _)]
  exact (pair_center _ _ hq).add ((pair_stamp h hq).map_smooth
    (smooth_shift.of_le (WithTop.coe_le_coe.mpr le_top)))

lemma pair_J (hq : Ev (q ∈ level s)) :
    PairAt base k A (J a) (J b) q q := by
  have he (b : Rep) (c z : V 4) :
      (matCL 4 4).symm.toContinuousLinearMap
        (fderiv ℝ (fun p => H b p - c) z) = J b z := by
    rw [fderiv_sub_const, J, jac_flat]
    rfl
  have hj := (pair_H h hq).fderiv.map (matCL 4 4).symm.toContinuousLinearMap
  exact hj.congr (.of_forall (Eventually.of_forall fun _ => (he ..).symm))
    (.of_forall (Eventually.of_forall fun _ => (he ..).symm))

-- Only here we have to move the evaluation point: it moves along
-- the disk, and we have the extra derivative for that comparison.

lemma pair_forward (hq : Ev (q ∈ level s)) :
    PairAt base k A (a ∘ H a) (b ∘ H b) q q := by
  have hi := pair_H h hq
  refine PairAt.comp_sub (q := a) (r := b) o o ?_ (hi.of_le (Nat.le_succ k))
  have ha : Ev (H a q ∈ level s) := hq.mono fun h => (H_level_iff _).mpr h
  have hb : Ev (H b q ∈ level s) := hq.mono fun h => (H_level_iff _).mpr h
  refine ((h _ ha).of_le (Nat.le_succ k)).trans (.of_segment (fun z hz => (h _ ?_).right) ?_)
  · filter_upwards [ha, hb, hz] with _ ha hb hz using (convex_level s).segment_subset ha hb hz
  · simpa only [sub_sub_sub_cancel_right] using hi.val

lemma pair_N (hq : Ev (q ∈ level s)) :
    PairAt base k A (N a) (N b) q q := by
  have hr : ContDiff ℝ (k + 1) (fun z => (ratio z ^ 2)⁻¹) :=
    ((smooth_ratio.of_le (WithTop.coe_le_coe.mpr le_top)).pow 2).inv
      (fun z => (pow_pos (ratio_pos z) _).ne')
  have hp : ContDiff ℝ (k + 1) (fun x : Mat 4 4 × Mat 4 4 => pull x.1 x.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  exact (((pair_stamp h hq).of_le (Nat.le_succ k)).map_smooth hr).smul
    (((pair_forward h hq).prodMk (pair_J h hq)).map_smooth hp)

omit h

lemma eventually_cost (B : ℝ) (k : ℕ) : ∀ᶠ C in atTop, Cost B k C := by
  refine eventually_iff_near.mpr fun C hC =>
    ev_forall.mpr fun s => ev_forall.mpr fun a => ev_forall.mpr fun b => ev_forall.mpr fun r =>
      ev_imp.mpr fun ha => ev_imp.mpr fun hb => ev_imp.mpr fun hd =>
        ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
  have hp (p : Hy (V 4)) (hp : Ev (p ∈ level s)) : PairAt base (k + 1) r a b p p :=
    PairAt.mk_same (jet_small ha hp) (jet_small hb hp)
      ⟨(jet_small ha hp).cd.and (jet_small hb hp).cd |>.mono fun h => h.1.sub h.2,
       .of_le (.of_forall (jnorm_nonneg ..)) (hp.mp (hd.all p))⟩
  have realize (x : Hy ℝ) (h : x ≲[base] r) : Ev (x ≤ C * r) := by
    obtain ⟨c, -, hc⟩ := Budget.bound_base.mp h
    filter_upwards [hq.mp (hd.all q), hc, near_atTop.mp hC c] with _ hr hc hC
    have hr' := (jnorm_nonneg ..).trans hr
    rw [abs_of_nonneg hr'] at hc
    exact ((le_abs_self _).trans hc).trans (mul_le_mul_of_nonneg_right hC hr')
  have hz := (pair_H hp hq).sub_jet.bound
  simp only [sub_sub_sub_cancel_right] at hz
  exact (realize _ hz).and (realize _ (pair_N hp hq).sub_jet.bound)

end

section
variable {p : V 4} {t : ℝ} {b : Rep} {D : Set (V 4)} {k : ℕ}

lemma Cost.small {C : ℝ} (h : Cost 1 k C) (hb : Small 1 (k + 1) t b) {r : ℝ}
    (hs : ∀ p ∈ level t, jnorm (k + 1) (b - bg) p ≤ r) (hp : p ∈ level t) :
    jnorm (k + 1) (H b - id) p ≤ C * r ∧ jnorm k (N b - bg) p ≤ C * r := by
  have hg : Small 1 (k + 1) t bg := ⟨fun _ _ => (contDiff_bg _).contDiffAt, fun _ _ => by
    rw [sub_self, jnorm_zero_fun]
    norm_num⟩
  simpa only [H_bg, N_bg] using h hb hg hs p hp

/-! ## Slab geometry -/

lemma clock_bound (k : ℕ) (b : Rep) (p : V 4) : |-b p 0 0 - 1| ≤ jnorm k (b - bg) p := by
  rw [← abs_neg, neg_sub, sub_neg_eq_add, add_comm, ← sub_neg_eq_add, ← bg_time p]
  exact ((b p - bg p).norm_entry_le_entrywise_sup_norm (i := 0) (j := 0)).trans
    (norm_le_jnorm k (b - bg) p)

lemma smooth_near (hb : b.wall.Basic ∞ D) (hp : p ∈ D) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ b q := by
  obtain ⟨O, hO, hh⟩ := hb.regularNear
  filter_upwards [hh.isOpen.mem_nhds (hO hp)] with q hq
  exact (Lor.regular_flat.mp hh).2.2.contDiffAt (hh.isOpen.mem_nhds hq)

lemma smooth_at (hb : b.wall.Basic ∞ D) (hp : p ∈ D) : ContDiffAt ℝ ∞ b p :=
  (smooth_near hb hp).self_of_nhds

/-- Input chart region with full disks, in the small regime. -/
structure Keen (b : Rep) (D : Set (V 4)) : Prop where
  thread : b.Thread D
  good : b.wall.Good ∞ D
  full : ∀ p ∈ D, level (p 0) ⊆ D
  cap : ∀ p ∈ D, |-b p 0 0 - 1| ≤ 1 / 8
  close : ∀ p ∈ D, jnorm 1 (H b - id) p ≤ 1 / 2
  clock : ∀ p ∈ D, N b p 0 0 < 0

namespace Keen

variable (h : Keen b D)
include h

lemma rel : RelOpen D tube := b.open_iff.mp h.good.isOpen

lemma level_mem (hp : p ∈ D) : p ∈ level (p 0) :=
  mem_level.mpr ⟨h.rel.subset hp, rfl⟩

lemma maps : MapsTo (H b) D D :=
  fun _ hp => h.full _ hp ((H_level_iff _).mpr (h.level_mem hp))

lemma stamp_near (hp : p ∈ D) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (stamp b) q := by
  have hq := h.full _ hp (maps_ping (h.level_mem hp))
  filter_upwards [smooth_ping.continuous.continuousAt.eventually
    (smooth_near h.good.toBasic hq)] with q hq
  exact contDiff_id.sp.contDiffAt.prodMk (hq.comp q smooth_ping.contDiffAt)

lemma cd : CdNear (flat 4) (flat 4) ∞ (H b) D :=
  cdNear_iff.mpr fun _ hp => (h.stamp_near hp).mono fun q hq =>
    cdAt_flat_iff.mpr (contDiffAt_id.add (smooth_shift.contDiffAt.comp q hq))

lemma diff (hp : p ∈ D) : DifferentiableAt ℝ (H b) p :=
  (cdAt_flat_iff.mp (h.cd.cdAt hp)).differentiableAt (by decide)

lemma lip (hp : p ∈ D) : ‖fderiv ℝ (H b - id) p‖ ≤ 1 / 2 :=
  (fderiv_le_jnorm le_rfl).trans (h.close _ hp)

lemma det (hp : p ∈ D) : (J b p).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  rw [J, jac_flat_mulVec] at he
  have hm := ContinuousLinearMap.le_of_opNorm_le _ (h.lip hp) v
  rw [fderiv_sub (h.diff hp) differentiableAt_id, sub_apply, he,
    zero_sub, norm_neg, fderiv_id] at hm
  change ‖v‖ ≤ _ at hm
  linarith [norm_pos_iff.mpr hv]

lemma inj : InjOn (H b) D := by
  intro p hp q hq he
  have ht : p 0 = q 0 := by rw [← H_time b p, he, H_time]
  have hd := h.full p hp
  have hm := (convex_level _).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (h.diff (hd hz)).sub differentiableAt_id) (fun _ hz => h.lip (hd hz))
    (h.level_mem hp) (ht.symm ▸ h.level_mem hq)
  rw [Pi.sub_apply, Pi.sub_apply, id_eq, id_eq, he, sub_sub_sub_cancel_left, norm_sub_rev q] at hm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

lemma bij (ht : level t ⊆ D) : BijOn (H b) (level t) (level t) := by
  have hm : MapsTo (H b) (level t) (level t) := fun _ => (H_level_iff _).mpr
  refine ⟨hm, h.inj.mono ht, ?_⟩
  let I := H b '' level t
  have hc : IsClosed I :=
    ((compact_level t).image_of_continuousOn (h.cd.continuousOn.mono ht)).isClosed
  have hs : I ⊆ interior (range (H b)) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_interior_iff_mem_nhds, ← (h.cd.cdAt (ht hp)).map_nhds_eq (by decide) (h.det (ht hp))]
    exact range_mem_map
  intro p hp
  by_contra hn
  obtain ⟨q, hq, hr, hn⟩ := (convex_level t).isPreconnected _ _ isOpen_interior
    hc.isOpen_compl (fun q _ => (em (q ∈ I)).imp_left (fun h => hs h))
    ⟨_, hm hp, hs ⟨_, hp, rfl⟩⟩ ⟨p, hp, hn⟩
  obtain ⟨z, rfl⟩ := interior_subset hr
  exact hn ⟨_, (H_level_iff _).mp hq, rfl⟩

omit h

lemma J_time (hd : DifferentiableAt ℝ (H b) p) (v : V 4) : (J b p *ᵥ v) 0 = v 0 := by
  let L : V 4 →L[ℝ] ℝ := .proj 0
  have hm := L.hasFDerivAt.comp p hd.hasFDerivAt
  have he : L ∘ H b = L := funext (H_time b)
  rw [he] at hm
  rw [J, jac_flat_mulVec]
  exact DFunLike.congr_fun (hm.unique L.hasFDerivAt) v

local notation "w" p:max => (ratio (stamp b p) ^ 2)⁻¹

lemma w_pos : 0 < w p := inv_pos.mpr (pow_pos (ratio_pos _) _)

lemma cone (hd : DifferentiableAt ℝ (H b) p) :
    (N b).wall.h.cone p =
      ((b.wall.h.cone (H b p)).pull (J b p)).scale (w p) := by
  change Cone.ofSlice (N b p) = _
  rw [N, Cone.ofSlice_smul w_pos, Cone.ofSlice_pull _ (fun v => by rw [J_time hd])]
  rfl

include h

lemma basic : (N b).wall.Basic ∞ D := by
  have hw : CdNear (flat 4) line ∞ (fun p => w p) D := by
    refine cdNear_iff.mpr fun p hp => (h.stamp_near hp).mono fun q hq => ?_
    exact (cdAt_iff_contDiffAt (flat 4) line).mpr (((smooth_ratio.contDiffAt.comp q hq).pow 2).inv
      (pow_pos (ratio_pos _) _).ne')
  have hg := RegNear.pullback h.good.regularNear reg_flat h.cd h.maps (fun _ => h.det)
  exact (N b).basic (by decide) le_rfl h.rel
    ((hg.scale hw (fun _ _ => w_pos)).congr (fun _ hp => (h.cd.eventually hp).mono fun _ hd =>
      cone ((cdAt_flat_iff.mp hd).differentiableAt (by decide))))

lemma emb : (N b).wall.Emb b.wall ∞ D D (H b) := by
  refine ⟨.of_conformal h.basic h.good.toBasic h.maps h.cd ?_ ?_, h.inj⟩
  · intro p hp
    refine ⟨_, ratio_pos _, defZ_H .., ?_⟩
    rw [cone (h.diff hp), Cone.scale_scale,
      mul_inv_cancel₀ (pow_pos (ratio_pos _) _).ne', Cone.scale_one]
    rfl
  · intro p hp
    rw [Function.comp_apply, H_edge b hp.2]
    rfl

lemma sliced (hp : p ∈ D) : Sliced (b p) := by
  refine sliced_iff_sliceMetric.mpr ⟨(h.good.goodOn.good p hp).toLorentz, ?_⟩
  have hs := h.thread.spacelike (p 0) (sp p) (by rwa [tx_sp])
  rw [first_tx, tx_sp] at hs
  exact hs

lemma thread_N : (N b).Thread D where
  spacelike t x hp := by
    have hs : Sliced (N b (tx t x)) :=
      (sliced_smul_iff w_pos).mpr ((h.sliced (h.maps hp)).pull_of_zero (h.det hp)
        (fun v hv => (J_time (h.diff hp) v).trans hv))
    rw [first_tx]
    exact (sliced_iff_sliceMetric.mp hs).2
  time p hp := by
    refine (Cone.ofSlice_time (N b p) _).mpr ⟨?_, zero_lt_one⟩
    rw [tx_single_zero, bil_single]
    exact h.clock _ hp

lemma exact_edge (q : cyl) (hq : cylMap q ∈ D) :
    (N b).wall.h.first cyl cylMap q = cylMetric q := by
  obtain ⟨c, hc, hcyl⟩ := (Rep.isParam _ h.good.toDirichlet).conformal q hq
  change pull (b (cylMap q)) (jac cyl (flat 4) cylMap q) = _ at hcyl
  have ht : -b (cylMap q) 0 0 = c := by
    rw [← bil_single (b _), ← tx_single_zero, ← jac_cylMap_time q, ← bil_pull, hcyl,
      smul_bil, bil_single, cylMetric_zero_zero, mul_neg_one, neg_neg]
  have he : H b ∘ cylMap = cylMap := funext fun q => H_edge _ (defZ_cylMap q)
  change pull (N b (cylMap q)) (jac cyl (flat 4) cylMap q) = _
  rw [N, smul_pull, ← pull_mul, J, ← jac_comp _
      ((h.cd.cdAt hq).of_le (by decide)) (cd_cylMap q), he, H_edge b (defZ_cylMap q), hcyl,
    ratio_edge (defZ_cylMap q) (h.cap _ hq), ht, Real.sq_sqrt hc.le, inv_smul_smul₀ hc.ne']

end Keen

variable {T : ℝ}

lemma trim (ho : RelOpen D tube) (hs : earlySlab T ⊆ D) :
    ∃ S, RelOpen S tube ∧ earlySlab T ⊆ S ∧ S ⊆ D ∧ ∀ p ∈ S, level (p 0) ⊆ S := by
  obtain ⟨U, hU, rfl⟩ := ho.exists_open
  let I := {t : ℝ | ∀ x ∈ disk, tx t x ∈ U}
  have hi : IsOpen I :=
    isOpen_iff_mem_nhds.mpr fun _ h =>
      isCompact_disk.eventually_forall_of_forall_eventually fun x hx =>
        (continuous_fst.tx continuous_snd).continuousAt (hU.mem_nhds (h x hx))
  refine ⟨tube ∩ (fun p => p 0) ⁻¹' I,
    (RelOpen.refl _).inter_open (hi.preimage (continuous_apply 0)), ?_, ?_, ?_⟩
  · exact fun p hp =>
      ⟨hp.1, fun x hx => (hs (a := tx (p 0) x) ⟨tx_mem_tube.mpr hx, hp.2⟩).2⟩
  · exact fun p hp => ⟨hp.1, tx_sp p ▸ hp.2 _ hp.1⟩
  · rintro p hp _ ⟨x, hx, rfl⟩
    exact ⟨tx_mem_tube.mpr hx, hp.2⟩

lemma level_early (ht : t ∈ Icc 0 T) : level t ⊆ earlySlab T := by
  rintro _ ⟨_, hx, rfl⟩
  exact ⟨tx_mem_tube.mpr hx, ht⟩

-- Extend smallness to an open set of full levels, and use the jet
-- bounds there through order one, thus the geometry lemmas above
-- verify the normalized coordinates even through disk boundaries.

lemma make_chart [CurvatureAPI] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : Universe} {T : ℝ} {b : Rep}, X.Match T b →
      (∀ p ∈ earlySlab T, jnorm 1 (b - bg) p < δ) → Chart T X b (H b) (N b) := by
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop 0).and (eventually_cost 1 0)).exists
  let δ := min (1 / 8) (1 / 2 / C)
  refine ⟨δ, lt_min (by norm_num) (by positivity), ?_⟩
  intro X T b hm hs
  obtain ⟨D, hD, ht, hg, f, hf, h0⟩ := hm.slab
  have ho := b.open_iff.mp hg.isOpen
  let U := interior {p | jnorm 1 (b - bg) p < δ}
  have he : earlySlab T ⊆ D ∩ U := by
    intro p hp
    have hd := (smooth_at hg.toBasic (hD hp)).sub ((contDiff_bg ∞).contDiffAt)
    have hd' : ContinuousAt (jnorm 1 (b - bg)) p :=
      (hd.of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm
    exact ⟨hD hp, mem_interior_iff_mem_nhds.mpr (hd' (gt_mem_nhds (hs p hp)))⟩
  obtain ⟨S, hS, hTS, hs', hfull⟩ := trim (ho.inter_open isOpen_interior) he
  have hSD := hs'.trans inter_subset_left
  have hj (p) (hp : p ∈ S) : jnorm 1 (b - bg) p ≤ δ :=
    le_of_lt (by have := interior_subset (hs' hp).2; exact this)
  have hb (p) (hp : p ∈ S) : Small 1 1 (p 0) b := by
    refine ⟨fun _ hq => smooth_at hg.toBasic (hSD (hfull p hp hq)), fun q hq =>
      (hj q (hfull p hp hq)).trans (min_le_of_left_le (by norm_num))⟩
  have hn (p) (hp : p ∈ S) := hc.small (hb p hp) (fun q hq => hj q (hfull p hp hq))
    (mem_level.mpr ⟨hS.subset hp, rfl⟩)
  have hl : C * δ ≤ 1 / 2 := (le_div_iff₀' hC).mp (min_le_right ..)
  have hk : Keen b S := by
    refine ⟨⟨fun t x hp => ht.spacelike t x (hSD hp), fun p hp => ht.time p (hSD hp)⟩,
      hg.mono (hS.mono hSD ho.subset), hfull,
      fun p hp => (clock_bound ..).trans ((hj p hp).trans (min_le_left ..)),
      fun p hp => (hn p hp).1.trans hl, fun p hp => ?_⟩
    linarith [(abs_le.mp ((clock_bound ..).trans (hn p hp).2)).1]
  have hN := hk.emb.restrict subset_rfl hSD
  exact ⟨fun _ ht => hk.bij ((level_early ht).trans hTS),
    D, f, hD, ht, hg, hf, h0, S, hTS, hk.thread_N, hg.transfer hk.basic hN, hN,
    hf.comp hN hk.basic, hk.exact_edge⟩

/-! ## The action on data -/

lemma label {σ : V 3 → V 4} (w : b.wall.Local ∞ D) (s : b.wall.Slice D σ)
    (he : σ '' disk = sheet) :
    ∃ φ, DiskRelabel φ ∧ EqOn σ (tx 0 ∘ φ) disk := by
  let φ := sp ∘ σ
  have hm : MapsTo σ disk sheet := he ▸ mapsTo_image ..
  have hn : MapsTo sp sheet disk := by rintro _ ⟨_, hx, rfl⟩; rwa [sp_tx]
  have hc := (cdNear_of_cd cd_sp).comp s.cdNear hm
  have heq : EqOn σ (tx 0 ∘ φ) disk := by
    intro x hx
    obtain ⟨y, -, hy⟩ := hm hx
    change σ x = tx 0 (sp (σ x))
    rw [← hy, sp_tx]
  have hj := (s.span w).congr ((cdNear_of_cd (cd_tx 0)).comp hc (hn.comp hm)) heq.symm
  refine ⟨φ, ⟨hc, fun x hx => ?_, ⟨hn.comp hm, ?_, ?_⟩, ?_⟩, heq⟩
  · intro hz
    have hp := (hj.spacelike x hx).det_ne
    rw [Wall.first_precomp _ (cd_tx 0 _) ((hc.cdAt hx).of_le (by decide)),
      det_pull, hz, sq, zero_mul, zero_mul] at hp
    exact hp rfl
  · exact fun _ hx _ hy eq => s.injOn hx hy
      ((heq hx).trans ((congrArg (tx 0) eq).trans (heq hy).symm))
  · intro x hx
    have : tx 0 x ∈ σ '' disk := he.symm ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy, eq⟩ := this
    exact ⟨y, hy, (congrArg sp eq).trans (sp_tx ..)⟩
  · intro θ
    change sp (σ θ.1) = _
    rw [← b.cylMap_mark (s.boundary θ).2, s.mark, cylMap, sp_tx]

lemma relabel [SurfaceAPI] [DiskRelabel.API] {X : Universe} {H a} (hT : 0 ≤ T)
    (hx : X.W.Local ∞ X.U) (slice : X.W.Slice X.U X.σ)
    (h : Chart T X b H a) :
    ∃ φ, DiskRelabel φ ∧ EqOn (H ∘ tx 0) (tx 0 ∘ φ) disk ∧
      a.Germ ∧ a.data = DiskRelabel.act φ X.data := by
  obtain ⟨D, f, -, -, hw, -, h0, S, hS, ht, hw', hi, emb, -⟩ := h.chart
  have hz := left_mem_Icc.mpr hT
  have hs : sheet ⊆ S := (level_early hz).trans hS
  have hg : a.Germ :=
    ⟨⟨fun x hx => ht.spacelike _ _ (hs ⟨_, hx, rfl⟩), fun p hp => ht.time p (hs hp)⟩,
      S, hs, hw'⟩
  have s := hg.slice hs
  have he : (H ∘ tx 0) '' disk = sheet := by rw [image_comp]; exact (h.levels _ hz).image_eq
  obtain ⟨φ, hp, heq⟩ := label hw.toLocal (s.image hw'.toLocal hw.toLocal hi) he
  have hd := (s.span hw'.toLocal).imm_data hw'.toDirichlet hx.toBasic emb.toImm s.maps
  refine ⟨φ, hp, heq, hg, hd.symm.trans ((Wall.data_congr ?_).trans
    (DiskRelabel.API.data hp hx slice))⟩
  exact fun _ hz => (congrArg f (heq hz)).trans (h0 (hp.bij.mapsTo hz))

/-! ## Continuous normalization on a whole jet ball -/

lemma read_size {L : ℝ} (h : ∀ p ∈ sheet, jnorm k b p ≤ L) (hp : p ∈ sheet) :
    jnorm k b p ≤ b.size k := by
  refine le_ciSup₂ (f := fun p (_ : p ∈ sheet) => jnorm k b p) ⟨L, ?_⟩ p hp
  rintro _ hz
  obtain ⟨p, hp, rfl⟩ := mem_iUnion.mp hz
  exact h p hp

lemma on_sheet (k) (h : ∀ p ∈ sheet, ContDiffAt ℝ ∞ b p) (hp : p ∈ sheet) :
    jnorm k b p ≤ b.size k := by
  have hc : ContinuousOn (jnorm k b) sheet := fun p hp =>
    ((h p hp).of_le (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm.continuousWithinAt
  obtain ⟨L, hL⟩ := isCompact_sheet.bddAbove_image hc
  exact read_size (fun _ hp => hL (mem_image_of_mem _ hp)) hp

lemma germ_eps (k) (hb : b.Germ) (hp : p ∈ sheet) :
    jnorm k (b - bg) p ≤ b.eps k :=
  on_sheet k (fun _ h => (Tilt.cd hb h).sub (contDiff_bg _).contDiffAt) hp

lemma germ_small {B : ℝ} (hb : b.Germ) (he : b.eps k ≤ B) : Small B k 0 b :=
  ⟨fun _ h => Tilt.cd hb h, fun _ h => (germ_eps k hb h).trans he⟩

lemma near [CurvatureAPI] [SurfaceAPI] [DiskRelabel.API] [Sweep.PaneAPI] :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : Rep → Rep,
      (∀ a, Rep.Germ a → Rep.size (a - bg) 1 < δ → Exact (N a) ∧
        ∃ φ, DiskRelabel φ ∧ (N a).data = DiskRelabel.act φ a.data) ∧
      ∀ (k : ℕ) (B : ℝ), ∃ C : ℝ, ∀ a b, Rep.Germ a → Rep.Germ b →
        Rep.size (a - bg) (k + 1) ≤ B → Rep.size (b - bg) (k + 1) ≤ B →
        Rep.size (N a - N b) k ≤ C * Rep.size (a - b) (k + 1) := by
  obtain ⟨δ, hδ, chart⟩ := make_chart
  refine ⟨δ, hδ, N, fun a ha h => ?_, fun k B => ?_⟩
  · obtain ⟨U, hs, hw⟩ := ha.pane
    let X : Universe := ⟨_, a.wall, U, tx 0⟩
    have hz : earlySlab 0 = sheet := by
      ext p
      change p ∈ tube ∧ p 0 ∈ Icc 0 0 ↔ p ∈ level 0
      rw [Icc_self, mem_singleton_iff, mem_level]
    have hm : X.Match 0 a :=
      ⟨U, hz.symm ▸ hs, hw.thread, hw.toGood, id, hw.emb_id, fun _ _ => rfl⟩
    have ch := chart hm (by rw [hz]; exact fun _ hp => (germ_eps 1 ha hp).trans_lt h)
    obtain ⟨φ, hφ, -, hg, he⟩ := relabel le_rfl hw.toLocal (ha.slice hs) ch
    obtain ⟨_, _, -, -, -, -, -, S, hS, -, w, -, -, hey⟩ := ch.chart
    exact ⟨⟨hg, S, hz ▸ hS, w, hey⟩, φ, hφ, he⟩
  · obtain ⟨C, hc⟩ := (eventually_cost B k).exists
    refine ⟨C, fun a b ha hb h i => ?_⟩
    have H := hc (germ_small ha h) (germ_small hb i) (fun _ hp =>
      on_sheet _ (fun _ hp => (Tilt.cd ha hp).sub (Tilt.cd hb hp)) hp)
    have hz : (0 : V 3) ∈ disk := by simp [mem_disk]
    have h0 := (jnorm_nonneg ..).trans (H _ (mem_image_of_mem _ hz)).2
    exact ciSup_le fun _ => Real.iSup_le (fun hp => (H _ hp).2) h0

/-! ## Normalized precision -/

open Scale (tol)
variable {j n : ℕ} {R : Scale} {X : Universe}

lemma tol_pos (k : ℕ) : 0 < tol k := by unfold Scale.tol; positivity

lemma tol_one (k : ℕ) : tol k ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

lemma tol_lim : Tendsto tol atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma regime (h : R.Fits n X b) (hjn : j ≤ n) (ht : t ∈ Icc 0 R.T₀) : Small 1 j t b := by
  obtain ⟨D, hD, -, hg, -⟩ := h.chart.slab
  exact ⟨fun _ hp => smooth_at hg.toBasic (hD (level_early ht hp)),
    fun _ hp => (jnorm_mono hjn).trans ((h.small _ (level_early ht hp)).trans (tol_one _))⟩

lemma normalize [CurvatureAPI] :
    ∃ (N : Rep → Rep) (H : Rep → V 4 → V 4), ∀ k : ℕ, ∀ᶠ n in atTop,
      ∀ R : Scale, R.Good n → ∀ X b, R.Fits n X b →
        Chart R.T₀ X b (H b) (N b) ∧
        Fits k R (N b) ∧
        (R.Agrees n X b → ∀ p ∈ earlySlab R.T₀, jnorm k (N b - N R.a) p ≤ R.E ^ k) := by
  refine ⟨N, H, fun k => ?_⟩
  obtain ⟨δ, hδ, chart⟩ := make_chart
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop 0).and (eventually_cost 1 k)).exists

  -- Spend a small fraction of the exponent slack on constants.
  have hg := half_pos (tol_pos k)
  have hl := (tol_lim.rpow_const (.inr hg.le)).const_mul C
  rw [Real.zero_rpow hg.ne', mul_zero] at hl
  filter_upwards [eventually_ge_atTop (k + 1), tol_lim.eventually (gt_mem_nhds hδ),
    tol_lim.eventually (gt_mem_nhds (div_pos (tol_pos k) hC)),
    tol_lim.eventually (gt_mem_nhds hg), hl.eventually (gt_mem_nhds zero_lt_one)]
    with n hk hδ hcost ht hl
  have hcost : C * tol n ≤ tol k := (le_div_iff₀' hC).mp hcost.le
  intro R hR X b h
  have e := hR.positive
  have e1 := hR.smallEnergy.trans (tol_one _)
  refine ⟨chart h.chart (fun p hp => lt_of_le_of_lt ((jnorm_mono (by omega)).trans
    (h.small _ hp)) hδ), ?_, ?_⟩
  · have hT : 0 ≤ R.T₀ := by linarith [hR.room]
    have hem : C * R.E ^ (1 / 2 - tol n) ≤ R.E ^ (1 / 2 - tol k) := by
      have hb : C * R.E ^ (tol k / 2) ≤ 1 := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow e.le hR.smallEnergy hg.le) hC.le).trans hl.le
      calc
        _ ≤ C * R.E ^ (tol k / 2 + (1 / 2 - tol k)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge e e1 (by linarith)) hC.le
        _ ≤ _ := by
          rw [Real.rpow_add e, ← mul_assoc]
          exact mul_le_of_le_one_left (by positivity) hb

    -- Upper bound pointwise after normalization on the initial disk.
    have up {j} (hj : j ≤ k) (p) (hp : p ∈ sheet) :
        jnorm j (N b - bg) p ≤ R.E ^ (1 / 2 - tol k) := by
      have hb := regime h hk (left_mem_Icc.mpr hT)
      exact (jnorm_mono hj).trans ((hc.small hb (fun _ hp =>
        (read_size hb.size hp).trans (h.eps_upper _ hk)) hp).2.trans hem)

    -- Preserve the lower bound pointwise at the lit point.
    obtain ⟨p, hp, hr, h0, h1⟩ := h.lit
    have low {i j : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
        jnorm i (b - bg) p ≤ (N b).eps j := by
      rw [← jnorm_congr ((N_core b hr).sub (.refl _ _))]
      exact (jnorm_mono hi).trans (read_size (up hj) hp)

    constructor
    · intro q hq
      exact (hc.small (regime h hk hq.2)
        (fun _ hp => (jnorm_mono hk).trans (h.small _ (level_early hq.2 hp)))
        (mem_level.mpr ⟨hq.1, rfl⟩)).2.trans hcost
    · intro j hj
      exact le_trans (Real.rpow_le_rpow_of_exponent_ge e e1 (by linarith))
        (h0.trans (low (Nat.zero_le j) hj))
    · intro j hj
      exact ciSup_le fun q => Real.iSup_le (up hj q) (by positivity)
    · intro j hj hpos
      exact (Nat.cast_le.mpr (Nat.le_of_succ_le hk)).trans (h1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (jnorm_nonneg ..) (low hpos hj) _) hT))

  · intro ha p hp
    have hn := hc (regime h hk hp.2) (regime hR.toFits hk hp.2)
      (fun _ hx => (jnorm_mono hk).trans (ha.metric _ (level_early hp.2 hx)))
      p (mem_level.mpr ⟨hp.1, rfl⟩)
    calc
      _ ≤ C * R.E ^ n := hn.2
      _ ≤ C * R.E ^ (k + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one e.le e1 hk) hC.le
      _ ≤ _ := by
        rw [pow_succ', ← mul_assoc]
        exact mul_le_of_le_one_left (by positivity)
          ((mul_le_mul_of_nonneg_left hR.smallEnergy hC.le).trans (hcost.trans (tol_one _)))

end

/-! ## Choosing a single gauge

Energies separate by index; comparisons and relabelings record this
energy band on the data. Thus any datum used, even modulo relabelings,
occurs at only one index. Choose any occurrence, prioritizing the
reference gauge. At a fixed index this choice works across all uses,
by MG isomorphism transfer.
-/

section
variable {R : Scale} {X Y : Universe} {n : ℕ} {b : Rep}

lemma ref_agrees (h : R.Good n) : R.Agrees n R.ref R.a := by
  have e := pow_nonneg h.positive.le n
  refine ⟨h.toFits, fun p _ => ?_, fun q _ => ?_, ?_⟩
  · rwa [sub_self, jnorm_zero_fun]
  · have hz : cyl.inChart 0 (cyl.chart q) = 0 := funext fun _ => zero_pull _
    rwa [sub_self, stressSize, hz, jnorm_zero_fun]
  · rwa [sub_self, norm_zero]

lemma band (h : R.Good n) (hn : 2 ≤ n) (hx : R.Comp n X) :
    |abs X.data.charges.1 - R.E| ≤ R.E / 4 := by
  obtain ⟨_, hx⟩ := hx
  have hs : R.E ≤ 4⁻¹ :=
    h.smallEnergy.trans (inv_anti₀ (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)]))
  exact (abs_abs_sub_abs_le_abs_sub ..).trans <| (norm_fst_le _).trans <| hx.charge.trans <|
    (pow_le_pow_of_le_one h.positive.le (by linarith) hn).trans (by
      rw [sq, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hs h.positive.le)

-- To Y (after possible relabeling), transfer the comparison chart
-- of X by isomorphism. For claims in marked coordinates alone there
-- is nothing to transfer: just use Y’s own comparison.

lemma convey [Lor.PathCalc] [Wall.FullAPI] [DiskRelabel.API] (hx : R.Agrees n X b)
    (hy : R.Comp n Y) {φ} (hp : DiskRelabel φ) (he : DiskRelabel.act φ Y.data = X.data) :
    R.Agrees n { Y with σ := Y.σ ∘ φ } b := by
  obtain ⟨_, hy⟩ := hy
  let Z : Universe := { Y with σ := Y.σ ∘ φ }
  have hz : Z.MG := DiskRelabel.API.mg (σ := Y.σ) (φ := φ) hp hy.mg
  have hd : Z.data = X.data :=
    (DiskRelabel.API.data hp hy.mg.toLocal hy.mg.slice).trans he
  obtain ⟨f, hf, h0, hu⟩ := hx.mg.iso hz hd.symm
  change R.Agrees _ Z _
  refine { hx with
    mg := hz
    admissible := hd.symm ▸ hx.admissible
    chart := ?_
    wall := hy.wall
    small_stress := hy.small_stress
    stress := hy.stress
    charge := hd.symm ▸ hx.charge
    early := ?_
    reach := ?_ }
  · obtain ⟨D, hD, ht, hg, i, hi, hi0⟩ := hx.chart.slab
    exact ⟨D, hD, ht, hg, f ∘ i, hf.comp hi hg.toBasic,
      fun _ ha => (congrArg f (hi0 ha)).trans (h0 ha)⟩
  · intro D hD hg i hi x hxx
    have : Nonempty X.M := ⟨X.σ 0⟩
    obtain ⟨r, hr, hr0⟩ := hf.exists_inverse hx.mg.toBasic hz.toBasic
    have hi0 := hr0.rightInvOn_image
    rw [hu] at hr hi0
    have hd : x ∈ D := hD ⟨hxx.1, hxx.2.1, by linarith [hxx.2.1, hxx.2.2]⟩
    obtain ⟨y, hy, ht, hc⟩ := hx.early D hD hg _ (hr.comp hi hg.toBasic) x hxx
    refine ⟨_, hf.face hy, ?_, ?_⟩
    · have e : Z.mark (f y) = X.mark y := hf.mark hy
      rwa [e]
    · rw [← hi0 (hi.maps hg.toBasic hd)]
      exact hf.map_chron hx.mg.toBasic hz.toBasic hc
  · rintro _ ⟨_, ha, rfl⟩
    exact hy.reach _ ⟨_, hp.bij.mapsTo ha, rfl⟩

lemma same_band (rs : ℕ → Scale)
    (good : ∀ n, (rs n).Good (n + 1)) (sep : ∀ n, (rs (n + 1)).E < (rs n).E / 2)
    {m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hx : (rs n).Comp (n + 1) X)
    (hy : (rs m).Comp (m + 1) Y) (he : X.data.charges = Y.data.charges) : n = m := by
  have mono : Antitone fun n => (rs n).E :=
    antitone_nat_of_succ_le fun n => (sep n).le.trans (half_le_self (good n).positive.le)
  have i := abs_le.mp (band (good _) (by omega) hx)
  have j := abs_le.mp (band (good _) (by omega) hy)
  rw [he] at i
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · linarith [mono (show n + 1 ≤ m from h), sep n, (good n).positive]
  · linarith [mono (show m + 1 ≤ n from h), sep m, (good m).positive]

end

lemma selectOne [Lor.PathCalc] [Wall.FullAPI] [DiskRelabel.API] (R : ℕ → Scale)
    (good : ∀ n, (R n).Good (n + 1)) (sep : ∀ n, (R (n + 1)).E < (R n).E / 2)
    (S : Set IData)
    (orbit : ∀ a ∈ S, a.Admissible → ∀ d ∈ S, d.Admissible →
      ∃ φ, DiskRelabel φ ∧ DiskRelabel.act φ d = a) :
    ∃ b, ∀ n ≥ 1, ((R n).ref.data ∈ S → b = (R n).a) ∧
      ∀ X : Universe, X.data ∈ S → (R n).Comp (n + 1) X →
        ∃ φ, DiskRelabel φ ∧ (S.Subsingleton → φ = id) ∧
          (R n).Agrees (n + 1) { X with σ := X.σ ∘ φ } b := by
  have rc n : (R n).Comp (n + 1) (R n).ref := ⟨_, ref_agrees (good n)⟩
  by_cases! h : ¬ ∃ n ≥ 1, ∃ X : Universe, X.data ∈ S ∧ (R n).Comp (n + 1) X
  · exact ⟨0, fun n hn => ⟨fun hs => (h ⟨n, hn, _, hs, rc n⟩).elim,
      fun X hs hc => (h ⟨n, hn, X, hs, hc⟩).elim⟩⟩
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨X, b, hxS, hx, hb⟩ :
      ∃ X : Universe, ∃ b, X.data ∈ S ∧ (R n).Agrees (n + 1) X b ∧
        ((R n).ref.data ∈ S → b = (R n).a) := by
    by_cases hr : (R n).ref.data ∈ S
    · exact ⟨_, _, hr, ref_agrees (good n), fun _ => rfl⟩
    · obtain ⟨_, hxS, _, hx⟩ := h
      exact ⟨_, _, hxS, hx, fun hs => (hr hs).elim⟩
  refine ⟨b, fun m hm => ?_⟩
  have all (Y : Universe) (hyS : Y.data ∈ S) (hy : (R m).Comp (m + 1) Y) :
      n = m ∧ ∃ φ, DiskRelabel φ ∧ (S.Subsingleton → φ = id) ∧
        (R m).Agrees (m + 1) { Y with σ := Y.σ ∘ φ } b := by
    have ad := hy.choose_spec.admissible
    obtain ⟨φ, hp, hh, he⟩ :
        ∃ φ, DiskRelabel φ ∧ (S.Subsingleton → φ = id) ∧
          DiskRelabel.act φ Y.data = X.data := by
      by_cases ss : S.Subsingleton
      · have hp := DiskRelabel.API.refl
        exact ⟨_, hp, fun _ => rfl,
          (DiskRelabel.API.act_self hp ad (fun _ _ => rfl)).trans (ss hyS hxS)⟩
      · obtain ⟨φ, hp, he⟩ := orbit _ hxS hx.admissible _ hyS ad
        exact ⟨φ, hp, fun hs => (ss hs).elim, he⟩
    have hc := DiskRelabel.API.charges hp ad
    rw [he] at hc
    obtain rfl := same_band R good sep hn hm ⟨b, hx⟩ hy hc
    exact ⟨rfl, φ, hp, hh, convey hx hy hp he⟩
  refine ⟨fun hr => ?_, fun Y hyS hy => (all Y hyS hy).2⟩
  obtain rfl := (all _ hr (rc m)).1
  exact hb hr

/-! ## Grade as a limiting scalar curvature -/

-- Limsup as one escapes compact sets = the largest boundary value.

lemma compact_max {X : Type} [TopologicalSpace X] [T2Space X]
    {K U : Set X} (hK : IsCompact K) (hU : closure U = K)
    {f : X → ℝ} (hf : ContinuousOn f K) {b : ℝ}
    (h : ∀ x ∈ K \ U, f x ≤ b) (he : ∃ x ∈ K \ U, b ≤ f x) :
    limsup (fun x : U => f x) (cocompact _) = b := by
  have sub : U ⊆ K := hU ▸ subset_closure
  have major (r : ℝ) (hr : b < r) : ∀ᶠ x : U in cocompact _, f x ≤ r := by
    refine mem_cocompact.mpr ⟨Subtype.val ⁻¹' (K ∩ f ⁻¹' Ici r), ?_,
      fun x hx => show f x ≤ r from not_lt.mp (fun h => hx ⟨sub x.property, h.le⟩)⟩
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hK.of_isClosed_subset
        (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici) inter_subset_left
    · rw [Subtype.range_val]
      exact fun x hx => by_contra fun hn => hr.not_ge (le_trans hx.2 (h x ⟨hx.1, hn⟩))
  obtain ⟨r, hr⟩ := exists_gt b
  change sInf {r | ∀ᶠ x : U in cocompact _, f x ≤ r} = b
  refine IsGLB.csInf_eq ⟨?_, fun s hs => le_of_forall_gt_imp_ge_of_dense
    fun t ht => hs (major t ht)⟩ ⟨_, major r hr⟩
  intro s hs
  obtain ⟨x, hx, he⟩ := he
  obtain ⟨C, hC, hc⟩ := mem_cocompact.mp hs
  have : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU.symm ▸ hx.1)
  refine he.trans (le_of_tendsto ((hf x hx.1).mono sub) ?_)
  have no : x ∈ (Subtype.val '' C)ᶜ := by rintro ⟨x, -, rfl⟩; exact hx.2 x.property
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((hC.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds no)] with y hy hn
  exact hc (a := ⟨y, hy⟩) fun h => hn ⟨_, h, rfl⟩

lemma snz (v : sph 2) : v.1 ≠ 0 :=
  rad_pos_iff.mp (by rw [rad, v.property]; simp)

lemma cauchy {g : Mat 3 3} (hg : g.PosDef) (x : V 3) (v : sph 2) :
    (x ⬝ᵥ v.1)^2 / bil g v.1 v.1 ≤ bil g⁻¹ x x := by
  have h : discrim (bil g v.1 v.1) (2 * (x ⬝ᵥ v.1)) (bil g⁻¹ x x) ≤ 0 := by
    refine discrim_le_zero fun r => (hg.bil_nonneg (r • v.1 + g⁻¹ *ᵥ x)).trans (le_of_eq ?_)
    rw [bil_add_left, bil_add_right, bil_add_right, bil_raise hg.isSymm hg.det_ne,
      bil_raise_left hg.isSymm hg.det_ne, bil_raise_right hg.det_ne,
      dotProduct_smul, smul_eq_mul, bil_smul_smul]
    ring
  unfold discrim at h
  exact (div_le_iff₀ (hg.bil_pos (snz v))).mpr (by linarith)

lemma attained {g : Mat 3 3} (hg : g.PosDef) {x : V 3} (hx : x ≠ 0) :
    ∃ v : sph 2, (x ⬝ᵥ v.1)^2 / bil g v.1 v.1 = bil g⁻¹ x x := by
  have hn : g⁻¹ *ᵥ x ≠ 0 := fun h => (hg.inv.bil_pos hx).ne' (by rw [bil, h, dotProduct_zero])
  let v : sph 2 := ⟨_, by rw [← rad_sq, rad_dir hn, one_pow]⟩
  refine ⟨v, (div_eq_iff (hg.bil_pos (snz v)).ne').mpr ?_⟩
  dsimp [v, dir]
  rw [dotProduct_smul, smul_eq_mul, bil_smul_smul, bil_raise hg.isSymm hg.det_ne, bil]
  ring

section Grade
open Ext Ext.EE Cal

def bar (a : Rep) (x : V 3) := sliceMetric (a (tx 0 x))

variable {a : Rep} {x : V 3}

lemma bar_pos (ha : a.Germ) (hx : x ∈ disk) : (bar a x).PosDef := by
  simpa only [first_tx] using! ha.spacelike x hx

lemma bar_metric (ha : a.Germ) (hx : x ∈ disk) : Spot.IsMetricAt (bar a) x := by
  obtain ⟨_, hs, hw⟩ := ha.solution
  obtain ⟨O, ho, h⟩ := hw.regularNear
  have ht : ContDiff ℝ ∞ (tx (n := 3) 0) := contDiff_const.tx contDiff_id
  have hn : ∀ᶠ y in 𝓝 x, tx 0 y ∈ O :=
    ht.continuous.continuousAt (h.isOpen.mem_nhds (ho (hs ⟨x, hx, rfl⟩)))
  refine ⟨niceM_real.mpr (hn.mono fun y hy => ?_), hn.mono fun y hy => ?_, (bar_pos ha hx).det_ne⟩
  · exact contDiffAt_matrix.mpr fun i j => contDiffAt_matrix.mp
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).comp y ht.contDiffAt) i.succ j.succ
  · exact (h.good _ hy).isSymm.submatrix _

def z (x : V 3) := defZ (tx 0 x)

lemma z_factor : z = fun x => sph.factor x - 1 := funext fun x => by rw [z, defZ, sp_tx]

lemma nice_z : nice z x := by
  rw [z_factor]
  exact nice_real.mpr (Eventually.of_forall fun _ =>
    ((sph.contDiff_factor ∞).sub contDiff_const).contDiffAt)

lemma nz (hx : x ∈ interior disk) : 0 < z x :=
  defZ_pos.mpr (by rwa [sp_tx])

lemma h_bar (a : Rep) : EqOn a.data.h (Spot.scale z (bar a)) (interior disk) := by
  intro x hx
  simp only [Rep.data, Wall.data, indicator_of_mem hx, first_tx, Lor.mat, Wall.g, Cone.scale_g]
  rw [ite_eq_left (show 0 < a.wall.Ω _ from nz hx), Spot.scale, inv_pow]
  rfl

lemma h_metric (ha : a.Germ) (hx : x ∈ interior disk) :
    Spot.IsMetricAt (Spot.scale z (bar a)) x :=
  (bar_metric ha (interior_subset hx)).scale nice_z (nz hx).ne'

lemma phys_metric [Sweep.CompatibleAPI] {d : IData} (hd : d.Admissible) (hx : x ∈ interior disk) :
    Coord.IsMetricAt ∞ d.h x := by
  obtain ⟨a, ha, rfl⟩ := hd.exists_germ
  exact (h_metric ha hx).real.congr ((h_bar a).eventuallyEq_of_mem (isOpen_interior.mem_nhds hx))

/-- The scalar-curvature observable, in compactified form. -/
def obs (g : V 3 → Mat 3 3) (x : V 3) :=
  bil (g x)⁻¹ (Spot.ds z x) (Spot.ds z x) -
    (z x ^ 2 * Spot.scalar g x + 4 * z x * EE.pair (g x)⁻¹ (Spot.hess g z x)) / 6

lemma conformal [EE.Theory] {g : V 3 → Mat 3 3} (hg : Spot.IsMetricAt g x)
    (hn : z x ≠ 0) :
    -Spot.scalar (Spot.scale z g) x / 6 = obs g x := by
  have tr (h : V 3 → Mat 3 3) : Spot.scalar h x = EE.pair (h x)⁻¹ (Spot.ricci h x) := rfl
  rw [obs, tr, tr, Spot.inv_scale hn, smul_pair, ← pair_smul,
    Spot.ricci_conformal nice_z hn hg, Spot.conformalTerm, Spot.half_real, bil]
  simp only [EE.pair_add, pair_sub, pair_smul, hg.isMetric.pair_inv_self, Fintype.card_fin,
    Nat.cast_ofNat]
  ring

lemma nice_obs {g : V 3 → Mat 3 3} (hg : Spot.IsMetricAt g x) : nice (obs g) x := by
  have hd : niceV (Spot.ds z) x := nice_z.diff
  have hu := hg.nice.inv hg.det_ne
  have hp : nice (fun y => EE.pair (g y)⁻¹ (Spot.hess g z y)) x := by
    unfold EE.pair
    exact nice_sum fun i => nice_sum fun j => (hu i j).mul (hg.nice_hess nice_z i j)
  exact (hd.dot (hu.mulVec hd)).sub ((((nice_z.pow 2).mul hg.nice_scalar).add
    (((nice_const 4).mul nice_z).mul hp)).div (nice_const 6) (by norm_num))

lemma obs_edge (g : V 3 → Mat 3 3) (hx : x ⬝ᵥ x = 1) :
    obs g x = bil (g x)⁻¹ x x := by
  have hf : sph.factor x = 1 := by rw [sph.factor, hx]; norm_num
  have hz : z x = 0 := by simp only [z_factor, hf, sub_self]
  have hd : Spot.ds z x = -x := by
    funext i
    change fderiv ℝ z x (Pi.single i 1) = -x i
    rw [z_factor, fderiv_sub_const, sph.fderiv_factor, hf, one_pow, one_mul, dotProduct_single_one]
  simp [obs, hz, hd, bil_neg_left, bil_neg_right]

lemma edge : x ∈ disk \ interior disk ↔ x ⬝ᵥ x = 1 := by
  rw [Set.mem_sdiff, mem_disk, mem_interior_disk, not_lt, le_antisymm_iff.symm, rad_eq_one]

lemma score_eq (a : Rep) (x v : sph 2) :
    Tilt.score a (x, v) = (x.1 ⬝ᵥ v.1)^2 / bil (bar a x.1) v.1 v.1 := by
  rw [bar, bil_sliceMetric]
  rfl

lemma grade_scalar [EE.Theory] [Sweep.CompatibleAPI] {d : IData} (hd : d.Admissible) :
    d.grade = limsup (fun x : interior disk => -Coord.scalar d.h x / 6) (cocompact _) := by
  obtain ⟨a, ha, rfl⟩ := hd.exists_germ
  have e (x : interior disk) : -Coord.scalar a.data.h x / 6 = obs (bar a) x := by
    have hm := h_metric ha x.property
    rw [Coord.scalar_congr ((h_bar a).eventuallyEq_of_mem
      (isOpen_interior.mem_nhds x.property)), ← Spot.scalar_real hm.nice hm.det_ne]
    exact conformal (bar_metric ha (interior_subset x.property)) (nz x.property).ne'
  rw [funext e]
  refine (compact_max isCompact_disk closure_interior_disk ?_ ?_ ?_).symm
  · intro x hx
    exact (nice_real.mp (nice_obs (bar_metric ha hx))).continuousAt.continuousWithinAt
  · intro x hx
    have he := edge.mp hx
    obtain ⟨v, hv⟩ := attained (bar_pos ha hx.1) (snz ⟨x, he⟩)
    rw [obs_edge _ he, ← hv, ← score_eq]
    exact Tilt.lower ha _
  · obtain ⟨⟨x, v⟩, he⟩ := Tilt.best ha
    have hx := edge.mpr x.property
    refine ⟨_, hx, ?_⟩
    rw [obs_edge _ x.property, ← he, score_eq]
    exact cauchy (bar_pos ha hx.1) _ _

variable [EE.Theory] [Sweep.CompatibleAPI] [CurvatureAPI]

lemma grade_isometry {a b : IData} {φ}
    (ha : a.Admissible) (hb : b.Admissible) (hf : ContDiffOn ℝ ∞ φ (interior disk))
    (h : BijOn φ (interior disk) (interior disk))
    (he : EqOn b.h (Coord.pullback φ a.h) (interior disk)) : b.grade = a.grade := by
  have hd x (hx : x ∈ interior disk) : (jacmat φ x).det ≠ 0 := by
    intro hz
    apply (phys_metric hb hx).det_ne
    rw [he hx, Coord.pullback, det_pull, hz, zero_pow (by decide), zero_mul]
  obtain ⟨f, rfl, hs, -⟩ := (cdOn_flat_iff.mpr hf).inverse (by decide) isOpen_interior
    (fun x hx => by rw [jac_flat]; exact hd x hx) h.injOn
  let e := f.homeomorphOfImageSubsetSource hs.subset h.image_eq
  have eq : (fun x : interior disk => -Coord.scalar b.h x / 6) =
      (fun x : interior disk => -Coord.scalar a.h x / 6) ∘ e := by
    funext x
    have ho := isOpen_interior.mem_nhds x.property
    have hm := phys_metric ha (h.mapsTo x.property)
    rw [Coord.scalar_congr (he.eventuallyEq_of_mem ho), (hm.of_le
      (by decide)).scalar_pullback ((hf.contDiffAt ho).of_le (by decide)) (hd x x.property)]
    rfl
  rw [grade_scalar hb, eq, limsup_comp, e.map_cocompact, grade_scalar ha]

lemma grade_relabel [DiskRelabel.API] {d : IData} {φ} (hd : d.Admissible) (h : DiskRelabel φ) :
    (DiskRelabel.act φ d).grade = d.grade := by
  refine grade_isometry hd (DiskRelabel.API.admissible h hd)
    ((cdOn_flat_iff.mp h.cd.cdOn).mono interior_subset) (DiskRelabel.API.inside h) ?_
  intro x hx
  simp only [DiskRelabel.act, indicator_of_mem hx, Mfd.pullback_flat]

end Grade

public theorem solution [CurvatureAPI] [SurfaceAPI] [Lor.PathCalc] [Wall.FullAPI]
    [Sweep.PaneAPI] [Sweep.CompatibleAPI] [DiskRelabel.API] [Ext.EE.Theory] : API where
  near := near
  normalize := normalize
  action := inferInstance
  relabel h hx := relabel h hx.toLocal hx.slice
  grade_scalar := grade_scalar
  grade_isometry := grade_isometry
  grade_relabel := grade_relabel
  selectOne := selectOne

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Hour.solution

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hour
