module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.More
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSteps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport

-- internal

/-!
# Gabor window facts

Elementary geometry and counts for the tiling; smoothness, overlap
and localization of the windows. Includes uniform bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff

open Torus
open scoped Real

variable {d : ℕ} (g : Grid d)

theorem of_N_ge (r : X d) (i : Fin d) : r i ≤ ((of r).N i : ℝ) := /-impl-/ by
  simp only [of, Nat.cast_max, Nat.cast_ofNat]
  exact (Nat.le_ceil _).trans (le_max_right ..)

theorem of_N_le (r : X d) (i : Fin d) : ((of r).N i : ℝ) ≤ max 4 (r i + 1) := /-impl-/ by
  simp only [of, Nat.cast_max, Nat.cast_ofNat]
  refine max_le (le_max_left ..) ?_
  rcases le_total (r i) 0 with h | h
  · rw [Nat.ceil_eq_zero.mpr h]
    exact le_trans (by norm_num) (le_max_left ..)
  · exact (Nat.ceil_lt_add_one h).le.trans (le_max_right ..)

theorem card_cell : Fintype.card g.Cell = ∏ i, g.N i := /-impl-/ by
  simp [Cell]

-- begin internal

private theorem pos (i : Fin d) : (0 : ℝ) < g.N i := by exact_mod_cast g.N_pos i

private theorem box_Icc (x : X d) (r : ℝ) :
    g.box x r = Set.Icc (fun i => x i - 2 * π * r / g.N i) (fun i => x i + 2 * π * r / g.N i) := by
  ext y
  change (∀ i, _) ↔ (∀ i : Fin d, _ ≤ y i) ∧ (∀ i : Fin d, y i ≤ _)
  rw [← forall_and]
  refine forall_congr' fun i => ?_
  rw [← le_div_iff₀' (g.pos i), abs_sub_le_iff, sub_le_iff_le_add', sub_le_comm,
    and_comm]

-- end internal

theorem center_bounds (c : g.Cell) (i : Fin d) :
    |g.center c i| ≤ π - π / g.N i := /-impl-/ by
  have hn := g.pos i
  have hc : (c i : ℝ) + 1 ≤ g.N i := by exact_mod_cast (c i).isLt
  unfold center
  apply abs_le.mpr
  constructor <;> field_simp <;> linarith [show (0 : ℝ) ≤ c i by positivity]

theorem center_mem_cube (c : g.Cell) : g.center c ∈ cube d := /-impl-/ by
  intro i
  have hn := g.pos i
  have h := abs_lt.mp ((g.center_bounds c i).trans_lt (sub_lt_self _ (by positivity)))
  exact ⟨h.1, h.2.le⟩

theorem isCompact_box (x : X d) (r : ℝ) : IsCompact (g.box x r) := /-impl-/ by
  rw [box_Icc]
  exact isCompact_Icc

theorem volume_real_box (x : X d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (g.box x r) = (4 * π * r) ^ d / Fintype.card g.Cell := /-impl-/ by
  rw [box_Icc, measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod, card_cell,
    Nat.cast_prod]
  conv_rhs =>
    rw [show (4 * π * r) ^ d = ∏ _ : Fin d, (4 * π * r) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show _ - (x i - _) = 4 * π * r / g.N i by ring, ENNReal.toReal_ofReal (by positivity)]

theorem box_mono (x : X d) {r s : ℝ} (h : r ≤ s) : g.box x r ⊆ g.box x s := /-impl-/
  fun _ hx i => (hx i).trans (by gcongr)

theorem box_self (x : X d) {r : ℝ} (hr : 0 ≤ r) : x ∈ g.box x r := /-impl-/ by
  intro i
  simp only [sub_self, abs_zero, mul_zero]
  positivity

theorem box_symm {x y : X d} {r : ℝ} (h : y ∈ g.box x r) : x ∈ g.box y r := /-impl-/ by
  intro i
  rw [abs_sub_comm]
  exact h i

theorem box_trans {x y z : X d} {r s : ℝ} (h : y ∈ g.box x r) (h' : z ∈ g.box y s) :
    z ∈ g.box x (r + s) := /-impl-/ by
  intro i
  rw [mul_add, add_comm]
  refine le_trans ?_ (add_le_add (h' i) (h i))
  rw [← mul_add]
  gcongr
  exact abs_sub_le ..

theorem box_one_no_alias (x : X d) {y : X d} {k : Z d}
    (h : y ∈ g.box x 1) (h' : y + step k ∈ g.box x 1) : k = 0 := /-impl-/ by
  by_contra hk
  have : ‖step k‖ ≤ π := by
    refine (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i => ?_
    have hd := g.box_trans (g.box_symm h) h' i
    rw [Pi.add_apply, add_sub_cancel_left] at hd
    have hn : (4 : ℝ) ≤ g.N i := by exact_mod_cast g.four_le i
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (step k i)]
  linarith [norm_step_ge hk, Real.pi_pos]

-- begin internal
-- Here the second component of the index is **not** frequency:
-- we enumerate centers of all period translates.

private def enumerate : g.Idx ≃ Z d :=
  (Equiv.prodComm ..).trans (((Equiv.arrowProdEquivProdArrow ..).symm).trans
    (Equiv.piCongrRight fun i => (Int.divModEquiv (g.N i)).symm))

private def coord (x : X d) : X d :=
  fun i => (g.N i : ℝ) / (2 * π) * (x i + π) - 1 / 2

private theorem coord_sub (x : X d) (c : g.Cell) (k : Z d) (i : Fin d) :
    g.coord x i - lat (g.enumerate (c, k)) i =
      (g.N i : ℝ) / (2 * π) * (x i - (g.center c + step k) i) := by
  have h : g.enumerate (c, k) i = k i * g.N i + (c i : ℕ) :=
    Int.divModEquiv_symm_apply (g.N i) (k i, c i)
  have := g.pos i
  rw [lat_apply, h, Pi.add_apply, step_apply]
  unfold coord center
  push_cast
  field_simp
  ring

private theorem card_prod (s : Finset g.Idx) :
    (s.card : ℝ) ≤ (s.image Prod.fst).card * (s.image Prod.snd).card := by
  norm_cast
  rw [← Finset.card_product]
  exact Finset.card_le_card fun t ht => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ ht⟩

-- end internal

/-- Number of cells with centers in a box (mod periods). -/
theorem card_center_box (x : X d) {r : ℝ} (hr : 0 ≤ r) (s : Finset g.Cell)
    (hs : ∀ c ∈ s, g.center c ∈ orbit (g.box x r)) :
    (s.card : ℝ) ≤ (1 + 2 * r) ^ d := /-impl-/ by
  simp only [orbit, Set.mem_ofPred_eq] at hs
  choose! k hk using hs
  let e : g.Cell ↪ Z d :=
    ⟨fun c => g.enumerate (c, k c), fun _ _ h => congrArg Prod.fst (g.enumerate.injective h)⟩
  rw [← Finset.card_map (f := e), add_comm]
  apply card_lat hr (g.coord x)
  simp only [Finset.mem_map, forall_exists_index, and_imp]
  rintro _ c hc rfl
  rw [norm_sub_rev, pi_norm_le_iff_of_nonneg hr]
  intro i
  rw [Pi.sub_apply, show e c = g.enumerate (c, k c) from rfl, coord_sub, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (g.N i : ℝ) / (2 * π)), div_mul_eq_mul_div]
  exact (div_le_iff₀' (by positivity)).mpr (g.box_symm (hk c hc) i)

/-- Counting tiles near a point (positional box and a frequency box). -/
theorem card_tiles (x ξ : X d) {r : ℝ} (hr : 0 ≤ r) (R : X d)
    (hR : ∀ i, 0 ≤ R i) (s : Finset g.Idx)
    (hx : ∀ t ∈ s, g.center t.1 ∈ orbit (g.box x r))
    (hξ : ∀ t ∈ s, ∀ i, |lat t.2 i - ξ i| ≤ R i) :
    (s.card : ℝ) ≤ (1 + 2 * r) ^ d * ∏ i, (1 + 2 * R i) := /-impl-/ by
  refine (g.card_prod s).trans (mul_le_mul (g.card_center_box x hr _ ?_)
    (card_lat_rect ξ R hR _ ?_) (by positivity) (by positivity))
  · intro _ h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact hx t ht
  · intro _ h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact hξ t ht

@[simp]
theorem mem_through (t : g.Idx) (R : ℝ) : t ∈ g.through R ↔ len (lat t.2) ≤ R := /-impl-/ by
  have h : {u : g.Idx | len (lat u.2) ≤ R}.Finite := by
    apply ((Set.finite_univ (α := g.Cell)).prod (finite_lat R 0)).subset
    intro u hu
    refine ⟨Set.mem_univ _, ?_⟩
    change ‖lat u.2 - 0‖ ≤ R
    rw [sub_zero]
    exact (norm_le_len _).trans hu
  simp [through, h]

theorem card_through {R : ℝ} (hR : 0 ≤ R) :
    ((g.through R).card : ℝ) ≤ Fintype.card g.Cell * (1 + 2 * R) ^ d := /-impl-/ by
  rw [add_comm]
  refine (g.card_prod _).trans (mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ _))
    (card_lat hR 0 _ ?_) (by positivity) (by positivity))
  intro _ hk
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
  rw [sub_zero]
  exact (norm_le_len _).trans ((g.mem_through _ _).mp ht)

-- begin internal
-- Construct the 1D bump profile, with exact normalization of the sum of squares.

private def span2 (x : ℝ) := Finset.Icc ⌈x - 2⌉ ⌊x + 2⌋

private lemma span2_mem {x y : ℝ} (h : |y - x| < 1) {k : ℤ} (hk : |y - k| < 1) :
    k ∈ span2 x := by
  rw [span2, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rw [abs_lt] at h hk
  constructor <;> linarith

private def raw (x : ℝ) : ℝ := expNegInvGlue (1 - x ^ 2)
private def denom (x : ℝ) : ℝ := ∑' k : ℤ, raw (x + k) ^ 2

private lemma gen_eq : gen = fun x => raw x / √(denom x) := by
  funext x
  simp [gen, denom, raw, expNegInvGlue, ← not_lt]

private lemma raw_zero {x : ℝ} (h : 1 ≤ |x|) : raw x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs x])

private lemma denom_local {x y : ℝ} (h : |y - x| < 1) :
    denom y = ∑ k ∈ span2 x, raw (y - k) ^ 2 := by
  rw [denom, ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply, Int.cast_neg, ← sub_eq_add_neg]
  apply tsum_eq_sum
  intro k hk
  rw [raw_zero (le_of_not_gt fun h' => hk (span2_mem h h'))]
  norm_num

private lemma denom_pos (x : ℝ) : 0 < denom x := by
  rw [denom_local (x := x) (by simp)]
  have hr : |x - ⌊x⌋| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    exact Int.fract_lt_one x
  have hp : 0 < raw (x - ⌊x⌋) := expNegInvGlue.pos_of_pos
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr hr))
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⌊x⌋, span2_mem (by simp) hr, by positivity⟩

private lemma denom_sub (x : ℝ) (k : ℤ) : denom (x - k) = denom x := by
  unfold denom
  rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [show Equiv.addRight k i = i + k from rfl, Int.cast_add]
  ring_nf

private lemma gen_sq (x : ℝ) : ∑ k ∈ span2 x, gen (x - k) ^ 2 = 1 := by
  simp only [gen_eq, div_pow, denom_sub, Real.sq_sqrt (denom_pos x).le]
  rw [← Finset.sum_div, ← denom_local (by simp), div_self (denom_pos x).ne']

private lemma gen_small {x : ℝ} (h : gen x ≠ 0) : |x| < 1 := by
  by_contra! hh
  exact h (by simp [gen_eq, raw_zero hh])

private lemma gen_smooth : ContDiff ℝ ∞ gen := by
  have hr : ContDiff ℝ ∞ raw := expNegInvGlue.contDiff.comp (by fun_prop)
  have hd : ContDiff ℝ ∞ denom := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have : ContDiff ℝ ∞ (fun y => ∑ k ∈ span2 x, raw (y - k) ^ 2) := by fun_prop
    apply this.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
    exact denom_local (by rwa [← Real.dist_eq])
  rw [gen_eq]
  exact hr.div (hd.sqrt fun x => (denom_pos x).ne') fun x => (Real.sqrt_pos.mpr (denom_pos x)).ne'

private lemma complex_tsupp (f : X d → ℝ) :
    tsupport (fun x => (f x : ℂ)) ⊆ tsupport f :=
  closure_mono fun _ h h0 => h (by simp [h0])

-- end internal

theorem bump_smooth (c : g.Cell) : ContDiff ℝ ∞ (g.bump c) := /-impl-/ by
  unfold bump
  have := gen_smooth
  fun_prop

theorem bump_nonneg (c : g.Cell) (x : X d) : 0 ≤ g.bump c x := /-impl-/ by
  refine Finset.prod_nonneg fun _ _ => ?_
  rw [gen_eq]
  exact div_nonneg (expNegInvGlue.nonneg _) (Real.sqrt_nonneg _)

theorem bump_tsupp (c : g.Cell) :
    tsupport (g.bump c) ⊆ g.box (g.center c) 1 := /-impl-/ by
  refine closure_minimal ?_ (g.isCompact_box ..).isClosed
  intro x hx i
  change g.bump c x ≠ 0 at hx
  have h := (gen_small (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))).le
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (g.N i : ℝ) / (2 * π)),
    div_mul_eq_mul_div] at h
  exact (div_le_iff₀' (by positivity)).mp h

theorem bump_compact (c : g.Cell) : HasCompactSupport (g.bump c) := /-impl-/ by
  exact (g.isCompact_box ..).of_isClosed_subset (isClosed_tsupport _) (g.bump_tsupp _)

theorem euAtom_smooth (t : g.Idx) : ContDiff ℝ ∞ (g.euAtom t) := /-impl-/ by
  exact (contDiff_wave_right _).mul (Complex.ofRealCLM.contDiff.comp (g.bump_smooth _))

theorem euAtom_tsupp (t : g.Idx) :
    tsupport (g.euAtom t) ⊆ g.box (g.center t.1) 1 := /-impl-/ by
  exact tsupport_mul_subset_right.trans ((complex_tsupp _).trans (g.bump_tsupp _))

theorem win_per (c : g.Cell) : Per (g.win c) := /-impl-/
  per_roll _

theorem win_smooth (c : g.Cell) : ContDiff ℝ ∞ (g.win c) := /-impl-/ by
  exact contDiff_roll (g.bump_compact _) (g.bump_smooth _)

theorem win_test (c : g.Cell) : Test (fun x => (g.win c x : ℂ)) := /-impl-/ by
  exact ⟨fun x k => congrArg _ (g.win_per _ x k),
    Complex.ofRealCLM.contDiff.comp (g.win_smooth _)⟩

theorem win_tsupp (c : g.Cell) : tsupport (g.win c) ⊆ orbit (g.box (g.center c) 1) := /-impl-/ by
  exact (tsupport_roll (g.bump_compact _)).trans (orbit_mono (g.bump_tsupp _))

theorem win_nonneg (c : g.Cell) (x : X d) : 0 ≤ g.win c x := /-impl-/
  roll_nonneg (g.bump_nonneg _) _

theorem bump_le_win (c : g.Cell) (x : X d) : g.bump c x ≤ g.win c x := /-impl-/ by
  have hs : Summable (fun k => g.bump c (x + step k)) :=
    summable_of_hasFiniteSupport (finite_roll (g.bump_compact c) _)
  simpa [win, roll] using hs.le_tsum 0 (fun _ _ => g.bump_nonneg _ _)

theorem wavelet_test (t : g.Idx) : Test (g.wavelet t) := /-impl-/ by
  exact ⟨(test_wave _).1.mul (g.win_test _).1,
    (test_wave _).2.mul (g.win_test _).2⟩

theorem wavelet_tsupp (t : g.Idx) :
    tsupport (g.wavelet t) ⊆ orbit (g.box (g.center t.1) 1) := /-impl-/ by
  exact tsupport_mul_subset_right.trans ((complex_tsupp _).trans (g.win_tsupp _))

theorem roll_euAtom (t : g.Idx) : roll (g.euAtom t) = g.wavelet t := /-impl-/ by
  unfold euAtom wavelet win
  rw [(test_wave _).1.mul_roll]
  simp [roll, Complex.ofReal_tsum]

-- begin internal

private lemma win_local (c : g.Cell) {x : X d}
    (hx : ∀ i, |x i - g.center c i| + 2 * π / g.N i < 2 * π) :
    g.win c =ᶠ[nhds x] g.bump c := by
  have hm : ∀ᶠ y in nhds x, ∀ i, |y i - g.center c i| + 2 * π / g.N i < 2 * π :=
    Filter.eventually_all.mpr fun i =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (hx i)
  filter_upwards [hm] with y hy
  rw [win, roll, tsum_eq_single 0]
  · simp
  intro k hk
  by_contra h
  have hb := g.bump_tsupp c (subset_tsupport _ h)
  apply (norm_step_ge hk).not_gt
  refine (pi_norm_lt_iff (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← add_sub_cancel_left (y i) (step k i)]
  apply (abs_sub_le _ (g.center c i) _).trans_lt
  rw [add_comm, abs_sub_comm (g.center _ _)]
  refine lt_of_le_of_lt (add_le_add le_rfl ?_) (hy i)
  exact (le_div_iff₀' (g.pos i)).mpr (by simpa using hb i)

-- end internal

theorem win_eq_bump_box (c : g.Cell) {x : X d} (hx : x ∈ g.box (g.center c) 1) :
    g.win c =ᶠ[nhds x] g.bump c := /-impl-/ by
  apply g.win_local
  intro i
  have hn : (4 : ℝ) ≤ g.N i := by exact_mod_cast g.four_le i
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (g.pos i)]
  nlinarith [hx i, Real.pi_pos]

/-- In the inner cube, the periodized and original windows agree. -/
theorem win_eq_bump (c : g.Cell) (hg : ∀ i, 32 ≤ g.N i)
    {x : X d} (hx : ‖x‖ ≤ 3) : g.win c =ᶠ[nhds x] g.bump c := /-impl-/ by
  apply g.win_local
  intro i
  have hn : (32 : ℝ) ≤ g.N i := by exact_mod_cast hg i
  have h : |x i| ≤ 3 := (norm_le_pi_norm x i).trans hx
  have hπ : π / g.N i ≤ π / 32 := by gcongr
  rw [mul_div_assoc]
  linarith [abs_sub (x i) (g.center c i), g.center_bounds c i, Real.pi_gt_d2]

-- begin internal

private lemma all_sq (x : X d) :
    HasSum (fun t : g.Idx => g.bump t.1 (x - step t.2) ^ 2) 1 := by
  let y := g.coord x
  let f (k : Z d) := ∏ i, gen (y i - k i) ^ 2
  have hf : HasSum f 1 := by
    let s := Fintype.piFinset fun i => span2 (y i)
    have he : ∑ k ∈ s, f k = 1 := by
      refine Eq.trans (Finset.prod_univ_sum (fun i => span2 (y i))
        (fun i k => gen (y i - k) ^ 2)).symm ?_
      exact Finset.prod_eq_one (fun i _ => gen_sq (y i))
    rw [← he]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    by_contra h
    apply hk
    refine Fintype.mem_piFinset.mpr fun i => span2_mem (y := y i) (by simp) (gen_small ?_)
    intro h0
    apply Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
    rw [h0]; norm_num
  have : f ∘ g.enumerate = fun t : g.Idx => g.bump t.1 (x - step t.2) ^ 2 := by
    funext ⟨c, k⟩
    rw [Function.comp_apply, bump, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    change gen (g.coord x i - lat _ i) ^ 2 = _
    rw [coord_sub, Pi.add_apply, Pi.sub_apply, add_comm, ← sub_sub]
  rw [← this]
  exact g.enumerate.hasSum_iff.mpr hf

-- end internal

/-- Squared windows form a partition of unity. -/
theorem sum_win_sq (x : X d) : ∑ c, (g.win c x) ^ 2 = 1 := /-impl-/ by
  suffices HasSum (fun c => g.win c x ^ 2) 1 by simpa [tsum_fintype] using this.tsum_eq
  apply (g.all_sq x).prod_fiberwise
  intro c
  have h : HasSum (fun k => g.bump c (x + step k)) (g.win c x) :=
    (summable_of_hasFiniteSupport (finite_roll (g.bump_compact c) x)).hasSum
  rw [sq]
  refine (Equiv.neg _).hasSum_iff.mp ?_
  refine (h.mul_right (g.win c x)).congr_fun fun k => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, step_neg, sub_neg_eq_add, sq]
  by_cases h0 : g.bump c (x + step k) = 0
  · simp [h0]
  · rw [← g.win_per c x k, (g.win_eq_bump_box c
      (g.bump_tsupp _ (subset_tsupport _ h0))).eq_of_nhds]

theorem sum_bump_sq_le (x : X d) : ∑ c, (g.bump c x) ^ 2 ≤ 1 := /-impl-/ by
  rw [← g.sum_win_sq x]
  exact Finset.sum_le_sum fun c _ =>
    pow_le_pow_left₀ (g.bump_nonneg c x) (g.bump_le_win c x) _

theorem sum_bump_sq (hg : ∀ i, 32 ≤ g.N i) {x : X d} (hx : ‖x‖ ≤ 3) :
    ∑ c, (g.bump c x) ^ 2 = 1 := /-impl-/ by
  rw [← g.sum_win_sq x]
  exact Finset.sum_congr rfl fun c _ => by rw [(g.win_eq_bump c hg hx).eq_of_nhds]

theorem win_le_one (c : g.Cell) (x : X d) : g.win c x ≤ 1 := /-impl-/ by
  have : g.win c x ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (fun c _ => sq_nonneg (g.win c x)) (Finset.mem_univ c))
      (g.sum_win_sq x).le
  nlinarith

theorem bump_le_one (c : g.Cell) (x : X d) : g.bump c x ≤ 1 := /-impl-/
  (g.bump_le_win ..).trans (g.win_le_one ..)

-- begin internal

private def form (x : X d) := ∏ i, gen (x i / (2 * π))
private def scaleL : X d →L[ℝ] X d :=
  ContinuousLinearMap.pi (fun i => g.res i • ContinuousLinearMap.proj i)
private def normed (c : g.Cell) (x : X d) := g.scaleL (x - g.center c)

private lemma smooth_form : ContDiff ℝ ∞ (form (d := d)) := by
  unfold form
  have := gen_smooth
  fun_prop

private lemma pd_normed (c : g.Cell) (x : X d) (i : Fin d) :
    pd i (g.normed c) x = g.res i • axis (X d) i := by
  unfold normed
  rw [pd_clm _ _ (by fun_prop), pd_sub _ (by fun_prop) (by fun_prop), pd_id, pd_const, sub_zero]
  funext j
  change g.res j * (Pi.single i 1 : X d) j = g.res i * (Pi.single i 1 : X d) j
  by_cases j = i <;> simp [*]

private lemma pds_bump (c : g.Cell) (w : List (Fin d)) (x : X d) :
    pds w (g.bump c) x = pds w form (g.normed c x) * (w.map g.res).prod := by
  have e : g.bump c = fun x => form (g.normed c x) := by
    funext x
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div]
    rfl
  rw [e, pds_steps id g.res (by unfold normed; fun_prop) (g.pd_normed c) _
    (CAt.lower smooth_form.contDiffAt le_top), List.map_id, smul_eq_mul, mul_comm]

private lemma res_nonneg (w : List (Fin d)) : 0 ≤ (w.map g.res).prod := by
  refine List.prod_nonneg ?_
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact (g.pos i).le

-- end internal

theorem bump_pds_le (w : List (Fin d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (c : g.Cell) (x : X d),
      |pds w (g.bump c) x| ≤ C * (w.map g.res).prod := /-impl-/ by
  obtain ⟨C, h⟩ := (isCompact_closedBall 0 (2 * π)).exists_bound_of_continuousOn
    (fun _ _ => (CAt.pds (l := 0) smooth_form.contDiffAt w le_top).continuousAt.continuousWithinAt)
  have hC : 0 < max C 1 := by positivity
  refine ⟨_, hC, fun g c x => ?_⟩
  by_cases hx : x ∈ tsupport (g.bump c)
  · rw [pds_bump, abs_mul, abs_of_nonneg (g.res_nonneg w)]
    refine mul_le_mul_of_nonneg_right ((h _ ?_).trans (le_max_left ..)) (g.res_nonneg w)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    change |(g.N i : ℝ) * (x i - g.center c i)| ≤ _
    rw [abs_mul, abs_of_pos (g.pos i)]
    simpa using g.bump_tsupp c hx i
  · rw [pds_eq_zero_of_notMem_tsupport _ hx, abs_zero]
    exact mul_nonneg hC.le (g.res_nonneg w)

/-- Derivative costs are the corresponding grid resolutions. -/
theorem win_pds_le (w : List (Fin d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Grid d) (c : g.Cell) (x : X d),
      |pds w (g.win c) x| ≤ C * (w.map g.res).prod := /-impl-/ by
  obtain ⟨C, hC, h⟩ := bump_pds_le w
  refine ⟨C, hC, fun g c x => ?_⟩
  by_cases hx : x ∈ tsupport (g.win c)
  · obtain ⟨k, hk⟩ := g.win_tsupp c hx
    rw [← (g.win_per c).pds w x k, pds_congr _ (g.win_eq_bump_box c hk)]
    exact h ..
  · rw [pds_eq_zero_of_notMem_tsupport _ hx, abs_zero]
    exact mul_nonneg hC.le (g.res_nonneg w)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid
