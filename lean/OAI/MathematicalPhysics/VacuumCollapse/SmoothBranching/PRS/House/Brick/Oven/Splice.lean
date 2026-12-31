module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Tooling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fields for the launch solver; splicing negligible traces

We prove `Brick.Splice`. For fields with negligible jets on a joining
seam, split into two fields supported on respective sides of the
seam, modulo negligible error. Twisted recurrence is preserved.

First we indent: multiply by a cutoff notching out a sufficiently narrow
collar of the seam. This costs only negligible error. The key estimate
is a Taylor principle: jets on the collar are controlled by traces and
global higher-jet bounds, with **arbitrarily many powers of the width**.
Here both the trace accuracy and the collar width matter, because the
global bounds can cost powers of frequency that depend on jet order.
Saturation lets us work with a negligible width adapted to the given
trace accuracy.

The latter part of this file sets up the field calculus for the launch
solver, including smoothing with negligible error.

Finally, `Site.Power.solve` solves a gauge-correction problem for
the launch solver. For this we use hard splitting after a seam jet
recursion (making a source divisible by high powers of a seam defining
function). Then use indentation again to smooth while preserving seam
traces. This part is modulo the operator calculations themselves
(the `Site.Power` hypothesis).

See PRS III.E and IV.D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven

set_option autoImplicit false

public section
noncomputable section
open scoped FilterAll

section

open Ultra Cyl Set Filter Real
open Render (VField)
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ## Two sides of the joining seam -/

structure Rim where
  b : Bool
  r : ℝ
  choice : r = 0.125 ∨ r = 0.130

namespace Rim
variable (S : Rim)

@[expose] def other : ℝ := 0.125^2 / S.r
@[expose] def left : Set (V 4) := zone S.b S.r
@[expose] def right : Set (V 4) := zone (!S.b) S.other
@[expose] def edge : Set (V 4) := brim S.b S.r

theorem bounds : S.r ∈ Icc 0.125 0.130 := by
  rcases S.choice with e | e <;> rw [e] <;> constructor <;> norm_num

theorem pos : 0 < S.r :=
  lt_of_lt_of_le (by norm_num) S.bounds.1

theorem other_bounds : S.other ∈ Icc 0.120 0.125 := by
  unfold other
  rcases S.choice with e | e <;> rw [e] <;> constructor <;> norm_num

variable {x y : V 4}

theorem put_right :
    putAt S.b y ∈ S.right ↔ S.r ≤ rad (sp y) := by
  have h : S.other ∈ Icc 0.110 0.1425 :=
    ⟨le_trans (by norm_num) S.other_bounds.1, S.other_bounds.2.trans (by norm_num)⟩
  rw [right, zone_other h, other, div_div_cancel₀ (by norm_num)]

theorem cover (hx : x ≠ 0) : x ∈ S.left ∨ x ∈ S.right := by
  obtain ⟨b, hx⟩ := zone_cover hx
  have ho : b = S.b ∨ b = !S.b := by cases b <;> cases S.b <;> simp
  rcases ho with rfl | rfl
  · exact .inl (zone_mono _ S.bounds.1 hx)
  · obtain ⟨y, -, rfl⟩ := hx
    rcases le_total (rad (sp y)) S.other with hy | hy
    · exact .inr (putAt_mem_zone.mpr hy)
    · have hr : S.r ∈ Icc 0.110 0.1425 :=
        ⟨le_trans (by norm_num) S.bounds.1, S.bounds.2.trans (by norm_num)⟩
      left
      simpa only [left, Bool.not_not] using (zone_other (b := !S.b) hr).mpr hy

theorem ne (hx : x ∈ S.edge) : x ≠ 0 := by
  obtain ⟨y, _, rfl⟩ := hx
  exact putAt_ne _ _

variable {c : VField} {k : ℕ}

private theorem cnorm_out {b : Bool} {r : ℝ}
    (hs : Function.support c ⊆ zone b r) (hx : x ≠ 0) (ho : x ∉ zone b r) :
    cnorm k c x = 0 := by
  have he : c =ᶠ[𝓝 x] 0 :=
    ((isOpen_diff_zone _ _).eventually_mem ⟨hx, ho⟩).mono fun _ hy =>
      not_ne_iff.mp fun h => hy.2 (hs h)
  rw [cnorm_congr he, cnorm_zero_fun]

theorem edge_flat (hc : IsCd k c)
    (hs : Function.support c ⊆ S.left ∨ Function.support c ⊆ S.right)
    (hx : x ∈ S.edge) : cnorm k c x = 0 := by
  obtain ⟨y, hy : rad (sp y) = S.r, rfl⟩ := hx
  have hp := putAt_ne S.b y
  have h : ContinuousAt (fun a : ℝ => cnorm k c (putAt S.b (a • y))) 1 := by
    apply ContinuousAt.comp (g := cnorm k c) (f := fun a : ℝ => putAt S.b (a • y))
    · rw [one_smul]
      exact continuousAt_cnorm hp (hc.contDiffAt hp)
    · exact (contDiff_putAt _).continuous.continuousAt.comp
        (continuousAt_id.smul continuousAt_const)
  rw [ContinuousAt, one_smul] at h
  rcases hs with hs | hs
  · refine tendsto_nhds_unique_of_eventuallyEq
      (h.mono_left (nhdsWithin_le_nhds (s := Ioi 1))) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi 1)] with a ha
    apply cnorm_out hs (putAt_ne _ _)
    rw [putAt_mem_zone, sp_smul, rad_smul, abs_of_pos (zero_lt_one.trans ha), hy, not_le]
    exact lt_mul_of_one_lt_left S.pos ha
  · refine tendsto_nhds_unique_of_eventuallyEq
      (h.mono_left (nhdsWithin_le_nhds (s := Iio 1))) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with a ha
    apply cnorm_out hs (putAt_ne _ _)
    rw [← right, put_right, sp_smul, rad_smul, abs_of_pos ha.1, hy]
    exact (mul_lt_of_lt_one_left S.pos ha.2).not_ge

/-- Hard split, left part. -/
@[expose] def part : VField → VField := (S.left).indicator

theorem part_left (c : VField) : Function.support (S.part c) ⊆ S.left :=
  support_indicator_subset ..

theorem part_right (hc : c 0 = 0) :
    Function.support (c - S.part c) ⊆ S.right := by
  intro x hx
  change c x - S.left.indicator c x ≠ 0 at hx
  have hn : x ∉ S.left := fun h => hx (by rw [indicator_of_mem h, sub_self])
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [indicator_of_notMem hn, hc, sub_self] at hx
    exact hx rfl
  exact (S.cover h0).resolve_left hn

theorem part_twists {p : ℕ} {z : Circle} {u : Fin 2 → VField} (h : Twists p z u) :
    Twists p z (fun i => S.part (u i)) := by
  rw [twists_iff]
  intro i x
  have he : dy p x ∈ S.left ↔ x ∈ S.left := dy_mem_zone
  by_cases hx : x ∈ S.left
  · simp only [part, indicator_of_mem hx, indicator_of_mem (he.mpr hx), twists_iff.mp h i x]
  · simp only [part, indicator_of_notMem hx, indicator_of_notMem (he.not.mpr hx)]
    exact congrFun (map_zero (cscale (E := V 4) z)).symm i

private theorem part_off (hx : x ≠ 0) (hn : x ∉ S.edge) :
    S.part c =ᶠ[𝓝 x] 0 ∨ S.part c =ᶠ[𝓝 x] c := by
  by_cases hy : x ∈ zone S.b S.r
  · right
    obtain ⟨z, hz : rad (sp z) ≤ S.r, rfl⟩ := hy
    filter_upwards [putAt_nhds S.b (hz.lt_of_ne fun e => hn ⟨_, e, rfl⟩)] with y hy
    exact indicator_of_mem hy _
  · left
    filter_upwards [(isOpen_diff_zone _ _).mem_nhds ⟨hx, hy⟩] with y hy
    exact indicator_of_notMem hy.2 _

theorem part_isCd {m : ℕ∞ω} (hc : IsCd m c)
    (he : ∀ x ∈ S.edge, ContDiffAt ℝ m (S.part c) x) :
    IsCd m (S.part c) where
  at_zero := indicator_of_notMem (fun h => zone_subset h rfl) _
  contDiffAt {x} hx := by
    by_cases hn : x ∈ S.edge
    · exact he x hn
    rcases S.part_off (c := c) hx hn with eq | eq
    · exact contDiffAt_const.congr_of_eventuallyEq eq
    · exact (hc.contDiffAt hx).congr_of_eventuallyEq eq

private theorem part_ball {a : ℝ} (hc : CdBall k c a) (hd : IsCd k (S.part c)) :
    CdBall k (S.part c) a where
  isCd := hd
  nonneg := hc.nonneg
  bound {x} hx := by
    by_cases hn : x ∈ S.edge
    · rw [S.edge_flat hd (.inl (S.part_left c)) hn]
      exact hc.nonneg
    rcases S.part_off (c := c) hx hn with eq | eq
    · rw [cnorm_congr eq, cnorm_zero_fun]
      exact hc.nonneg
    · rw [cnorm_congr eq]
      exact hc.bound hx

theorem part_bound {u : Hy VField} {β : Budget}
    (hc : u ≲g[β, cdGauge k] 1) (hd : Ev (IsCd k (S.part u))) :
    S.part u ≲g[β, cdGauge k] 1 :=
  hc.map (hd.mono fun hd _ hc => S.part_ball hc hd)

/-- Sufficient gap for an easy split. -/
@[expose] def Gap (c : VField) : Prop := ∀ x ∈ S.edge, c =ᶠ[𝓝 x] 0

private theorem part_gap {m : ℕ∞ω} (hc : IsCd m c) (hg : S.Gap c) :
    IsCd m (S.part c) := by
  refine S.part_isCd hc fun x hx => ContDiffAt.congr_of_eventuallyEq (f := 0)
    contDiffAt_const ?_
  filter_upwards [hg x hx] with y hy
  by_cases h : y ∈ S.left
  · exact (indicator_of_mem h _).trans hy
  · exact indicator_of_notMem h _

/-! ## Choosing a collar width -/

variable {K : Hy ℝ} {u : Hy (Fin 2 → VField)}

private theorem rapid (hK : Huge 0 K) {N : Hy ℕ} (hN : Near atTop N) :
    K ^ (-(N : ℝ)) ≺[Budget.poly 0 K] 1 := by
  refine hK.strict_poly_iff.mpr fun e he => ?_
  obtain ⟨d, he⟩ := std_zero_iff.mp he
  obtain ⟨n, hn⟩ := exists_nat_gt d
  filter_upwards [he, hK.pos, hK.one_lt, near_atTop.mp hN n] with a he hp hk h
  rw [abs_one, abs_of_pos (rpow_pos_of_pos hp _), he, ← rpow_add hp]
  exact rpow_lt_one_of_one_lt_of_neg hk (sub_neg.mpr (hn.trans_le (Nat.cast_le.mpr h)))

-- Choose a width δ negligible but large enough that the traces are smaller than
-- all powers of δ.

private theorem width (hK : Huge 0 K) (hu : ∀ i : Fin 2, RimNegl K S.b S.r (u i)) :
    ∃ δ : Hy ℝ, Ev (δ ∈ Ioc 0 1) ∧ δ ≺[Budget.poly 0 K] 1 ∧
      ∀ (i : Fin 2) (k m : ℕ), Ev (∀ x ∈ S.edge, cnorm k (u i) x ≤ δ ^ m) := by
  -- First at fixed order n and polynomial width K^(-n).
  have test (i : Fin 2) (n : ℕ) :
      Ev (∀ x ∈ S.edge, cnorm n (u i) x ≤ (K ^ (-(n : ℝ))) ^ n) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have h := hK.strict_poly_iff.mp (Tiny.strict_one (hu i n x hx))
      ((n : ℝ) * n) (.const _)
    filter_upwards [h, hK.pos] with a h hp
    rw [← rpow_mul_natCast hp.le, neg_mul, rpow_neg hp.le, ← one_div]
    rw [abs_one, abs_of_nonneg (cnorm_nonneg ..), mul_comm] at h
    exact (le_div_iff₀ (rpow_pos_of_pos hp _)).mpr h.le
  obtain ⟨N, hN, ht⟩ := overspill
    (fun n => ∀ i x, x ∈ S.edge → cnorm n (u i) x ≤ (K ^ (-(n : ℝ))) ^ n)
    (fun n => eventually_all.mpr fun i => test i n)
  have hd : Ev (K ^ (-(N : ℝ)) ∈ Ioc 0 1) := by
    filter_upwards [hK.pos, hK.one_lt] with a hp hk
    exact ⟨rpow_pos_of_pos hp _, rpow_le_one_of_one_le_of_nonpos hk.le
      (neg_nonpos_of_nonneg (Nat.cast_nonneg _))⟩
  refine ⟨_, hd, rapid hK hN, fun i k m => ?_⟩
  filter_upwards [ht, hd, near_atTop.mp hN k, near_atTop.mp hN m] with a h d k m x hx
  exact (cnorm_mono k).trans ((h i x hx).trans (pow_le_pow_of_le_one d.1.le d.2 m))

/-! ## Taylor principle

Induct on number of powers of δ. Since we have **all** finite
jets on both sides, there's no bookkeeping of losses. -/

private theorem center (β : Budget) (x : Hy (V 4)) :
    AllJetAt β 1 (fun p => p - x) x := by
  have h : AllJetAt β 1 id (-x + x) := by
    refine AllJetAt.id ?_
    simp only [neg_add_cancel]
    exact .const _
  simpa only [id_eq, sub_eq_neg_add] using h.comp_add_left (-x)

/-- Taylor principle on the halo of the center. -/
private theorem flat {β : Budget} {δ : Hy ℝ} {v : Hy VField} {x : Hy (V 4)}
    (h : ∀ y : Hy (V 4), ‖y - x‖ ≲[β] δ → AllJetAt β 1 v y)
    (hv : ∀ m : ℕ, AllJetAt β (δ ^ m) v x) (m : ℕ) :
    ∀ y : Hy (V 4), ‖y - x‖ ≲[β] δ → AllJetAt β (δ ^ m) v y := by
  induction m with
  | zero => simpa only [pow_zero] using h
  | succ m ih =>
    intro y hy
    have hseg (z : Hy (V 4)) (hz : Ev (z ∈ segment ℝ y (x - y + y))) :
        AllJetAt β (δ ^ m) v z := by
      apply ih
      refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) hy
      filter_upwards [hz] with _ hz
      rw [sub_add_cancel] at hz
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (convex_closedBall x (dist y x)).segment_subset (Metric.mem_closedBall.mpr le_rfl)
        (Metric.mem_closedBall_self dist_nonneg) hz
    -- Compare v with its translation by x−y. This gains one power
    -- even after differentiation, via the Hadamard secant.
    have hd : AllJetAt β (δ^(m+1)) (fun p => v p - v (x-y+p)) y := by
      simp only [pow_succ]
      refine AllJetAt.comp_sub_centered (f := fun p => p) (g := fun p => x-y+p)
        ?_ (center β y) ?_ hseg
      · exact (AllJetAt.const hy).congr (.of_forall
          (Eventually.of_forall fun p => by simp))
      · simpa only [add_sub_add_left_eq_sub] using center β y
    have ht : AllJetAt β (δ^(m+1)) (fun p => v (x-y+p)) y :=
      AllJetAt.comp_add_left (x-y) (by simpa only [sub_add_cancel] using hv (m+1))
    simpa only [sub_add_cancel] using hd.add ht

private def levelSet (y : V 4) : ℝ := rad (sp y)^2 - S.r^2

private theorem cd_levelSet : ContDiff ℝ ∞ S.levelSet :=
  (contDiff_sq_rad.comp contDiff_sp).sub contDiff_const

private theorem project {δ : ℝ} (hd : δ < S.r^2) (hy : |S.levelSet y| ≤ δ) :
    ∃ x : V 4, rad (sp x) = S.r ∧ ‖y - x‖ ≤ 8 * δ := by
  have hn : sp y ≠ 0 := by
    intro e
    rw [levelSet, e, rad_zero, zero_pow (by decide), zero_sub, abs_neg,
      abs_of_nonneg (sq_nonneg _)] at hy
    exact hd.not_ge hy
  have low : 0.125 ≤ rad (sp y) + S.r := S.bounds.1.trans (le_add_of_nonneg_left (rad_nonneg _))
  have gap := (mul_le_mul_of_nonneg_left low (abs_nonneg (rad (sp y) - S.r)))
  rw [← abs_of_pos (add_pos_of_nonneg_of_pos (rad_nonneg _) S.pos), ← abs_mul,
    mul_comm (_ - _), ← sq_sub_sq] at gap
  have gap := gap.trans hy
  refine ⟨y - tx 0 ((rad (sp y) - S.r) • dir (sp y)), ?_, ?_⟩
  · rw [sp_sub, sp_tx, sub_smul, rad_smul_dir, sub_sub_cancel, rad_smul, rad_dir hn, mul_one]
    exact abs_of_pos S.pos
  · rw [sub_sub_cancel, norm_tx, norm_zero, max_eq_right (norm_nonneg _)]
    apply (norm_le_rad _).trans
    rw [rad_smul, rad_dir hn, mul_one]
    linarith only [gap]

variable {β : Budget} {δ : Hy ℝ}

/-- Radial collar Taylor principle for chamber fields. -/
private theorem band {v : Hy VField} (hd : δ ≺[β] 1)
    (h : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.16) → AllJetAt β 1 v y)
    (hv : ∀ (x : Hy (V 4)), Ev (rad (sp x) = S.r) →
      ∀ m : ℕ, AllJetAt β (δ ^ m) v x)
    (y : Hy (V 4)) (hy : Ev (|S.levelSet y| ≤ δ)) (m : ℕ) :
    AllJetAt β (δ ^ m) v y := by
  have hd' : Ev (δ < S.r^2) := by
    filter_upwards [hd.strict.lt_mul (pow_pos S.pos 2)] with _ hi
    simpa only [abs_one, mul_one] using (le_abs_self _).trans_lt hi
  obtain ⟨x, hx⟩ := ev_exists.mp (filter_all _ => S.project ¡hd' ¡hy)
  have hxy : ‖y - x‖ ≲[β] δ :=
    .trans (.of_le (.of_forall (norm_nonneg _)) hx.right)
      ((Budget.Bound.const 8).mul_left (.refl _))
  refine flat (fun z hz => h z ?_) (hv x hx.left) m y hxy
  have hsmall := (Budget.Bound.const (Real.sqrt (↑(3 : ℕ)))).mul_left hz
  have hs : Real.sqrt (↑(3 : ℕ)) * ‖z - x‖ ≺[β] 1 := fun bad => hd (bad.trans hsmall)
  filter_upwards [hx, hs.strict.lt_mul
    (show 0 < (0.03 : ℝ) by norm_num)] with _ hx hb
  rw [abs_one, mul_one] at hb
  have h1 := rad_sub_rad_le (sp z) (sp x)
  rw [hx.1, ← sp_sub] at h1
  have h2 := h1.trans ((rad_le _).trans
    (mul_le_mul_of_nonneg_left (norm_sp_le _) (Real.sqrt_nonneg _)))
  have h3 := h2.trans ((le_abs_self _).trans hb.le)
  linarith only [h3, S.bounds.2]

/-! ## The notch cutoff -/

private def bump (x : ℝ) : ℝ := smoothTransition (2 * (1 - x^2))

private theorem cd_bump : ContDiff ℝ ∞ bump :=
  smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow _)))

private theorem bump_edge : bump =ᶠ[𝓝 0] (fun _ => 1) := by
  have h : Continuous (fun x : ℝ => 2 * (1 - x^2)) := by fun_prop
  filter_upwards [(h.tendsto 0).eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < _))]
    with x hx
  exact smoothTransition.one_of_one_le hx.le

private def notch (d : ℝ) (y : V 4) : ℝ :=
  bump (d⁻¹ * S.levelSet y)

private theorem cd_notch (d : ℝ) : ContDiff ℝ ∞ (S.notch d) :=
  cd_bump.comp (contDiff_const.mul S.cd_levelSet)

private theorem notch_edge (d : ℝ) (hy : rad (sp y) = S.r) :
    S.notch d =ᶠ[𝓝 y] (fun _ => 1) := by
  have h : Continuous (fun x => d⁻¹ * S.levelSet x) :=
    continuous_const.mul S.cd_levelSet.continuous
  refine (h.tendsto y).eventually (p := fun x => bump x = 1) ?_
  simpa only [levelSet, hy, sub_self, mul_zero] using! bump_edge

private theorem notch_out {d : ℝ} (hd : 0 < d) (ho : d < |S.levelSet y|) :
    S.notch d =ᶠ[𝓝 y] 0 := by
  filter_upwards [(S.cd_levelSet.continuous.abs.tendsto y).eventually
    (lt_mem_nhds ho)] with x hx
  have ht : (1 : ℝ) ≤ |d⁻¹ * S.levelSet x| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd), ← div_eq_inv_mul]
    exact (one_le_div₀ hd).mpr hx.le
  exact smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (sub_nonpos.mpr (by rw [← sq_abs]; exact one_le_pow₀ ht)))

private theorem all_levelSet {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.16)) :
    AllJetAt β 1 S.levelSet y := by
  have hs : AllJetAt β 1 sp y := by
    refine AllJetAt.of_clm (L := spCLM 3) (.const _) ?_
    exact .trans (.of_le (.of_forall (norm_nonneg _))
      (hy.mono fun h => (norm_le_rad _).trans h)) (.const _)
  have h : ContDiff ℝ ∞ (fun x : V 3 => rad x^2 - S.r^2) :=
    contDiff_sq_rad.sub contDiff_const
  exact hs.comp_left (AllJetAt.of_compact (isCompact_rad_le _) (fun _ _ => h.contDiffAt) hy)

-- The cutoff losses are explicit powers of the width. Below we can pay for them
-- by taking sufficiently many powers in the Taylor principle.

private theorem bump_jet (hd : Ev (δ ∈ Ioc 0 1)) {x : Hy ℝ}
    (hx : Ev (|x| ≤ δ)) (k : ℕ) :
    JetAt β k (δ⁻¹ ^ k) (fun z => bump (δ⁻¹ * z)) x := by
  let L : Hy (ℝ →L[ℝ] ℝ) := δ⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hz : Ev (L x ∈ Icc (-1) 1) := by
    filter_upwards [hd, hx] with _ hd hx
    apply abs_le.mp
    change |δ⁻¹ * x| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hd.1), ← div_eq_inv_mul]
    exact (div_le_one hd.1).mpr hx
  have hb : JetAt β k 1 bump (L x) :=
    AllJetAt.of_compact isCompact_Icc (fun _ _ => cd_bump.contDiffAt) hz k
  refine ⟨filter_all _ => (¡hb.cd).comp x L.contDiff.contDiffAt,
    .trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (.mul_right (.refl _) hb.bound)⟩
  filter_upwards [hd, hb.cd] with _ hd hb
  apply (jnorm_comp_clm L hb).trans_eq
  unfold L
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd.1), max_eq_right ((one_le_inv₀ hd.1).mpr hd.2)]

private theorem notch_jet {v : Hy VField} (hd : δ ≺[β] 1) (hp : Ev (δ ∈ Ioc 0 1))
    (h : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.16) → AllJetAt β 1 v y)
    (hv : ∀ (x : Hy (V 4)), Ev (rad (sp x) = S.r) →
      ∀ m : ℕ, AllJetAt β (δ ^ m) v x)
    (y : Hy (V 4)) (hy : Ev (rad (sp y) ≤ 0.16)) (k : ℕ) :
    JetAt β k δ (S.notch δ • v) y := by
  by_cases hi : Ev (|S.levelSet y| ≤ δ)
  · have hj : JetAt β k (δ⁻¹ ^ k) (S.notch δ) y :=
      (S.all_levelSet hy k).comp_left (bump_jet hp hi k) (.const _)
    apply (hj.smul (S.band hd h hv y hi (k+1) k) (.const _)).mono
    apply Budget.Bound.of_abs_le
    filter_upwards [hp] with _ hp
    rw [inv_pow, pow_succ, inv_mul_cancel_left₀ (pow_ne_zero _ hp.1.ne')]
  · apply JetAt.zero.congr
    filter_upwards [hp, ev_not.mpr hi] with _ hp hi
    filter_upwards [S.notch_out hp.1 (not_le.mp hi)] with z hz
    change S.notch δ z • v z = 0
    rw [hz, Pi.zero_apply, zero_smul]

/-! ## Indentation -/

private def err (d : ℝ) (c : VField) : VField :=
  thread S.b (S.notch d • (c ∘ putAt S.b))

private theorem gap_err (d : ℝ) (c : VField) : S.Gap (c - S.err d c) := by
  rintro _ ⟨y, hy : rad (sp y) = S.r, rfl⟩
  have h : S.err d c ∘ putAt S.b =ᶠ[𝓝 y] S.notch d • (c ∘ putAt S.b) :=
    thread_ev S.b _ (hy.le.trans (S.bounds.2.trans (by norm_num)))
  apply Eventually.filter_mono ((isOpenMap_putAt _).nhds_le y)
  rw [eventually_map]
  filter_upwards [h, S.notch_edge d hy] with z hz ht
  apply sub_eq_zero.mpr
  change S.err d c (putAt S.b z) = S.notch d z • c (putAt S.b z) at hz
  rw [hz, ht, one_smul]

private theorem err_twists {p : ℕ} {z : Circle} {v : Fin 2 → VField}
    (h : Twists p z v) (d : ℝ) : Twists p z (fun i => S.err d (v i)) := by
  refine thread_twists S.b (u := fun i => S.notch d • (v i ∘ putAt S.b)) ?_
  intro i y _
  rw [cscale_eval]
  have he : S.notch d (y + tx (shift p) 0) = S.notch d y := by
    simp [notch, levelSet, sp_add]
  change S.notch d _ • v i (putAt S.b _) = cscale z (S.notch d y • (fun j => v j (putAt S.b y))) i
  rw [he, putAt_dy, twists_iff.mp h i, map_smul]
  rfl

private theorem err_cd (d : ℝ) (hc : IsCd ∞ c) : IsCd ∞ (S.err d c) :=
  IsCd.thread le_rfl S.b (fun _ _ => (S.cd_notch d).contDiffAt.smul
    ((hc.contDiffAt (putAt_ne _ _)).comp _ (contDiff_putAt _).contDiffAt))

private theorem err_negl (hd : δ ≺[Budget.poly 0 K] 1)
    (hp : Ev (δ ∈ Ioc 0 1)) {v : Hy VField}
    (h : CdPoly K v)
    (ht : ∀ (k m : ℕ), Ev (∀ x ∈ S.edge, cnorm k v x ≤ δ ^ m)) :
    CdNegl K (S.err δ v) := by
  let β := Budget.poly 0 K
  have cd (k : ℕ) (x : Hy (V 4)) : Ev (ContDiffAt ℝ k v (putAt S.b x)) :=
    filter_all _ => (¡(h.isCd k)).contDiffAt (putAt_ne _ _)
  have bound (x : Hy (V 4)) (hx : Ev (rad (sp x) ≤ 0.16)) :
      AllJetAt β 1 (v ∘ putAt S.b) x :=
    fun k => (h k).put _ hx
  have trace (x : Hy (V 4)) (hx : Ev (rad (sp x) = S.r)) (m : ℕ) :
      AllJetAt β (δ ^ m) (v ∘ putAt S.b) x := by
    intro k
    have hx' := hx.mono fun hx =>
      hx.le.trans (S.bounds.2.trans (by norm_num : (0.130 : ℝ) ≤ 0.16))
    exact (cnorm_put_iff _ hx').mpr
      ⟨cd _ _, .of_le (.of_forall (cnorm_nonneg ..))
        (filter_all _ => (¡(ht k m)) _ ⟨_, ¡hx, rfl⟩)⟩
  intro k
  exact (GBound.thread S.b (fun y hy => S.notch_jet hd hp bound trace y
    (hy.mono fun hy => hy.trans (by norm_num)) k)).trans_rel hd.little

variable {p : Hy ℕ} {z : Hy Circle}

/-- Indent: impose exact vanishing on a neighborhood of the joining
seam, at negligible cost. -/
theorem indent (hK : Huge 0 K)
    (ht : Ev (Twists p z u)) (hu : ∀ i : Fin 2, CdPoly K (u i))
    (he : ∀ i : Fin 2, RimNegl K S.b S.r (u i)) :
    ∃ v : Hy (Fin 2 → VField),
      Ev (Twists p z v) ∧ Ev (∀ i, S.Gap (v i)) ∧
      (∀ i : Fin 2, CdNegl K (u i - v i)) ∧
      Ev (∀ i, IsCd ∞ (u i) → IsCd ∞ (v i)) := by
  obtain ⟨d, hp, hd, hb⟩ := S.width hK he
  exact ⟨fun i => u i - S.err d (u i),
    ht.mono fun h => h.sub (S.err_twists h d),
    .of_forall fun _ => S.gap_err _ _,
    fun i => (S.err_negl hd hp (hu i) (hb i)).congr (.of_forall (sub_sub_cancel ..).symm),
    .of_forall fun _ h => h.sub (S.err_cd _ h)⟩

end Rim

/-! ## Splicing -/

theorem makeSplice : Splice where
  split {K} hK p z b r hr u ht hu he := by
    let S : Rim := ⟨b, r, hr⟩
    obtain ⟨v, tv, hg, hn, -⟩ := S.indent (hK.of_level (by decide)) ht hu he
    have hv (i : Fin 2) : CdPoly K (v i) :=
      ((hu i).sub (hn i).poly).congr (.of_forall (sub_sub_cancel ..))
    let L : Hy (Fin 2 → VField) := fun i => S.part (v i)
    have tL : Ev (Twists p z L) := tv.mono fun h => S.part_twists h
    have hL (i : Fin 2) : CdPoly K (L i) :=
      fun k => S.part_bound (hv i k)
        (filter_all _ => S.part_gap ¡((hv i).isCd k) ((¡hg) i))
    exact ⟨L, v - L, tL, filter_all _ => (¡tv).sub ¡tL,
      .of_forall fun _ => S.part_left _,
      eventually_all.mpr fun i => ((hv i).isCd 0).mono fun h => S.part_right h.at_zero,
      hL, fun i => (hv i).sub (hL i),
      fun i => (hn i).congr (.of_forall (sub_sub_sub_cancel_right ..).symm)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Brick.Oven.makeSplice

open Ultra Cyl Set Filter
open Render (VField)
open scoped ContDiff Topology FastInstances FastInstances.Normed

/-! ## Field bookkeeping for the launch solve -/

/-- Fixed data of a solve. -/
structure Site where
  D : Desk
  B : Hy Box
  z : Hy Circle
  S : Rim
  raw : D.RawOK
  stock : D.Stock
  solver : D.RawSolver
  std : Std 1 B
  plays : Ev (B.Playing D.p)
  bucket : D.Bucket B

abbrev Pair (E : Type) := Fin 2 → V 4 → E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ready for manipulation: slow and properly twisting. The flag
specifies whether we're working smooth (True) or only through all
ordinary orders (False). -/
structure Well (J : Site) (s : Prop) (u : Hy (Pair E)) : Prop where
  slow (i : Fin 2) : CdSlow J.D.K (u i)
  twists : Ev (Twists J.D.p J.z u)
  smooth : s → Ev (∀ i, IsCd ∞ (u i))

/-- Negligible. -/
@[expose] def Ash (J : Site) (u : Hy (Pair E)) : Prop :=
  ∀ i : Fin 2, CdNegl J.D.K (u i)

namespace Site
variable (J : Site)

abbrev low : Budget := Budget.subpow 0 J.D.K

abbrev high : Budget := Budget.poly 0 J.D.K

theorem huge : Huge 0 J.D.K := J.raw.huge.of_level (by decide)

theorem low_high : J.low ≤ J.high := Budget.subpow_le_poly _ _

theorem low_ok : Budget.level 1 ≤ J.low := by
  apply le_trans _ (J.raw.huge.subpow_anti (by decide))
  rintro x ⟨_, h, hb⟩
  exact Budget.down _ (hb.mono fun h => h.trans (le_abs_self _)) (h.subpow_ok _)

theorem high_ok : Budget.level 1 ≤ J.high := J.low_ok.trans J.low_high

end Site

variable {J : Site} {s : Prop} {u v : Hy (Pair E)}

namespace Well

theorem cd (h : Well J s u) (k : ℕ) : Ev (∀ i, IsCd k (u i)) :=
  eventually_all.mpr fun i => (h.slow i k).tiny_isCd

theorem poly (h : Well J s u) (i : Fin 2) : CdPoly J.D.K (u i) :=
  fun k => (h.slow i k).mono J.low_high

theorem forget (h : Well J s u) : Well J False u :=
  ⟨h.slow, h.twists, False.elim⟩

theorem zero (J : Site) (s : Prop) : Well (E := E) J s 0 where
  slow _ k := (Tiny.cdn k).zero
  twists := .of_forall Twists.zero
  smooth _ := .of_forall fun _ => .zero

theorem add (h : Well J s u) (g : Well J s v) : Well J s (u + v) where
  slow i k := (Tiny.cdn k).add (h.slow i k) (g.slow i k)
  twists := filter_all _ => (¡h.twists).add ¡g.twists
  smooth hs := filter_all _ => fun i => ((¡(h.smooth hs)) i).add ((¡(g.smooth hs)) i)

theorem neg (h : Well J s u) : Well J s (-u) where
  slow i k := (Tiny.cdn k).neg (h.slow i k)
  twists := h.twists.mono fun h => h.neg
  smooth hs := (h.smooth hs).mono fun h i => (h i).neg

theorem sub (h : Well J s u) (g : Well J s v) : Well J s (u - v) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem smul (h : Well J s u) {a : Hy ℝ} (ha : a ≲[J.low] 1) :
    Well J s (a • u) where
  slow i k := by
    simpa only [one_mul] using! (Tiny.cdn k).smul ha (h.slow i k)
  twists := h.twists.mono fun h => h.smul _
  smooth hs := (h.smooth hs).mono fun h i => (h i).const_smul _

theorem perturb (h : Well J s u) (g : Ash J (u - v))
    (ht : Ev (Twists J.D.p J.z v)) (hs : Ev (∀ i, IsCd ∞ (v i))) :
    Well J True v := by
  refine ⟨fun i k => ?_, ht, fun _ => hs⟩
  have a := ((g i k).little_mono J.low_high).bound
  exact ((Tiny.cdn k).sub (h.slow i k) a).congr (.of_forall (sub_sub_cancel ..))

end Well

namespace Ash

theorem congr (h : Ash J u) (he : Ev (u = v)) : Ash J v :=
  fun i => (h i).congr (he.mono fun e => congrFun e i)

theorem add (h : Ash J u) (g : Ash J v) : Ash J (u + v) :=
  fun i => (h i).add (g i)

theorem neg (h : Ash J u) : Ash J (-u) := fun i => (h i).neg

theorem symm (h : Ash J (u - v)) : Ash J (v - u) :=
  fun i => (h i).symm

theorem trans {w : Hy (Pair E)} (h : Ash J (u - v)) (g : Ash J (v - w)) :
    Ash J (u - w) :=
  fun i => (h i).trans (g i)

theorem diff_add {u' v' : Hy (Pair E)} (h : Ash J (u - u')) (g : Ash J (v - v')) :
    Ash J ((u + v) - (u' + v')) :=
  (h.add g).congr (.of_forall (add_sub_add_comm ..).symm)

/-- Write a negligible field as a negligible scalar times a slow field. -/
theorem factor (h : Ash J u) (hu : Well J s u) :
    ∃ (a : Hy ℝ) (v : Hy (Pair E)), a ≺[J.high] 1 ∧ Well J s v ∧ Ev (a • v = u) := by
  obtain ⟨N, hN, ht⟩ := overspill
    (fun n => ∀ i, cdGauge n (u i) (J.D.K ^ (-(n : ℝ))))
    (fun n => eventually_all.mpr fun i => (negl_iff J.huge (cdGauge_valid n)).mp (h i n) n)
  let a : Hy ℝ := J.D.K ^ (-(N : ℝ))
  have hp : Ev (0 < a) := J.huge.rpow_pos _
  refine ⟨a, a⁻¹ • u, Rim.rapid J.huge hN, ⟨?_, ?_, ?_⟩,
    hp.mono fun h => smul_inv_smul₀ h.ne' _⟩
  · intro i k
    refine .of_ball ?_
    filter_upwards [ht, hp, near_atTop.mp hN k] with _ ht hp hk
    have h0 : cdGauge k (u i) a := CdBall.lower (ht i) hk
    have h := (cdGauge_valid k).smul a⁻¹ h0
    rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'] at h
    exact h
  · exact hu.twists.mono fun ht => ht.smul _
  · exact fun hs => (hu.smooth hs).mono fun hd i => (hd i).const_smul _

theorem of_factor (hu : Well J s u) {a : Hy ℝ} (ha : a ≺[J.high] 1) :
    Ash J (a • u) := by
  intro i k
  simpa only [mul_one] using! (Tiny.cdn k).smul_left ha.little (hu.poly i k)

end Ash

/-! ## Negligible smoothing

Just trim at exponentially high frequency, using local-cylinder Sobolev estimates.
-/

private theorem smoothingScale (J : Site) :
    (Real.exp J.D.K)⁻¹ ≺[J.high] 1 := by
  have hlog := J.huge.exp.poly_log_le
  simp only [Real.log_exp] at hlog
  intro bad
  apply J.huge.exp.one_strict
  have h := (Budget.Bound.refl (Real.exp J.D.K)).mul (bad.mono hlog)
  simpa only [mul_one, mul_inv_cancel₀ (Real.exp_pos _).ne'] using h

theorem Well.smoother [DilationAPI] [FiniteDimensional ℝ E]
    (h : Well J s u) :
    ∃ v : Hy (Pair E), Well J True v ∧ Ash J (u - v) := by
  let N : Hy ℝ := Real.exp J.D.K
  let v : Hy (Pair E) := fun i => trimLoc N (u i)
  have ht : Ev (Twists J.D.p J.z v) :=
    h.twists.mono fun ht => ht.map _ fun _ => recenter_trimLoc ..
  have ha : Ash J (u - v) := by
    intro i k
    have high := (h.poly i (k+4)).cd_loc
    let t : ℝ := (↑(k+4) : ℝ) - 1
    have g := high.loc_sub_trim (N := N) (.of_forall (Real.exp_pos _))
      (show t ≤ (↑(k+4) : ℝ) from sub_le_self _ zero_le_one)
    have sep : (k : ℝ) + (↑(4 : ℕ) : ℝ) / 2 < t := by
      dsimp [t]; push_cast; linarith
    have small := g.loc_cd sep
    simp only [t, sub_right_comm _ (1 : ℝ), sub_self, zero_sub, Real.rpow_neg_one, mul_one]
      at small
    exact small.trans_rel (smoothingScale J).little
  exact ⟨v, h.perturb ha ht (.of_forall fun _ => isCd_trimLoc ..), ha⟩

/-- Smoothing a one-sided correction while imposing exact vanishing in
a collar of the edge. -/
theorem Well.smoother_side [DilationAPI]
    {f : Hy (Fin 2 → VField)} (h : Well J s f)
    (hs : Ev (∀ i, Function.support (f i) ⊆ J.S.left ∨
        Function.support (f i) ⊆ J.S.right)) :
    ∃ g : Hy (Fin 2 → VField), Well J True g ∧ Ash J (f - g) ∧
      Ev (∀ i, J.S.Gap (g i)) := by
  obtain ⟨v, hv, ha⟩ := h.smoother
  have he (i : Fin 2) : RimNegl J.D.K J.S.b J.S.r (v i) := by
    intro k x hx
    have hn := hx.mono J.S.ne
    have ch := ha.symm i k
    refine GRel.pre (.of_le (.of_forall (cnorm_nonneg ..)) ?_) (ch.tiny_cnorm hn)
    filter_upwards [h.cd k, ch.tiny_isCd, hs, hn, hx] with _ hd hd' hs hn hx
    have hc := cnorm_add hd' (hd i) hn
    simpa only [Pi.sub_apply, sub_add_cancel,
      J.S.edge_flat (hd i) (hs i) hx, add_zero] using hc
  obtain ⟨g, ht, hg, hb, hd⟩ := J.S.indent J.huge hv.twists hv.poly he
  exact ⟨g, hv.perturb hb ht (filter_all _ => fun i => (¡hd) i ((¡(hv.smooth trivial)) i)),
    ha.trans hb, hg⟩

/-! ## Powers of a seam defining function -/

open Render (rj1)

namespace Rim
variable (S : Rim)

/-- A defining function in chamber coordinates: −levelSet/2, convenient gradient. -/
@[expose] def height (y : V 4) : ℝ := (S.r ^ 2 - rad (sp y)^2) / 2

theorem cd_height : ContDiff ℝ ∞ S.height :=
  (contDiff_const.sub (contDiff_sq_rad.comp contDiff_sp)).div_const _

@[expose] def edgeFn : V 4 → ℝ := thread S.b S.height

theorem edgeFn_smooth : IsCd ∞ S.edgeFn :=
  IsCd.thread le_rfl S.b fun _ _ => S.cd_height.contDiffAt

theorem edgeFn_echo (p : ℕ) : Echo p S.edgeFn :=
  thread_echo S.b fun y _ => by simp [height, sp_add]

theorem edgeFn_eq {y : V 4} (hy : rad (sp y) ≤ 0.1381) :
    S.edgeFn (putAt S.b y) = S.height y :=
  thread_apply _ _ hy

private theorem edgeFn_zero {x : V 4} (hx : x ∈ S.edge) : S.edgeFn x = 0 := by
  obtain ⟨y, hy : rad (sp y) = S.r, rfl⟩ := hx
  rw [S.edgeFn_eq (hy.le.trans (S.bounds.2.trans (by norm_num))), height, hy,
    sub_self, zero_div]

/-- Multiply a field by a power of the seam defining function. -/
@[expose] def raise (k : ℕ) (f : Pair E) : Pair E :=
  fun i x => (S.edgeFn x) ^ k • f i x

theorem raise_zero (f : Pair E) : S.raise 0 f = f := by
  funext i x
  simp [raise]

private theorem raise_step (k : ℕ) (f : Pair E) (i : Fin 2) :
    S.raise (k+1) f i = S.edgeFn • S.raise k f i := by
  funext x
  change (S.edgeFn x)^(k+1) • f i x = S.edgeFn x • (S.edgeFn x ^ k • f i x)
  rw [pow_succ', mul_smul]

private theorem raise_bound (k : ℕ) {i : Fin 2} {j : ℕ} {R : Hy ℝ → Hy ℝ → Prop}
    {β : Budget} [GRel R β]
    (h : GBound R (cdGauge j) (u i) 1) :
    GBound R (cdGauge j) (S.raise k u i) 1 := by
  induction k with
  | zero => simpa only [raise_zero] using h
  | succ k ih =>
    obtain ⟨a, ha⟩ := (S.edgeFn_echo 1).cd_mem (k := j) zero_lt_one
      (S.edgeFn_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
    let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
    simp only [raise_step]
    refine ih.map_const_factor (‖L‖ * (2 ^ j * a)) (.of_forall fun r hr => ?_)
    rw [mul_assoc]
    exact CdBall.bilinear L ha hr

private theorem raise_twists {p : ℕ} {z : Circle} {f : Pair E}
    (h : Twists p z f) (k : ℕ) : Twists p z (S.raise k f) := by
  refine twists_iff.mpr fun i x => ?_
  simp only [raise, S.edgeFn_echo p x, twists_iff.mp h i]
  exact congrFun (map_smul (cscale (E := E) z) (S.edgeFn x ^ k) (fun j => f j x)).symm i

private theorem raise_smooth {f : Pair E} {i : Fin 2}
    (h : IsCd ∞ (f i)) (k : ℕ) : IsCd ∞ (S.raise k f i) where
  at_zero := by simp only [raise, h.at_zero, smul_zero]
  contDiffAt hx :=
    ((S.edgeFn_smooth.contDiffAt hx).pow k).smul (h.contDiffAt hx)

end Rim

theorem Well.raise (h : Well J s u) (k : ℕ) : Well J s (J.S.raise k u) where
  slow i j := J.S.raise_bound k (h.slow i j)
  twists := h.twists.mono fun ht => J.S.raise_twists ht k
  smooth hs := (h.smooth hs).mono fun hd i => J.S.raise_smooth (hd i) k

theorem Ash.raise (h : Ash J u) (k : ℕ) : Ash J (J.S.raise k u) :=
  fun i j => J.S.raise_bound k (h i j)

/-! A high-order factor permits hard splitting. -/

namespace Rim

private def posPow (n : ℕ) (s : ℝ) : ℝ :=
  (s^n + |s|^n) / 2

private theorem posPow_pos {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    posPow n s = s^n := by
  rw [posPow, abs_of_nonneg hs, add_self_div_two]

private theorem posPow_neg {n : ℕ} (hn : Odd n) {s : ℝ} (hs : s < 0) :
    posPow n s = 0 := by
  rw [posPow, abs_of_neg hs, hn.neg_pow, add_neg_cancel, zero_div]

private theorem cd_posPow {j n : ℕ} (hj : 2*j ≤ n) :
    ContDiff ℝ j (posPow n) := by
  have ht : (j : ℝ) ≤ (n : ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
    exact_mod_cast hj
  have he : (fun s : ℝ => |s|^n) =
      (fun s : ℝ => s ^ ((n : ℝ)/2)) ∘ (fun s : ℝ => s^2) := by
    funext s
    change |s|^n = (s^2) ^ _
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  have hf : ContDiff ℝ j (fun s : ℝ => |s|^n) :=
    he.symm ▸ (Real.contDiff_rpow_const_of_le ht).comp (contDiff_id.pow _)
  exact ((contDiff_id.pow n).add hf).div_const _

variable (S : Rim)

/-- Closed collar of the joining seam. -/
@[expose] def belt : Set (V 4) :=
  putAt S.b '' {y | rad (sp y) ∈ Icc 0.124 0.131}

private theorem belt_nhds {x : V 4} (hx : x ∈ S.edge) : S.belt ∈ 𝓝 x := by
  obtain ⟨y, hy : rad (sp y) = S.r, rfl⟩ := hx
  exact (isOpenMap_putAt _).image_mem_nhds
    (((continuous_rad.comp continuous_sp).tendsto y)
      (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) (S.bounds.1.trans hy.ge))
        (lt_of_le_of_lt (hy.le.trans S.bounds.2) (by norm_num))))

private theorem edgeFn_sign {x : V 4} (hx : x ∈ S.belt) :
    0 ≤ S.edgeFn x ↔ x ∈ S.left := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [S.edgeFn_eq (hy.2.trans (by norm_num)), height, le_div_iff₀
    (by norm_num : (0 : ℝ) < 2), zero_mul, sub_nonneg, sq_le_sq₀ (rad_nonneg _) S.pos.le,
    left, putAt_mem_zone]

private theorem part_cd {j n : ℕ} (hj : 2*j ≤ n) (hn : Odd n)
    {f q : Fin 2 → VField} (i : Fin 2)
    (hf : IsCd j (f i)) (hq : IsCd j (q i))
    (he : EqOn (f i) (S.raise n q i) S.belt) :
    IsCd j (S.part (f i)) := by
  refine S.part_isCd hf fun x hx => ?_
  have hx' := S.ne hx
  have hc : ContDiffAt ℝ j (fun y => posPow n (S.edgeFn y) • q i y) x :=
    ((cd_posPow hj).contDiffAt.comp x
      ((S.edgeFn_smooth.contDiffAt hx').of_le (WithTop.coe_le_coe.mpr le_top))).smul
        (hq.contDiffAt hx')
  apply hc.congr_of_eventuallyEq
  filter_upwards [S.belt_nhds hx] with y hy
  change S.left.indicator (f i) y = _ • _
  by_cases hyl : y ∈ S.left
  · rw [indicator_of_mem hyl, posPow_pos ((S.edgeFn_sign hy).mpr hyl)]
    exact he hy
  · rw [indicator_of_notMem hyl, posPow_neg hn (not_le.mp ((S.edgeFn_sign hy).not.mpr hyl)),
      zero_smul]

private theorem edge_rj1 {f g : Fin 2 → VField} (i : Fin 2)
    (hf : IsCd 1 (f i)) (hg : IsCd 1 (g i)) :
    EqOn (rj1 ((f + S.raise 2 g) i)) (rj1 (f i)) S.edge := by
  intro x hx
  have hz := S.edgeFn_zero hx
  have he : S.raise 2 g i = S.edgeFn • (S.edgeFn • g i) := by
    funext y
    simp only [raise, sq, mul_smul, Pi.smul_apply']
  let L : ℝ →L[ℝ] V 4 →L[ℝ] V 4 := ContinuousLinearMap.lsmul ℝ ℝ
  have hd : IsCd 1 S.edgeFn := S.edgeFn_smooth.of_le (by decide)
  have h1 : IsCd 1 (S.edgeFn • g i) := hd.bilinear L hg
  have h2 : IsCd 1 (S.edgeFn • (S.edgeFn • g i)) := hd.bilinear L h1
  rw [Pi.add_apply, he, Render.rj1_linear.add hf h2, Pi.add_apply]
  suffices rj1 (S.edgeFn • (S.edgeFn • g i)) x = 0 by rw [this, add_zero]
  rw [Render.rj1_eq]
  simp only [rpd_smul _ hd h1, Pi.add_apply, Pi.smul_apply', hz, zero_smul, smul_zero, add_zero]
  rfl

end Rim

/-! ## A seam jet recursion

Here we prepare the gauge correction for the launch solve. At first work
on the `exact` metric of the desk — a vacuum. We assume an inverse to
the stabilized auxiliary equation, but only on forces supported to
one side of the seam. By prescribing high jets of a desired solution
based on first-order data at the seam, we reduce to two such solves.

This section assumes a power identity for the auxiliary operator near
the seam (a commutator calculation, with invertible normal symbol).
That lets us specifically advance the recursion using only operations on
global fields.
-/

namespace Site

open Render (divert)

variable (J : Site)
local notation "Field" => Pair (V 4)

/-- Auxiliary equation operator (acts componentwise in the twist pair). -/
@[expose] def T : Hy (Field → Field) :=
  fun f i => divert J.D.exact (J.B.addCut J.D.d J.D.exact (f i))

/-- Tail of the power identity. -/
@[expose] def tail (n : ℕ) : Hy (Field → Field) :=
  fun w =>
    ((n : ℝ) + 2) • J.T (J.S.raise 1 w) -
      ((n : ℝ) + 1) • J.S.raise 1 (J.T w)

structure Power : Prop where
  cost {f : Hy Field} : Well J False f → Well J False (J.T f)
  add {f g : Hy Field} : Well J False f → Well J False g →
    Ev (J.T (f + g) = J.T f + J.T g)
  /-- Can realize prescribed lead coefficient on the seam belt using
  an input with two more powers of the defining function. -/
  lead (n : ℕ) {q : Hy Field} : Well J False q →
    ∃ w : Hy Field, Well J False w ∧
      Ev (∀ i, EqOn
        (J.T (J.S.raise (n+2) w) i)
        ((J.S.raise n q + J.S.raise (n+1) (J.tail n w)) i)
        J.S.belt)

private def error : Hy (Field → Field → Field → Field) :=
  fun g f l => g - J.T (f + J.S.raise 2 l)

namespace Power
variable {J} {g f : Hy Field}

private theorem tail_well (h : J.Power) (n : ℕ) {w : Hy Field} (hw : Well J False w) :
    Well J False (J.tail n w) :=
  ((h.cost (hw.raise 1)).smul (.const _)).sub (((h.cost hw).raise 1).smul (.const _))

private theorem error_well (h : J.Power)
    (hg : Well J False g) (hf : Well J False f) {l : Hy Field} (hl : Well J False l) :
    Well J False (J.error g f l) :=
  hg.sub (h.cost (hf.add (hl.raise 2)))

-- Effect on the residual when adjusting the corrector l by an input with
-- n powers. The actual solution ansatz gets adjusted by that input with
-- two more powers.

private theorem error_step (h : J.Power)
    (hf : Well J False f) {l w : Hy Field} (hl : Well J False l)
    (hw : Well J False w) (n : ℕ) (g : Hy Field) :
    Ev (J.error g f (l + J.S.raise n w) =
      J.error g f l - J.T (J.S.raise (n+2) w)) := by
  filter_upwards [h.add (hf.add (hl.raise 2)) (hw.raise (n+2))] with _ ha
  have he : J.S.raise 2 (l + J.S.raise n w) =
      J.S.raise 2 l + J.S.raise (n+2) w := by
    funext i x
    rw [Nat.add_comm]
    simp only [Rim.raise, Pi.add_apply, smul_add, pow_add, mul_smul]
  unfold error
  rw [he, ← add_assoc, ha, sub_add_eq_sub_sub]

-- Make the residual vanish to order n. Preserve the form "powers times a
-- global regular field" at every step.

private theorem match_order (h : J.Power)
    (hg : Well J False g) (hf : Well J False f) (n : ℕ) :
    ∃ l q : Hy Field, Well J False l ∧ Well J False q ∧
      Ev (∀ i, EqOn (J.error g f l i) (J.S.raise n q i) J.S.belt) := by
  induction n with
  | zero =>
    refine ⟨0, _, .zero .., h.error_well hg hf (.zero ..), .of_forall fun i => ?_⟩
    rw [Rim.raise_zero]; exact fun _ _ => rfl
  | succ n ih =>
    obtain ⟨l, q, hl, hq, he⟩ := ih
    obtain ⟨w, hw, ht⟩ := h.lead n hq
    refine ⟨l + J.S.raise n w, -J.tail n w, hl.add (hw.raise n), (h.tail_well n hw).neg, ?_⟩
    filter_upwards [he, ht, h.error_step hf hl hw n g] with _ he ht step i x hx
    rw [step, Pi.sub_apply, Pi.sub_apply, he i hx, ht i hx, Pi.add_apply, Pi.add_apply]
    simp only [sub_add_cancel_left, Rim.raise, Pi.neg_apply, smul_neg]

private theorem seed (h : J.Power) (hg : Well J False g) (hf : Well J False f) :
    ∃ l : Hy Field, Well J False l ∧
      Well J False (fun i => J.S.part (J.error g f l i)) := by
  -- First realize finite quality, including slow-field bounds.
  have build (k : ℕ) : Ev (∃ l : Field, Twists J.D.p J.z l ∧
      (∀ i, IsCd k (J.S.part (J.error g f l i))) ∧
      ∀ i (m : ℕ), m ≤ k → cdGauge k (l i) (J.D.K ^ ((m:ℝ)+1)⁻¹)) := by
    obtain ⟨l, q, hl, hq, he⟩ := h.match_order hg hf (2*k+1)
    refine ev_exists.mpr ⟨l, ev_and.mpr ⟨hl.twists, ev_and.mpr ⟨?_, ?_⟩⟩⟩
    · filter_upwards [he, (h.error_well hg hf hl).cd k, hq.cd k] with _ he hd hq i
      exact J.S.part_cd (Nat.le_succ _) ⟨k, rfl⟩ i (hd i) (hq i) (he i)
    · exact eventually_all.mpr fun i =>
        (eventually_all_finite (finite_Iic k)).mpr fun m _ =>
          (slow_iff J.huge (cdGauge_valid _)).mp (hl.slow i k) m
  obtain ⟨k, hk, hbuild⟩ := overspill _ build
  obtain ⟨l, hb⟩ := ev_exists.mp hbuild
  have hl : Well J False l := by
    refine ⟨fun i j => (slow_iff J.huge (cdGauge_valid _)).mpr fun m => ?_, hb.left, False.elim⟩
    filter_upwards [hb, near_atTop.mp hk j, near_atTop.mp hk m] with _ hb hj hm
    exact CdBall.lower (hb.2.2 i m hm) hj
  have herr := h.error_well hg hf hl
  refine ⟨l, hl, ⟨fun i j => J.S.part_bound (herr.slow i j) ?_,
    herr.twists.mono fun ht => J.S.part_twists ht, False.elim⟩⟩
  filter_upwards [hb, near_atTop.mp hk j] with _ hb hj
  exact (hb.2.1 i).of_le (by exact_mod_cast hj)

variable [DilationAPI]

/-- Solve one side. -/
private theorem side {b : Bool} {r : ℝ} (hr : r ∈ Icc 0.120 0.130)
    (hz : zone b r = J.S.left ∨ zone b r = J.S.right)
    (hg : Well J False g) (hs : Ev (∀ i, Function.support (g i) ⊆ zone b r)) :
    ∃ v w : Hy Field, Well J False v ∧ Well J True w ∧ Ash J (v - w) ∧
      Ev (J.T v = g) ∧ Ev (∀ i, J.S.Gap (w i)) := by
  obtain ⟨v, ht, hv, hs, he⟩ := J.bucket _ _ _ _ hr hg.twists hg.slow hs
  have hv' : Well J False v := ⟨hv, ht, False.elim⟩
  obtain ⟨w, hw, ha, hg⟩ := hv'.smoother_side
    (hs.mono fun hs i => hz.elim (fun h => .inl (h ▸ hs i)) (fun h => .inr (h ▸ hs i)))
  exact ⟨v, w, hv', hw, ha, he.mono (fun h => funext h), hg⟩

private theorem both (h : J.Power) (hg : Well J False g)
    (hl : Well J False (fun i => J.S.part (g i))) :
    ∃ v w : Hy Field, Well J False v ∧ Well J True w ∧ Ash J (v - w) ∧
      Ev (J.T v = g) ∧ Ev (∀ i, J.S.Gap (w i)) := by
  have hr := hg.sub hl
  have lb : J.S.r ∈ Icc 0.120 0.130 :=
    ⟨le_trans (by norm_num) J.S.bounds.1, J.S.bounds.2⟩
  have rb : J.S.other ∈ Icc 0.120 0.130 :=
    ⟨J.S.other_bounds.1, J.S.other_bounds.2.trans (by norm_num)⟩
  obtain ⟨vl, wl, hvl, hwl, hal, hel, hgl⟩ :=
    side (b := J.S.b) lb (.inl rfl) hl (.of_forall fun _ => J.S.part_left _)
  obtain ⟨vr, wr, hvr, hwr, har, her, hgr⟩ :=
    side (b := !J.S.b) rb (.inr rfl) hr ((hg.cd 0).mono fun hd i =>
      J.S.part_right (hd i).at_zero)
  refine ⟨_, _, hvl.add hvr, hwl.add hwr, hal.diff_add har, ?_, ?_⟩
  · filter_upwards [h.add hvl hvr, hel, her] with _ hadd hel her
    rw [hadd, hel, her, add_sub_cancel]
  · filter_upwards [hgl, hgr] with _ hgl hgr i x hx
    simpa only [Pi.add_apply, add_zero] using (hgl i x hx).add (hgr i x hx)

/-- Solve on the exact vacuum, with a smooth representative attaining
the prescribed trace (including first derivative). -/
theorem solve (h : J.Power) (hg : Well J False g) (hf : Well J True f) :
    ∃ c c' : Hy Field, Well J False c ∧ Well J True c' ∧ Ash J (c - c') ∧
      Ev (J.T c = g) ∧ Ev (∀ i, EqOn (rj1 (c' i)) (rj1 (f i)) J.S.edge) := by
  obtain ⟨l, hl, hp⟩ := h.seed hg hf.forget
  obtain ⟨l', hl', hal⟩ := hl.smoother
  obtain ⟨v, v', hv, hv', hav, he, gap⟩ := h.both (h.error_well hg hf.forget hl) hp
  have h₀ := hf.forget.add (hl.raise 2)
  have h₁ := hf.add (hl'.raise 2)
  refine ⟨_, _, h₀.add hv, h₁.add hv', Ash.diff_add ?_ hav, ?_, ?_⟩
  · refine (hal.raise 2).congr (.of_forall ?_)
    intro a
    rw [add_sub_add_left_eq_sub]
    funext i x
    exact smul_sub (J.S.edgeFn x ^ 2) (l i x) (l' i x)
  · filter_upwards [h.add h₀ hv, he] with _ hadd he
    rw [hadd, he, error, add_sub_cancel]
  · filter_upwards [hf.cd 1, hl'.cd 1, gap] with _ hf hl gap i x hx
    refine (Render.rj1_congr ?_).trans (J.S.edge_rj1 i (hf i) (hl i) hx)
    filter_upwards [gap i x hx] with y hy
    rw [Pi.add_apply, Pi.add_apply, hy, Pi.zero_apply, add_zero]

end Power
end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven
