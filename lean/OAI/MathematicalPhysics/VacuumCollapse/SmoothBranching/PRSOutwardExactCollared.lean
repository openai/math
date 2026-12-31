module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactSleeveFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Jet bounds for chamber transfers

The transition between cylindrical jet sizes and chamber-coordinate jet
sizes is uniform in chart time. Provides sector, sleeve, thread bounds
and tests for cylindrical bounds at the chamber points.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set Cyl _root_.Filter Topology PRS Ultra PRS.House
open scoped _root_.ContDiff FastInstances

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Bool} {k : ℕ}

/-! ## Local jet comparison -/

namespace PRS

private theorem normalized_base (b : Bool) :
    ∃ K : Set (V 4), IsCompact K ∧ ∀ y : V 4, rad (sp y) ≤ 0.16 →
      ∃ z ∈ K, ∃ t : ℝ, z + tx t 0 = y ∧ putAt b z = dir (putAt b y) ∧
        Real.exp t = rad (putAt b y) := by
  let T (x : V 3) := Real.log (rad (putAt b (tx 0 x)))
  have pos x := rad_pos_iff.mpr (putAt_ne b x)
  have hc : Continuous T :=
    (continuous_rad.comp ((contDiff_putAt b).continuous.comp
      (show Continuous (tx 0) from continuous_const.tx continuous_id))).log
      fun _ => (pos _).ne'
  let z (x : V 3) := tx (-T x) x
  refine ⟨_, (isCompact_rad_le 0.16).image (show Continuous z from hc.neg.tx continuous_id),
    fun y hy => ⟨z (sp y), mem_image_of_mem _ hy, T (sp y) + y 0, ?_⟩⟩
  have hy0 : z (sp y) + tx (T (sp y) + y 0) 0 = y := by
    unfold z
    rw [← tx_add, add_zero, neg_add_cancel_left, tx_sp]
  have ht : Real.exp (T (sp y) + y 0) = rad (putAt b y) := by
    have h : putAt b y = Real.exp (y 0) • putAt b (tx 0 (sp y)) := by
      rw [← putAt_shift, ← tx_add, zero_add, add_zero, tx_sp]
    rw [Real.exp_add, Real.exp_log (pos _), h, rad_smul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine ⟨hy0, ?_, ht⟩
  rw [dir, eq_inv_smul_iff₀ (pos _).ne']
  rw [← ht, ← putAt_shift, hy0]

private theorem kinf : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

private theorem put_get_ev (b : Bool) {F : Type} (f : V 4 → F) (y : V 4) :
    f =ᶠ[𝓝 (putAt b y)] (f ∘ putAt b) ∘ getAt b := by
  filter_upwards [(isOpen_port b).mem_nhds (putAt_mem b y)] with x hx
  rw [Function.comp_apply, Function.comp_apply, putAt_getAt hx]

theorem contDiffAt_put_iff {f : V 4 → E} {m : ℕ∞ω} (hm : m ≤ ∞) {y : V 4} :
    ContDiffAt ℝ m (f ∘ putAt b) y ↔ ContDiffAt ℝ m f (putAt b y) := by
  refine ⟨fun h => ?_, fun h => h.comp y ((contDiff_putAt b).contDiffAt.of_le hm)⟩
  apply ContDiffAt.congr_of_eventuallyEq _ (put_get_ev _ _ _)
  exact ContDiffAt.comp _ (by rwa [getAt_putAt]) ((contDiffAt_getAt (putAt_mem ..)).of_le hm)

private theorem comp_bound (g : V 4 → V 4) {K : Set (V 4)} (hc : IsCompact K)
    (hg : ∀ y ∈ K, ContDiffAt ℝ k g y) :
    ∃ C : ℝ, ∀ (f : V 4 → E) y, y ∈ K → ContDiffAt ℝ k f (g y) →
      jnorm k (f ∘ g) y ≤ C * jnorm k f (g y) := by
  let N y := k.factorial * (max 1 (jnorm k g y)) ^ k
  have h : ContinuousOn N K := fun y hy => (continuousAt_const.mul
    ((continuousAt_const.max (hg _ hy).continuousAt_jnorm).pow _)).continuousWithinAt
  obtain ⟨C, hC⟩ := hc.bddAbove_image h
  refine ⟨C, fun f y hy hf => (jnorm_comp hf (hg _ hy)).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hy)) (jnorm_nonneg ..)

/-- Uniform two-sided pointwise comparison. -/
theorem cnorm_put_comparison (b : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : V 4 → E) y, rad (sp y) ≤ 0.16 →
      ContDiffAt ℝ k f (putAt b y) →
      jnorm k (f ∘ putAt b) y ≤ C * cnorm k f (putAt b y) ∧
      cnorm k f (putAt b y) ≤ C * jnorm k (f ∘ putAt b) y := by
  obtain ⟨K, hc, norm⟩ := normalized_base b
  obtain ⟨A, hA⟩ := comp_bound (k := k) (E := E) (putAt b) hc
    fun _ _ => ((contDiff_putAt b).of_le kinf).contDiffAt
  obtain ⟨D, hD⟩ := comp_bound (k := k) (E := E) (getAt b)
    (hc.image (contDiff_putAt b).continuous)
    (by rintro _ ⟨z, _, rfl⟩; exact (contDiffAt_getAt (putAt_mem ..)).of_le kinf)
  refine ⟨max (max A D) 1, zero_lt_one.trans_le (le_max_right ..), fun f y hy hf => ?_⟩
  obtain ⟨z, hz, t, hy', hz', ht⟩ := norm y hy
  let g (w : V 4) := f (rad (putAt b y) • w)
  have hg : ContDiffAt ℝ k g (putAt b z) := by
    refine ContDiffAt.comp (g := f) (f := fun w => rad (putAt b y) • w) _ ?_
      (by fun_prop)
    rwa [hz', rad_smul_dir]
  have gc : cnorm k f (putAt b y) = jnorm k g (putAt b z) := by rw [hz']; rfl
  have gj : jnorm k (f ∘ putAt b) y = jnorm k (g ∘ putAt b) z := by
    have e : g ∘ putAt b = fun w => (f ∘ putAt b) (w + tx t 0) := by
      funext w
      rw [Function.comp_apply, Function.comp_apply, putAt_shift, ht]
    rw [e, jnorm_comp_add_right, hy']
  rw [gc, gj]
  constructor
  · exact (hA g z hz hg).trans (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_left ..)) (jnorm_nonneg ..))
  · rw [jnorm_congr (put_get_ev b g z)]
    have h := hD (g ∘ putAt b) (putAt b z) (mem_image_of_mem _ hz)
    rw [getAt_putAt] at h
    exact (h ((contDiffAt_put_iff kinf).mpr hg)).trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_left ..)) (jnorm_nonneg ..))

variable {B : Budget} {a : Hy ℝ}

/-- Local test without any global regularity. -/
theorem cnorm_put_iff {f : Hy (V 4 → E)} {y : Hy (V 4)}
    (b : Bool) (hy : Ev (rad (sp y) ≤ 0.16)) :
    JetAt B k a (f ∘ putAt b) y ↔
      Ev (ContDiffAt ℝ k f (putAt b y)) ∧ cnorm k f (putAt b y) ≲[B] a := by
  obtain ⟨C, _, h⟩ := cnorm_put_comparison (E := E) b k
  constructor
  · intro hj
    have hd : Ev (ContDiffAt ℝ k f (putAt b y)) := hj.cd.mono (contDiffAt_put_iff kinf).mp
    exact ⟨hd, .trans (.of_le (.of_forall (cnorm_nonneg ..))
      ((hy.and hd).mono fun p => (h _ _ p.1 p.2).2)) (.mul_left (.const C) hj.bound)⟩
  · rintro ⟨hd, hc⟩
    exact ⟨hd.mono (contDiffAt_put_iff kinf).mpr, .trans (.of_le (.of_forall (jnorm_nonneg ..))
      ((hy.and hd).mono fun p => (h _ _ p.1 p.2).1)) (.mul_left (.const C) hc)⟩

end PRS

/-! ## Local-to-global -/

variable {m : ℕ∞ω} {r : ℝ} {B : Budget} {a : Hy ℝ}

section
variable {f : V 4 → E}

protected theorem Cyl.IsCd.put (hf : IsCd m f) (hm : m ≤ ∞) (b : Bool) :
    ContDiff ℝ m (f ∘ putAt b) :=
  contDiff_iff_contDiffAt.mpr fun y => (contDiffAt_put_iff hm).mpr (hf.contDiffAt (putAt_ne _ y))

theorem Cyl.IsCd.of_put (hm : m ≤ ∞) (h₀ : f 0 = 0)
    (h : ∀ b y, rad (sp y) ≤ 0.125 → ContDiffAt ℝ m (f ∘ putAt b) y) : IsCd m f := by
  refine ⟨h₀, fun {x} hx => ?_⟩
  obtain ⟨b, y, hy, rfl⟩ := zone_cover hx
  exact (contDiffAt_put_iff hm).mp (h b y hy)

private theorem zero_of_support {F : Type} [Zero F] {g : V 4 → F}
    (hs : Function.support g ⊆ zone b r) : g 0 = 0 := by
  by_contra h
  obtain ⟨y, _, hy⟩ := hs (a := 0) h
  exact putAt_ne _ _ hy

private theorem ev_zero {F : Type} [Zero F] {g : V 4 → F} (hs : Function.support g ⊆ zone b r)
    {x} (hx : x ≠ 0) (hx' : x ∉ zone b r) : g =ᶠ[𝓝 x] 0 :=
  mem_of_superset ((isOpen_diff_zone b r).mem_nhds ⟨hx, hx'⟩) fun _ h =>
    of_not_not fun he => h.2 (hs he)

theorem Cyl.IsCd.of_support_zone (hm : m ≤ ∞) (hs : Function.support f ⊆ zone b r)
    (h : ∀ y, rad (sp y) ≤ r → ContDiffAt ℝ m (f ∘ putAt b) y) : IsCd m f := by
  refine ⟨zero_of_support hs, fun {x} hx => ?_⟩
  by_cases hx' : x ∈ zone b r
  · obtain ⟨y, hy, rfl⟩ := hx'
    exact (contDiffAt_put_iff hm).mp (h y hy)
  · exact contDiffAt_const.congr_of_eventuallyEq (ev_zero hs hx hx')

end

namespace Ultra.GBound

variable {f : Hy (V 4 → E)}

protected theorem put (hf : f ≲g[B, cdGauge k] a) (b : Bool) {y : Hy (V 4)}
    (hy : Ev (rad (sp y) ≤ 0.16)) :
    JetAt B k a (f ∘ putAt b) y := by
  rw [cnorm_put_iff b hy]
  obtain ⟨s, h, hs⟩ := hf
  change Ev (CdBall k f s) at h
  exact ⟨h.mono fun h => h.isCd.contDiffAt (putAt_ne _ _), .trans
    (.of_le (.of_forall (cnorm_nonneg ..)) (h.mono fun h => h.bound (putAt_ne _ _))) hs⟩

private theorem of_local (h₀ : Ev (f 0 = 0))
    (h : ∀ x : Hy (V 4), Ev (x ≠ 0) →
      Ev (ContDiffAt ℝ k f x) ∧ cnorm k f x ≲[B] a) :
    f ≲g[B, cdGauge k] a := by
  have hd : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ k f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx => (h x hx).1
  obtain ⟨C, hb, hp, hc⟩ := B.uniform (· ≠ 0) (cnorm k f) (fun _ => a) fun x hx => (h x hx).2
  refine ⟨C * |a|, ?_, .mul_left (B.bound_one.mpr hb) (.abs .rfl)⟩
  filter_upwards [hd, h₀, hp, hc] with i hd h₀ hp hc
  exact ⟨⟨h₀, fun hx => hd _ hx⟩, mul_nonneg hp.le (abs_nonneg _),
    fun hx => (le_abs_self _).trans (hc _ hx)⟩

private theorem local_zone (hr : r ≤ 0.16)
    (h : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ r) → JetAt B k a (f ∘ putAt b) y)
    {x : Hy (V 4)} (hx : Ev (x ∈ zone b r)) :
    Ev (ContDiffAt ℝ k f x) ∧ cnorm k f x ≲[B] a := by
  change Ev (∃ y, rad (sp y) ≤ r ∧ putAt b y = x) at hx
  obtain ⟨y, hy⟩ := ev_exists.mp hx
  obtain ⟨hd, hj⟩ := (cnorm_put_iff b (hy.left.mono fun p => p.trans hr)).mp (h y hy.left)
  exact ⟨(hy.right.and hd).mono fun p => p.1 ▸ p.2, .trans (.of_le (.of_forall (cnorm_nonneg ..))
    (hy.right.mono fun p => le_of_eq (congrArg _ p.symm))) hj⟩

theorem of_put (h₀ : Ev (f 0 = 0))
    (h : ∀ b (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.125) → JetAt B k a (f ∘ putAt b) y) :
    f ≲g[B, cdGauge k] a := by
  refine of_local h₀ fun x hx => ?_
  have hh : Ev (x ∈ zone false 0.125 ∨ x ∈ zone true 0.125) := by
    filter_upwards [hx] with i hx
    obtain ⟨_ | _, h⟩ := zone_cover hx
    · exact .inl h
    · exact .inr h
  rcases ev_or.mp hh with p|p <;> exact local_zone (by norm_num) (h _) p

private theorem cnorm_eq_zero {g : V 4 → E} {x : V 4} (h : g =ᶠ[𝓝 x] 0) :
    cnorm k g x = 0 := by
  have hp : Tendsto (fun w => rad x • w) (𝓝 (dir x)) (𝓝 x) := by
    simpa only [ContinuousAt, rad_smul_dir] using
      (show ContinuousAt (fun w => rad x • w) (dir x) by fun_prop)
  exact (jnorm_congr (h.comp_tendsto hp)).trans jnorm_zero_fun

theorem of_support_zone (hr : r ≤ 0.16) (hs : Ev (Function.support f ⊆ zone b r))
    (h : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ r) → JetAt B k a (f ∘ putAt b) y) :
    f ≲g[B, cdGauge k] a := by
  refine of_local (hs.mono zero_of_support) fun x hx => ?_
  by_cases hz : Ev (x ∈ zone b r)
  · exact local_zone hr h hz
  have he : Ev (f =ᶠ[𝓝 x] 0) := by
    filter_upwards [hs, hx, ev_not.mpr hz] with i hs hx hz using ev_zero hs hx hz
  exact ⟨he.mono fun h => contDiffAt_const.congr_of_eventuallyEq h, .trans
    (.of_le (.of_forall (cnorm_nonneg ..)) (he.mono fun h => (cnorm_eq_zero h).le)) .zero⟩

end Ultra.GBound

/-! ## The spatial cutoff -/

namespace PRS

theorem contDiff_sleeveCut : ContDiff ℝ ∞ sleeveCut := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 1) ?_
    filter_upwards [continuous_rad.continuousAt (x := x) (ge_mem_nhds
      (show rad x < 0.14 by rw [hx, rad_zero]; norm_num))] with y hy using sleeveCut_one hy
  · exact Real.smoothTransition.contDiff.comp_contDiffAt _ (contDiffAt_const.sub
      (contDiffAt_const.mul (contDiffAt_rad hx)))

private theorem mask_cd {χ : V 3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hm : m ≤ ∞) {u : V 4 → E} {y : V 4} (hu : ContDiffAt ℝ m u y) :
    ContDiffAt ℝ m ((χ ∘ sp) • u) y :=
  ((hχ.of_le hm).comp contDiff_sp).contDiffAt.smul hu

private theorem mask_bound {χ : V 3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : V 4 → E) y, rad (sp y) ≤ 0.16 → ContDiffAt ℝ k u y →
      jnorm k ((χ ∘ sp) • u) y ≤ C * jnorm k u y := by
  have hd : ContDiff ℝ k (χ ∘ sp : V 4 → ℝ) := (hχ.of_le kinf).comp contDiff_sp
  have hc : Continuous (fun x => 2 ^ k * jnorm k (χ ∘ sp) (tx 0 x)) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr
      (fun _ => hd.contDiffAt.continuousAt_jnorm)).comp (continuous_const.tx continuous_id))
  obtain ⟨D, hD⟩ := (isCompact_rad_le 0.16).bddAbove_image hc.continuousOn
  refine ⟨max 1 D, zero_lt_one.trans_le (le_max_left ..), fun u y hy hu =>
    (jnorm_smul hd.contDiffAt hu).trans (mul_le_mul_of_nonneg_right
      (le_trans ?_ (le_max_right ..)) (jnorm_nonneg ..))⟩
  conv_lhs =>
    rw [show y = tx 0 (sp y) + tx (y 0) 0 by rw [← tx_add, zero_add, add_zero, tx_sp],
      ← jnorm_comp_add_right]
    simp only [Function.comp_apply, sp_add, sp_tx, add_zero]
  exact hD (mem_image_of_mem _ hy)

private theorem mask_jet {χ : V 3 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : Hy (V 4 → E)} {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.16))
    (hu : JetAt B k a u y) : JetAt B k a ((χ ∘ sp) • u) y := by
  obtain ⟨C, _, h⟩ := mask_bound (E := E) hχ k
  apply JetAt.of_bound (.mul_left (.const C) hu.bound)
  filter_upwards [hy, hu.cd] with i hy hd using ⟨mask_cd hχ kinf hd, h _ _ hy hd⟩

/-! ## Sleeve -/

private theorem sleeve_comp (b : Bool) (u : Ground E) :
    sleeve b u ∘ putAt b = (sleeveCut ∘ sp) • u.uncurry :=
  funext fun _ => sleeve_putAt ..

theorem sleeve_cnorm (b : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Ground E) y, rad (sp y) ≤ 0.16 →
      ContDiffAt ℝ k u.uncurry y →
      cnorm k (sleeve b u) (putAt b y) ≤ C * jnorm k u.uncurry y := by
  obtain ⟨C, hp, hc⟩ := cnorm_put_comparison (E := E) b k
  obtain ⟨D, hq, hd⟩ := mask_bound (E := E) contDiff_sleeveCut k
  refine ⟨C * D, mul_pos hp hq, fun u y hy hu => ?_⟩
  have ha : ContDiffAt ℝ k (sleeve b u ∘ putAt b) y := by
    rw [sleeve_comp]
    exact mask_cd contDiff_sleeveCut kinf hu
  refine (hc _ _ hy ((contDiffAt_put_iff kinf).mp ha)).2.trans ?_
  rw [sleeve_comp, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd _ _ hy hu) hp.le

end PRS

protected theorem Cyl.IsCd.sleeve (hm : m ≤ ∞) (b : Bool) {u : Ground E}
    (hu : ContDiff ℝ m u.uncurry) : IsCd m (sleeve b u) :=
  .of_support_zone hm (sleeve_support_mask ..) (fun _ _ => by
    rw [sleeve_comp]
    exact mask_cd contDiff_sleeveCut hm hu.contDiffAt)

protected theorem Ultra.GBound.sleeve (b : Bool) {u : Hy (Ground E)}
    (hu : ∀ y : Hy (V 4), JetAt B k a u.uncurry y) :
    sleeve b u ≲g[B, cdGauge k] a :=
  .of_support_zone (by norm_num) (.of_forall (fun h => sleeve_support_mask b _ h)) (fun y hy => by
    simp only [sleeve_comp]
    exact mask_jet contDiff_sleeveCut (hy.mono fun p => p.trans (by norm_num)) (hu y))

/-! ## Sector -/

namespace PRS

private theorem sector_ev_mask (b : Bool) (f : V 4 → E) {y : V 4}
    (hy : ‖sp y‖ ≤ 1 / 2) :
    (sector b f).uncurry =ᶠ[𝓝 y] (sleeveCut ∘ sp) • (f ∘ putAt b) := by
  filter_upwards [continuous_sp.norm.continuousAt.eventually
    (gt_mem_nhds (hy.trans_lt (by norm_num : (1:ℝ)/2 < 3 / 4)))] with w hw
  rw [Ground.uncurry_apply, sector_wrap_free _ _ _ hw, tx_sp]
  rfl

theorem sector_ev (b : Bool) (f : V 4 → E) {y : V 4} (hy : rad (sp y) < 0.14) :
    (sector b f).uncurry =ᶠ[𝓝 y] f ∘ putAt b := by
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (ge_mem_nhds hy)] with w hw
  rw [Ground.uncurry_apply, sector_apply _ _ _ hw, tx_sp, Function.comp_apply]

open Micro

private theorem sector_grid (b : Bool) (f : V 4 → E) (j : Λ 3) :
    (fun y => (sector b f).uncurry (y + tx 0 (grid j))) = (sector b f).uncurry := by
  funext y
  rw [Ground.uncurry_apply, Ground.uncurry_apply, sp_add, sp_tx, Pi.add_apply, tx_zero, add_zero]
  exact sector_per _ _ _ (mem_univ _) _ _

private theorem to_cube (y : V 4) : ∃ j : Λ 3, ‖sp (y + tx 0 (grid j))‖ ≤ 1 / 2 := by
  obtain ⟨j, hj⟩ := exists_wrap_grid (sp y)
  exact ⟨j, by rw [sp_add, sp_tx, hj]; exact norm_wrap _⟩

theorem sector_jnorm (b : Bool) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : V 4 → E) y, ‖sp y‖ ≤ 1 / 2 →
      ContDiffAt ℝ k f (putAt b y) →
      jnorm k (sector b f).uncurry y ≤ C * cnorm k f (putAt b y) := by
  obtain ⟨C, hp, hc⟩ := cnorm_put_comparison (E := E) b k
  obtain ⟨D, hq, hd⟩ := mask_bound (E := E) contDiff_sleeveCut k
  refine ⟨D * C, mul_pos hq hp, fun f y hy hf => ?_⟩
  rw [jnorm_congr (sector_ev_mask _ _ hy)]
  rcases le_or_gt (rad (sp y)) 0.16 with hr|hr
  · rw [mul_assoc]
    exact (hd _ _ hr ((contDiffAt_put_iff kinf).mpr hf)).trans
      (mul_le_mul_of_nonneg_left (hc _ _ hr hf).1 hq.le)
  · have he : (sleeveCut ∘ sp) • (f ∘ putAt b) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
        (le_mem_nhds hr)] with w hw
      change sleeveCut (sp w) • f (putAt b w) = 0
      rw [sleeveCut_zero (le_trans (by norm_num) (show 0.16 ≤ rad (sp w) from hw)), zero_smul]
    rw [jnorm_congr he, jnorm_zero_fun]
    exact mul_nonneg (mul_nonneg hq.le hp.le) (cnorm_nonneg ..)

end PRS

protected theorem Cyl.IsCd.sector {f : V 4 → E} (hf : IsCd m f) (hm : m ≤ ∞) (b : Bool) :
    ContDiff ℝ m (sector b f).uncurry := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  obtain ⟨j, hj⟩ := to_cube y
  rw [← sector_grid b f j]
  exact (ContDiffAt.congr_of_eventuallyEq
    (mask_cd contDiff_sleeveCut hm (hf.put hm b).contDiffAt)
    (sector_ev_mask _ _ hj)).comp y (contDiffAt_id.add contDiffAt_const)

protected theorem Ultra.GBound.sector {f : Hy (V 4 → E)} (hf : f ≲g[B, cdGauge k] a)
    (b : Bool) (y : Hy (V 4)) :
    JetAt B k a (sector b f).uncurry y := by
  obtain ⟨s, h, hs⟩ := hf
  obtain ⟨C, hp, hc⟩ := sector_jnorm (E := E) b k
  apply JetAt.of_bound (.mul_left (.const C) hs)
  filter_upwards [h] with i h
  change CdBall k _ _ at h
  refine ⟨(h.isCd.sector kinf b).contDiffAt, ?_⟩
  obtain ⟨j, hj⟩ := to_cube y
  rw [← sector_grid _ _ j, jnorm_comp_add_right]
  exact (hc _ _ hj (h.isCd.contDiffAt (putAt_ne _ _))).trans
    (mul_le_mul_of_nonneg_left (h.bound (putAt_ne _ _)) hp.le)

theorem Cyl.IsCd.of_sector {f : V 4 → E} (hm : m ≤ ∞) (h₀ : f 0 = 0)
    (h : ∀ b, ContDiff ℝ m (sector b f).uncurry) : IsCd m f :=
  .of_put hm h₀ fun b _ hy => (h b).contDiffAt.congr_of_eventuallyEq
    (sector_ev _ _ (hy.trans_lt (by norm_num))).symm

theorem Ultra.GBound.of_sector {f : Hy (V 4 → E)} (h₀ : Ev (f 0 = 0))
    (h : ∀ b (y : Hy (V 4)), JetAt B k a (sector b f).uncurry y) :
    f ≲g[B, cdGauge k] a :=
  .of_put h₀ fun b y hy => (h b y).congr
    (hy.mono fun p => (sector_ev _ _ (p.trans_lt (by norm_num))).symm)

/-! ## Thread -/

namespace PRS.House

theorem threadLevel_support (b : Bool) : Function.support (threadLevel b) ⊆ zone b 0.1385 := by
  intro x hx
  by_cases h : x ∈ port b
  · refine mem_zone.mpr ⟨h, le_of_not_gt fun h' => hx ?_⟩
    rw [threadLevel, indicator_of_mem h, Real.smoothTransition.zero_of_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h'.le) (by norm_num)
  · exact (hx (indicator_of_notMem h _)).elim

theorem threadLevel_one {x} (hx : x ∈ zone b 0.1381) : threadLevel b x = 1 := by
  obtain ⟨hp, hr⟩ := mem_zone.mp hx
  rw [threadLevel, indicator_of_mem hp, Real.smoothTransition.one_of_one_le]
  exact (le_div_iff₀ (by norm_num)).mpr (by linarith only [hr])

theorem threadCut_one {x} (hx : x ∈ zone b 0.1381) : threadCut b x = 1 := by
  rw [threadCut, threadLevel_one hx, Real.smoothTransition.one_of_one_le (by norm_num)]

theorem threadCut_zero {x} (hx : x ∉ zone b 0.1385) : threadCut b x = 0 := by
  have h : threadLevel b x = 0 := of_not_not fun h => hx (threadLevel_support _ h)
  rw [threadCut, h, Real.smoothTransition.zero_of_nonpos (by norm_num)]

theorem threadCut_support (b : Bool) : Function.support (threadCut b) ⊆ zone b 0.1385 :=
  fun _ hx => of_not_not fun h => hx (threadCut_zero h)

private def level (x : V 3) : ℝ :=
  Real.smoothTransition ((0.1385 - rad x) / 0.0004)

private def cutoff (x : V 3) : ℝ :=
  Real.smoothTransition (2 * level x - 1)

private theorem level_put (b : Bool) (y) : threadLevel b (putAt b y) = level (sp y) := by
  rw [threadLevel, indicator_of_mem (putAt_mem ..), getAt_putAt]; rfl

private theorem cutoff_put (b : Bool) (y) : threadCut b (putAt b y) = cutoff (sp y) := by
  rw [threadCut, level_put]; rfl

private theorem level_cd : ContDiff ℝ ∞ level := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 1) ?_
    filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds
      (show rad x < 0.1 by rw [hx, rad_zero]; norm_num))] with y hy
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by norm_num)).mpr (by linarith only [hy]))
  · exact Real.smoothTransition.contDiff.comp_contDiffAt _
      ((contDiffAt_const.sub (contDiffAt_rad hx)).div_const _)

private theorem cutoff_cd : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul level_cd).sub contDiff_const)

theorem threadLevel_isCd (b : Bool) : IsCd ∞ (threadLevel b) := by
  apply IsCd.of_support_zone le_rfl (threadLevel_support b)
  rw [show threadLevel b ∘ putAt b = level ∘ sp from funext (level_put b)]
  exact fun _ _ => (level_cd.comp contDiff_sp).contDiffAt

theorem threadCut_isCd (b : Bool) : IsCd ∞ (threadCut b) := by
  apply IsCd.of_support_zone le_rfl (threadCut_support b)
  rw [show threadCut b ∘ putAt b = cutoff ∘ sp from funext (cutoff_put b)]
  exact fun _ _ => (cutoff_cd.comp contDiff_sp).contDiffAt

theorem threadLevel_echo (b : Bool) (p : ℕ) : Echo p (threadLevel b) := by
  intro x
  by_cases hx : x ∈ zone b 0.1385
  · obtain ⟨y, _, rfl⟩ := hx
    rw [← putAt_dy, level_put, level_put, sp_add, sp_tx, add_zero]
  · have h : threadLevel b x = 0 := of_not_not fun h => hx (threadLevel_support _ h)
    rw [h]
    exact of_not_not fun h => hx (dy_mem_zone.mp (threadLevel_support _ h))

theorem threadCut_echo (b : Bool) (p : ℕ) : Echo p (threadCut b) :=
  fun _ => by rw [threadCut, threadCut, threadLevel_echo]

section
variable {F : Type} [AddCommGroup F] [Module ℝ F]

theorem thread_zero (u : V 4 → F) {x} (hx : x ∉ zone b 0.1385) :
    thread b u x = 0 := by rw [thread, threadCut_zero hx, zero_smul]

theorem thread_support (b : Bool) (u : V 4 → F) :
    Function.support (thread b u) ⊆ zone b 0.1385 :=
  fun _ hx => of_not_not fun h => hx (thread_zero _ h)

theorem thread_apply (b : Bool) (u : V 4 → F) {y} (hy : rad (sp y) ≤ 0.1381) :
    thread b u (putAt b y) = u y := by
  rw [thread, threadCut_one (putAt_mem_zone.mpr hy), getAt_putAt, one_smul]

theorem thread_ev (b : Bool) (u : V 4 → F) {y} (hy : rad (sp y) ≤ 0.138) :
    thread b u ∘ putAt b =ᶠ[𝓝 y] u := by
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
    (ge_mem_nhds (hy.trans_lt (by norm_num : (0.138 : ℝ) < 0.1381)))] with z hz
  exact thread_apply _ _ hz

private theorem thread_comp (b : Bool) (u : V 4 → F) :
    thread b u ∘ putAt b = (cutoff ∘ sp) • u := funext fun y => by
  rw [Function.comp_apply, thread, cutoff_put, getAt_putAt]; rfl

theorem thread_congr (b : Bool) {u v : V 4 → F}
    (h : ∀ y, rad (sp y) ≤ 0.1385 → u y = v y) :
    thread b u = thread b v := by
  funext x
  by_cases hx : x ∈ zone b 0.1385
  · rw [thread, thread, h _ (mem_zone.mp hx).2]
  · rw [thread_zero _ hx, thread_zero _ hx]

theorem thread_recenter (b : Bool) (p : ℤ) (u : V 4 → F) :
    thread b (fun y => u (y + tx (shift p) 0)) = recenter p (thread b u) := by
  funext x
  rw [recenter_apply]
  by_cases hx : x ∈ zone b 0.1385
  · obtain ⟨y, _, rfl⟩ := hx
    rw [← putAt_dy, thread, thread, getAt_putAt, getAt_putAt,
      cutoff_put, cutoff_put, sp_add, sp_tx, add_zero]
  · rw [thread_zero _ hx, thread_zero _ (mt dy_mem_zone.mp hx)]

theorem thread_echo (b : Bool) {p : ℕ} {u : V 4 → F}
    (hu : ∀ y, rad (sp y) ≤ 0.1385 → u (y + tx (shift p) 0) = u y) :
    Echo p (thread b u) :=
  congrFun ((thread_recenter ..).symm.trans (thread_congr b hu))

/-- Linear version of thread. -/
@[expose] def threadL (b : Bool) : (V 4 → F) →ₗ[ℝ] (V 4 → F) where
  toFun := thread b
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm ..

theorem threadL_apply (b : Bool) (u : V 4 → F) : threadL b u = thread b u := rfl

theorem thread_twists_c (b : Bool) {p : ℕ} {z : ℂ} {u : Fin 2 → V 4 → F}
    (hu : ∀ i y, rad (sp y) ≤ 0.1385 → u i (y + tx (shift p) 0) = cscale z u i y) (i) :
    recenter p (thread b (u i)) = cscale z (fun j => thread b (u j)) i :=
  ((thread_recenter ..).symm.trans (thread_congr b (hu i))).trans (map_cscale (threadL b) z u i)

theorem thread_twists (b : Bool) {p : ℕ} {z : Circle} {u : Fin 2 → V 4 → F}
    (hu : ∀ i y, rad (sp y) ≤ 0.1385 → u i (y + tx (shift p) 0) = cscale z u i y) :
    Twists p z (fun i => thread b (u i)) :=
  thread_twists_c b hu

end
end PRS.House

protected theorem Cyl.IsCd.thread (hm : m ≤ ∞) (b : Bool) {u : V 4 → E}
    (hu : ∀ y, rad (sp y) ≤ 0.1385 → ContDiffAt ℝ m u y) : IsCd m (thread b u) :=
  .of_support_zone hm (thread_support ..) fun y hy => by
    rw [thread_comp]
    exact mask_cd cutoff_cd hm (hu y hy)

protected theorem Ultra.GBound.thread (b : Bool) {u : Hy (V 4 → E)}
    (hu : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.1385) → JetAt B k a u y) :
    thread b u ≲g[B, cdGauge k] a :=
  .of_support_zone (by norm_num) (.of_forall (fun h => thread_support b _ h)) (fun y hy => by
    simp only [thread_comp]
    exact mask_jet cutoff_cd (hy.mono fun p => p.trans (by norm_num)) (hu y hy))

private theorem level_supp (b : Bool) (u : V 4 → E) :
    Function.support (fun x => threadLevel b x • u (getAt b x)) ⊆ zone b 0.1385 :=
  fun _ hx => threadLevel_support b (fun h => hx (by simp [h]))

private theorem level_comp (b : Bool) (u : V 4 → E) :
    (fun x => threadLevel b x • u (getAt b x)) ∘ putAt b = (level ∘ sp) • u :=
  funext fun _ => by rw [Function.comp_apply, level_put, getAt_putAt]; rfl

theorem Cyl.IsCd.thread_level (hm : m ≤ ∞) (b : Bool) {u : V 4 → E}
    (hu : ∀ y, rad (sp y) ≤ 0.1385 → ContDiffAt ℝ m u y) :
    IsCd m (fun x => threadLevel b x • u (getAt b x)) :=
  .of_support_zone hm (level_supp ..) fun y hy => by
    rw [level_comp]
    exact mask_cd level_cd hm (hu y hy)

theorem Ultra.GBound.thread_level (b : Bool) {u : Hy (V 4 → E)}
    (hu : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.1385) → JetAt B k a u y) :
    (fun x => threadLevel b x • u (getAt b x)) ≲g[B, cdGauge k] a :=
  .of_support_zone (by norm_num) (.of_forall (fun h => level_supp b _ h)) (fun y hy => by
    simp only [level_comp]
    exact mask_jet level_cd (hy.mono fun p => p.trans (by norm_num)) (hu y hy))

protected theorem Ultra.GBound.threadLevel (b : Bool) (k : ℕ) :
    threadLevel b ≲g[B, cdGauge k] 1 := by
  simpa using (GBound.thread_level b (B := B) (k := k) (u := fun _ => (1 : ℝ))
    (fun _ _ => JetAt.const (.const _)))

/-! ## Packing jets -/

namespace PRS

variable {ι : Type} [Fintype ι]

@[expose]
def spinL : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x i => ⟨x.1 i, x.2 i⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => by funext i; apply Complex.ext <;> simp
  }

@[expose]
def spinProj (j : Fin 2) : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z i => ![(z i).re, (z i).im] j
    map_add' := fun _ _ => by fin_cases j <;> rfl
    map_smul' := fun _ _ => by funext i; fin_cases j <;> simp
  }

theorem norm_spinL : ‖spinL (ι := ι)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [two_mul, Prod.norm_def]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    ((norm_le_pi_norm x.1 i).trans (le_max_left ..))
    ((norm_le_pi_norm x.2 i).trans (le_max_right ..)))

theorem norm_spinProj (j : Fin 2) : ‖spinProj (ι := ι) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [one_mul]
  refine le_trans ?_ (norm_le_pi_norm x i)
  fin_cases j
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

variable {u : Fin 2 → Ground (ι → ℝ)} {v : Ground (ι → ℂ)}

theorem spin_uncurry (u : Fin 2 → Ground (ι → ℝ)) :
    (spin u).uncurry = spinL ∘ (fun y => ((u 0).uncurry y, (u 1).uncurry y)) := rfl

theorem spin_symm_uncurry (v : Ground (ι → ℂ)) (i) :
    (spin.symm v i).uncurry = spinProj i ∘ v.uncurry := rfl

theorem contDiff_spin (hu : ∀ i, ContDiff ℝ m (u i).uncurry) :
    ContDiff ℝ m (spin u).uncurry := by
  rw [spin_uncurry]
  exact spinL.contDiff.comp ((hu _).prodMk (hu _))

theorem contDiff_spin_symm (hv : ContDiff ℝ m v.uncurry) (i) :
    ContDiff ℝ m (spin.symm v i).uncurry := by
  rw [spin_symm_uncurry]
  exact (spinProj i).contDiff.comp hv

theorem jnorm_spin {y} (hu : ∀ i, ContDiffAt ℝ k (u i).uncurry y) :
    jnorm k (spin u).uncurry y ≤
    2 * max (jnorm k (u 0).uncurry y) (jnorm k (u 1).uncurry y) := by
  rw [spin_uncurry, ← jnorm_prodMk (hu 0) (hu 1)]
  rw [Function.comp_def]
  exact (jnorm_clm_comp (spinL (ι := ι)) ((hu 0).prodMk (hu 1))).trans
    (mul_le_mul_of_nonneg_right (norm_spinL (ι := ι)) (jnorm_nonneg ..))

theorem jnorm_spin_symm {y} (hv : ContDiffAt ℝ k v.uncurry y) (i) :
    jnorm k (spin.symm v i).uncurry y ≤ jnorm k v.uncurry y := by
  rw [spin_symm_uncurry]
  rw [Function.comp_def]
  exact (jnorm_clm_comp (spinProj (ι := ι) i) hv).trans
    (mul_le_of_le_one_left (jnorm_nonneg ..) (norm_spinProj (ι := ι) i))

end PRS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
