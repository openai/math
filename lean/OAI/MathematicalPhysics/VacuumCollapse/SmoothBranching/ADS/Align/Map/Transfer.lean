module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Delay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Transform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Patch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Transfer of outer limits and leading terms

We repeatedly change coordinates in the exterior. Here we prove a
general transfer for `FarWorld` (the all-time properties at unlimited
core radii). It suffices that the change is soft (small on the radius
scale) and supported well inside the wall.

* Reformulate the limiting assertions as a common comparison to
  `emptyMetric` in radial-scale jets.
* Transport this by pullback in the **physical** picture.
* In particular the result is still sliced on this region, so
  we may transfer the equation too.

Also transfer leading terms:

* Use a `leading` family of physical mass terms with a free coefficient
  on the cross term.
* `Leads.deform`: if comparing to a smooth fill, read the new term
  off simply by pulling the fill and comparing to the new fill.
* `Leads.shear_change`: an explicit rule when the deformation is a shear
  to first order, keeping the same fill.

Also estimates for stationary backgrounds, physical/compact
conversions and the `inside` gauge.
Finally we prove the EF transfer `Delay.API`, including the log cost
and shear calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow

section

open Canvas Launch Ultra _root_.Set _root_.Filter
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

open Delay

variable {x y z : Hy (V 4)} {b : Budget} {L A : Hy ℝ}

theorem chi_bound_of_le {c : ℝ} (hx : Ev (χ x ≤ c)) : χ x ≲ 1 := by
  ugrow [hx, chi_nonneg x]

theorem one_lt_wall : (1 : ℝ) < π / 2 := by
  linarith only [Real.pi_gt_three]

theorem factor_pos_one {p : V 4} (hp : χ p < π / 2) : 0 < factor 1 p :=
  factor_pos zero_lt_one (by simpa only [one_mul])

theorem smooth_factor_one [Canvas.API] : ContDiff ℝ ∞ (factor 1) :=
  Canvas.API.smooth_factor.comp (contDiff_const.prodMk contDiff_id)

/-! ## Stationary estimates -/

def day (p : V 4) : V 4 := tx 0 (sp p)

@[simp] theorem sp_day (p : V 4) : sp (day p) = sp p := sp_tx ..

theorem patch_day (hc : χ x ≲ A) (hL : L ≲ A) :
    Patch .base x L A day :=
  .tx .zero (.space hc hL)

theorem day_near (hc : χ x ≲ 1) : ∃ p, Near (𝓝 p) (day x) :=
  exists_near (patch_day hc (.refl _)).val₀

theorem day_compact {c : ℝ} (hx : Ev (χ x ≤ c)) : ∃ p, Near (𝓝 p) (day x) ∧ χ p ≤ c := by
  obtain ⟨p, hp⟩ := day_near (chi_bound_of_le hx)
  refine ⟨p, hp, (hp.map_nhds continuous_chi.continuousAt).le (.const _) ?_⟩
  simpa only [χ, sp_day]

theorem patch_factor [Canvas.API] (hc : χ x ≲ 1) (hL : L ≲ 1) :
    Patch .base x L 1 (factor 1) :=
  ((patch_day hc hL).post_smooth smooth_factor_one).eq
    (.of_forall fun p => by simp only [Function.comp_apply, factor, sp_day])

theorem factor_lower [Canvas.API] (hx : Ev (χ x ≤ 1)) : 1 ≲ factor 1 x := by
  obtain ⟨p,hp,hc⟩ := day_compact hx
  have hlow := lower_of_near (hp.map_nhds smooth_factor_one.continuous.continuousAt)
    (factor_pos_one (hc.trans_lt one_lt_wall))
  simpa only [factor, sp_day] using hlow

theorem patch_factor_inv [Canvas.API] (hx : Ev (χ x ≤ 1)) (hL : L ≲ 1) :
    Patch .base x L 1 (fun q => (factor 1 q)⁻¹) :=
  ((patch_factor (chi_bound_of_le hx) hL).inv (by ugrow [])
    (Budget.base.of_bound (factor_lower hx))).mono (by ugrow [])

theorem patch_empty [Canvas.EmptyAPI] (hc : χ x ≲ 1) (hL : L ≲ 1) :
    Patch .base x L 1 emptyMetric :=
  ((patch_day hc hL).post_smooth EmptyAPI.smooth).eq
    (.of_forall fun p => emptyMetric_eq_of_sp (sp_day p).symm)

theorem sliced_close [Canvas.EmptyAPI] (hx : Ev (χ x ≤ π / 2))
    {v : Hy (Mat 4 4)} (hv : ‖v - emptyMetric x‖ ≺ 1)
    (hs : Ev (v.IsSymm)) : Ev (Sliced v) := by
  obtain ⟨p,hp,hc⟩ := day_compact hx
  have h : Near (𝓝 (emptyMetric p)) (emptyMetric x) :=
    (hp.map_nhds EmptyAPI.smooth.continuous.continuousAt).congr
      (.of_forall (emptyMetric_eq_of_sp (sp_day x)))
  have hp' : χ p < π := hc.trans_lt (half_lt_self Real.pi_pos)
  exact (near_also h hv).tendsto.eventually_sliced (EmptyAPI.sliced hp') hs

/-! ## Physical conversion -/

def skin (x : V 4) := (factor 1 x ^ 2)⁻¹

theorem skin_smooth [Canvas.API] {p : V 4} (hp : χ p < π / 2) :
    ContDiffAt ℝ ∞ skin p :=
  (smooth_factor_one.contDiffAt.pow 2).inv (pow_ne_zero _ (factor_pos_one hp).ne')

theorem patch_skin [Canvas.API] (hx : Ev (χ x ≤ 1)) (hL : L ≲ 1) :
    Patch .base x L 1 skin :=
  (((patch_factor_inv hx hL).pow 2).mono (B := 1) (by ugrow [])).eq
    (.of_forall fun _ => (inv_pow ..).symm)

variable {g g' : Hy (V 4 → Mat 4 4)}

namespace Patch

protected theorem phys [Canvas.API] (hg : Patch b x L A g)
    (hx : Ev (χ x ≤ 1)) (hL : L ≲ 1) :
    Patch b x L A (phys 1 g) :=
  (((patch_skin hx hL).weaken b).smul hg).mono (by ugrow [])

theorem phys_sub [Canvas.API] (hg : Patch b x L A (g - g'))
    (hx : Ev (χ x ≤ 1)) (hL : L ≲ 1) :
    Patch b x L A (phys 1 g - phys 1 g') :=
  (hg.phys hx hL).eq (.of_forall fun _ => (smul_sub ..).symm)

protected theorem coat [Canvas.API] (hg : Patch b x L A g)
    (hx : χ x ≲ 1) (hL : L ≲ 1) :
    Patch b x L A (coat 1 g) :=
  ((((patch_factor hx hL).pow 2).weaken b).smul hg).mono (by ugrow [])

theorem of_phys_sub [Canvas.API] (hg : Patch b x L A (phys 1 g - phys 1 g'))
    (hx : Ev (χ x ≤ 1)) (hL : L ≲ 1) :
    Patch b x L A (g - g') := by
  refine (hg.coat (chi_bound_of_le hx) hL).congr ?_
  exact hx.mono fun hx => by
    filter_upwards [continuous_chi.continuousAt.eventually
      (gt_mem_nhds (hx.trans_lt one_lt_wall))] with q hq
    have h : 1 * rad (sp q) < π / 2 := (one_mul _).trans_lt hq
    rw [Canvas.coat, Pi.sub_apply, Pi.sub_apply, smul_sub,
      ← Canvas.coat, ← Canvas.coat, coat_phys zero_lt_one h, coat_phys zero_lt_one h]

end Patch

theorem faint_phys_iff [Canvas.API] (hx : Ev (χ x ≤ 1)) (hL : L ≲ 1) :
    Faint x L (phys 1 g - phys 1 g') ↔ Faint x L (g - g') := by
  constructor
  · rintro ⟨_,h,hp⟩
    exact ⟨_,h,hp.of_phys_sub hx hL⟩
  · rintro ⟨_,h,hp⟩
    exact ⟨_,h,hp.phys_sub hx hL⟩

/-! ### Growth from an axial value -/

theorem segment_chi {x y z : V 4} (hz : z ∈ segment ℝ x y) {c : ℝ}
    (hx : χ x ≤ c) (hy : χ y ≤ c) : χ z ≤ c := by
  obtain ⟨a,b,ha,hb,h,rfl⟩ := hz
  unfold χ
  rw [sp_add, sp_smul, sp_smul]
  apply (rad_add_le ..).trans
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, h, one_mul])

theorem segment_time {x y z : V 4} (hz : z ∈ segment ℝ x y) {c : ℝ}
    (hx : |x 0| ≤ c) (hy : |y 0| ≤ c) : |z 0| ≤ c := by
  obtain ⟨a,b,ha,hb,h,rfl⟩ := hz
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, h, one_mul])

theorem phys_axis {p : V 4} (hp : sp p = 0) (g : V 4 → Mat 4 4) :
    phys 1 g p = g p := by
  simp only [phys, factor, hp, rad_zero, mul_zero, Real.cos_zero, one_pow, inv_one, one_smul]

theorem phys_eta [Canvas.API] (y : Hy (V 4)) (hx : Ev (χ x ≤ 1))
    (hy : Ev (sp y = 0)) (hd : ‖x - y‖ ≲[b] χ x)
    (hc : ‖g y - eta 4‖ ≲[b] χ x)
    (hg : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ x y) → Patch b z 1 1 g) :
    Patch b x (χ x) (χ x) (phys 1 g - fun _ => eta 4) := by
  have hf := b.of_bound (chi_bound_of_le hx)
  have hp := Patch.centered_at (A := 1) (f := phys 1 g) y (fun z hz =>
    ((hg z hz).phys (filter_all _ => segment_chi ¡hz ¡hx (by
      simp only [χ, ¡hy, rad_zero]; exact zero_le_one)) (.refl _)).one_jet) hf hd
  refine ((hp.mono (B := χ x) (by ugrow [])).add (.const hc)).eq ?_
  exact hy.mono fun h _ => by rw [Pi.add_apply, phys_axis h, sub_add_sub_cancel, Pi.sub_apply]

theorem axis_dist (x : Hy (V 4)) : ‖x - tx (x 0) 0‖ ≲ χ x := by
  apply point_bound₀
  · simp only [χ, sp_sub, sp_tx, sub_zero]
    exact .refl _
  · simp only [Pi.sub_apply, tx_zero, sub_self]
    exact .zero

theorem phys_empty_eta [Canvas.API] [EmptyAPI] (hx : χ x ≺ 1) :
    Faint x (χ x) (phys 1 emptyMetric - fun _ => eta 4) := by
  refine ⟨_, hx, ?_⟩
  have h : Ev (χ x ≤ 1) := by ugrow [hx]
  refine phys_eta (tx (x 0) 0) h (.of_forall (sp_tx ..))
    (Budget.base.of_bound (axis_dist x)) ?_ ?_
  · simp only [emptyMetric_center (sp_tx ..), sub_self, norm_zero]
    exact .zero
  · intro z hz
    have h' : Ev (χ z ≤ 1) :=
      filter_all _ => segment_chi ¡hz ¡h (by simp [χ])
    exact patch_empty (chi_bound_of_le h') (.refl _)

theorem faint_phys_eta_iff [Canvas.API] [EmptyAPI] (hx : χ x ≺ 1) :
    Faint x (χ x) (phys 1 g - fun _ => eta 4) ↔ Faint x (χ x) (g - emptyMetric) := by
  rw [← faint_phys_iff (g := g) (by ugrow [hx]) (by ugrow [hx])]
  exact ⟨fun h => h.trans (phys_empty_eta hx).swap, fun h => h.trans (phys_empty_eta hx)⟩

/-! ## The inside gauge -/

section

variable {f u : V 4 → V 4} {p : V 4}

theorem inside_agree (he : f =ᶠ[𝓝 p] u) : (inside f).Agree (inside u) p := by
  refine ⟨he, ?_⟩
  filter_upwards [he] with q hq
  simp only [inside, hq]

theorem inside_ident (he : f =ᶠ[𝓝 p] id) : (inside f).Agree Gauge.ident p := by
  refine (inside_agree he).trans ⟨.rfl, Eventually.of_forall fun q => ?_⟩
  simp only [inside, Gauge.ident, id_eq]
  split
  · next h => exact div_self (factor_pos_one (h.trans one_lt_wall)).ne'
  · rfl

theorem inside_act_id [Gauge.API] (he : f =ᶠ[𝓝 p] id) (g : V 4 → Mat 4 4) :
    (inside f).act g =ᶠ[𝓝 p] g := by
  simpa only [Gauge.API.ident_act] using Gauge.API.agree_act (inside_ident he) g

theorem inside_scale (hp : χ p < 1) :
    (inside f).scale =ᶠ[𝓝 p] fun q => factor 1 q / factor 1 (f q) := by
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  exact ite_eq_left hq

theorem inside_phys (f : V 4 → V 4) (g : V 4 → Mat 4 4) (hp : χ p < 1) :
    phys 1 ((inside f).act g) =ᶠ[𝓝 p] Coord.pullback f (phys 1 g) := by
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hp), inside_scale (f := f) hp]
    with q hq he
  have h := (factor_pos_one (hq.trans one_lt_wall)).ne'
  rw [phys, Gauge.act, he, div_pow, div_eq_mul_inv, smul_smul,
    inv_mul_cancel_left₀ (pow_ne_zero _ h), Coord.pullback, Coord.pullback, phys, smul_pull]
  rfl

theorem inside_smooth_scale [Canvas.API] (hp : χ p < 1) (ht : χ (f p) < π / 2)
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (inside f).scale p :=
  (smooth_factor_one.contDiffAt.div (smooth_factor_one.contDiffAt.comp _ hf)
    (factor_pos_one ht).ne').congr_of_eventuallyEq (inside_scale hp)

theorem inside_good [Canvas.API] (hp : χ p < 1) (ht : χ (f p) < π / 2)
    (hf : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ f z)
    (hd : ∀ᶠ z in 𝓝 p, (jacmat f z).det ≠ 0) :
    ∀ᶠ z in 𝓝 p, (inside f).Good z := by
  have hs := continuous_chi.continuousAt.eventually (gt_mem_nhds hp)
  have ht' := (continuous_chi.continuousAt.comp hf.self_of_nhds.continuousAt).eventually
    (gt_mem_nhds ht)
  have hc : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (inside f).scale z := by
    filter_upwards [hs, ht', hf] with _ a b c using inside_smooth_scale a b c
  filter_upwards [hs, ht', hf.eventually_nhds, hc.eventually_nhds, hd] with z a b c d e
  have hz : χ z < π / 2 := a.trans one_lt_wall
  have ht : χ (f z) < π / 2 := b
  refine ⟨hz.le, ht.le, c, d, e, ?_, ?_⟩
  · rw [(inside_scale a).self_of_nhds]
    exact div_pos (factor_pos_one hz) (factor_pos_one ht)
  · rw [(inside_scale a).self_of_nhds]
    exact (div_mul_cancel₀ _ (factor_pos_one ht).ne').symm

end

variable {f : Hy (V 4 → V 4)}

theorem inside_phys_ev (f : Hy (V 4 → V 4)) (g : Hy (V 4 → Mat 4 4)) (hx : Ev (χ x < 1)) :
    Ev (phys 1 ((inside f).act g) =ᶠ[𝓝 x] Coord.pullback f (phys 1 g)) :=
  hx.mono fun hx => inside_phys _ _ hx

theorem Soft.good [Canvas.API] (hf : Soft x f) (hx : Ev (χ x < 1)) :
    Ev (∀ᶠ z in 𝓝 x, (inside f).Good z) := by
  have ht := hf.near.chi_lt (hx.mono fun h => h.le) one_lt_wall
  filter_upwards [hx, ht, hf.smooth, hf.det_ne] with _ p t s d using inside_good p t s d

/-! ## Point test -/

structure Pass (x : Hy (V 4)) (g : Hy (V 4 → Mat 4 4)) : Prop where
  solution : Ev (Solution 1 ∞ g x)
  close : Faint x (χ x) (g - emptyMetric)

namespace Pass

theorem congr [Canvas.API] (hg : Pass x g) (he : Ev (g' =ᶠ[𝓝 x] g)) :
    Pass x g' where
  solution := by
    filter_upwards [hg.solution, he] with _ h e using Canvas.API.solution_congr h e.symm
  close := hg.close.congr (he.mono fun h => h.sub .rfl)

variable [Canvas.API] [EmptyAPI]

private theorem pull_close (hx : Ev (χ x ≤ 0.8)) (hf : Soft x f) (hg : Pass (f x) g) :
    Faint x (χ x) ((inside f).act g - emptyMetric) := by
  have hp : Ev (χ x < 1) := hx.mono fun h => h.trans_lt (by norm_num)
  have ht := (hf.near.chi_lt hx (show (0.8 : ℝ) < 1 by norm_num)).mono fun h => h.le
  rw [← faint_phys_iff (hp.mono fun h => h.le) hf.finite]
  have hg' := (faint_phys_iff ht (chi_bound_of_le ht)).mpr hg.close
  refine (hf.pullback_faint hg' ?_).congr ((inside_phys_ev _ _ hp).mono fun h => h.sub .rfl)
  intro z hz
  have ht' := (hz.chi_lt hx (show (0.8 : ℝ) < 1 by norm_num)).mono fun h => h.le
  have hc := chi_bound_of_le ht'
  exact (patch_empty hc hc).phys ht' hc

theorem act [Gauge.API] (hx : Ev (χ x ≤ 0.8)) (hf : Soft x f) (hg : Pass (f x) g) :
    Pass x ((inside f).act g) := by
  have hc := pull_close hx hf hg
  have hp : Ev (χ x < 1) := hx.mono fun h => h.trans_lt (by norm_num)
  refine ⟨?_, hc⟩
  have hs : Ev (Sliced ((inside f).act g x)) := by
    refine sliced_close (hp.mono fun h => (h.trans one_lt_wall).le) hc.val ?_
    filter_upwards [hg.solution] with i hg
    exact (hg.sliced.isSymm.pull _).smul _
  filter_upwards [hf.good hp, hg.solution, hs] with i hf hg hs
  exact Gauge.API.solution_act hf.self_of_nhds (fun _ => hf) hg hs

end Pass

/-! ## Time translations -/

def later (t : ℝ) (p : V 4) : V 4 := p + tx t 0

@[simp] theorem later_time (t : ℝ) (p : V 4) : later t p 0 = p 0 + t := by
  simp only [later, Pi.add_apply, tx_zero]

@[simp] theorem sp_later (t : ℝ) (p : V 4) : sp (later t p) = sp p := by
  simp only [later, sp_add, sp_tx, add_zero]

@[simp] theorem chi_later (t : ℝ) (p : V 4) : χ (later t p) = χ p := by
  simp only [χ, sp_later]

theorem Patch.time_shift (t : Hy ℝ) (hg : Patch b (later t x) L A g) :
    Patch b x L A (shift t g) :=
  hg.zoom.congr (.of_forall (Eventually.of_forall fun z => by
    simp only [shift, later]; rw [add_right_comm]))

theorem Faint.time_shift (t : Hy ℝ) (hg : Faint (later t x) L g) :
    Faint x L (shift t g) := by
  obtain ⟨_,h,hg⟩ := hg
  exact ⟨_, h, hg.time_shift t⟩

theorem Pass.time_shift [Canvas.API] (t : Hy ℝ) (hg : Pass (later t x) g) :
    Pass x (shift t g) where
  solution := hg.solution.mono fun h => Canvas.API.solution_shift h
  close := by
    have hc := hg.close
    simp only [chi_later] at hc
    exact (hc.time_shift t).eq (.of_forall fun q => congrArg (shift t g q - ·)
      (emptyMetric_eq_of_sp (sp_later t q).symm))

/-! ## Through the outer region -/

section

variable [Request] [Design]

/-- Inverse core radius. -/
abbrev frac [Moment] (x : V 4) : ℝ := m / χ x

/-- Cost allowed for the error after the leading mass term. -/
abbrev err [Moment] (x : V 4) : ℝ := m + frac x ^ 2

/-- Displacement scale for the delay and blend maps. -/
abbrev fee [Moment] (x : V 4) : ℝ := m * (1 + |Real.log (χ x / m)|)

variable [Scene]

theorem ev_m_pos : Ev (0 < m) := .of_forall m_pos

theorem m_tiny : m ≺ 1 := by
  have h : Ev (m < d) := .of_forall ((m_lt_M.trans M_lt_h).trans h_lt_d)
  ugrow [ev_m_pos, h, d_small]

/-- Unlimited core radius, through the wall. -/
structure Outer (x : Hy (V 4)) : Prop where
  large : m ≺ χ x
  wall : Ev (χ x ≤ π / 2)

namespace Outer

theorem finite (hx : Outer x) : χ x ≲ 1 := chi_bound_of_le hx.wall

theorem pos (hx : Outer x) : Ev (0 < χ x) := by ugrow [hx.large, chi_nonneg x]

theorem nz (hx : Outer x) : Ev (χ x ≠ 0) := by ugrow [hx.large]

theorem one (h : m ≺ χ x) (hx : Ev (χ x ≤ 1)) : Outer x :=
  ⟨h, hx.mono fun hx => hx.trans one_lt_wall.le⟩

theorem near (hx : Outer x) (hi : Ev (χ x ≤ 1)) (hy : Nearby x y) : Outer y :=
  ⟨by ugrow [hx.large, hy.down],
    (hy.chi_lt hi one_lt_wall).mono fun h => h.le⟩

theorem shift (t : Hy ℝ) (hx : Outer x) : Outer (later t x) := by
  constructor
  · simpa only [chi_later] using hx.large
  · simpa only [chi_later] using hx.wall

end Outer

namespace Delay.FarWorld

variable [Canvas.API] [EmptyAPI]

theorem pass (hg : FarWorld g) (hx : Outer x) : Pass x g := by
  refine ⟨hg.solution hx.large hx.wall, ?_⟩
  by_cases h : 1 ≲ χ x
  · exact Faint.of_jet (hg.macro_limit h hx.wall) hx.finite
  · have h' : χ x ≺ 1 := h
    exact (faint_phys_eta_iff h').mp (hg.ann_limit hx.large h')

theorem of_pass (hg : ∀ x : Hy (V 4), Outer x → Pass x g) : FarWorld g where
  solution h hw := (hg _ ⟨h, hw⟩).solution
  ann_limit {p} h hp :=
    (faint_phys_eta_iff hp).mpr (hg p (.one h (by ugrow [hp]))).close
  macro_limit {p} hp hw := (hg p ⟨by ugrow [m_tiny, hp], hw⟩).close.jet hp

theorem congr (hg : FarWorld g)
    (he : ∀ x : Hy (V 4), Outer x → Ev (g' =ᶠ[𝓝 x] g)) :
    FarWorld g' :=
  of_pass fun x hx => (hg.pass hx).congr (he x hx)

theorem time_shift (t : Hy ℝ) (hg : FarWorld g) : FarWorld (shift t g) :=
  of_pass fun _ hx => (hg.pass (hx.shift t)).time_shift t

theorem act [Gauge.API] (f : Hy (V 4 → V 4)) (hg : FarWorld g)
    (hf : ∀ x : Hy (V 4), Outer x → Ev (χ x ≤ 0.8) → Soft x f)
    (ho : ∀ x : Hy (V 4), Outer x → Ev (0.8 < χ x) → Ev (f =ᶠ[𝓝 x] id)) :
    FarWorld ((inside f).act g) := by
  apply of_pass
  intro x hx
  by_cases h : Ev (χ x ≤ 0.8)
  · have sf := hf x hx h
    have hy := hx.near (h.mono fun h => h.trans (by norm_num)) sf.near
    exact (hg.pass hy).act h sf
  · have h' : Ev (0.8 < χ x) := by ugrow [h]
    exact (hg.pass hx).congr ((ho x hx h').mono fun h => inside_act_id h _)

end Delay.FarWorld

/-! ## Scale helpers -/

theorem ev_h_pos : Ev (0 < h) := .of_forall h_pos
theorem ev_M_pos : Ev (0 < M) := .of_forall M_pos
theorem ev_r0_pos : Ev (0 < r0) := .of_forall r0_pos

theorem h_tiny : h ≺ 1 := by
  have hd : Ev (h < d) := .of_forall h_lt_d
  ugrow [hd, ev_h_pos, d_small]

theorem M_tiny : M ≺ 1 := by
  have hh : Ev (M < h) := .of_forall M_lt_h
  ugrow [hh, ev_M_pos, h_tiny]

theorem r0_tiny : r0 ≺ 1 := by
  have hh : Ev (r0 < h) := .of_forall r0_lt_h
  ugrow [hh, ev_r0_pos, h_tiny]

omit [Request] [Design] [Scene] in
private theorem huge_of_tiny (hp : Ev (0 < L)) (ht : L ≺ 1) : Huge 0 L⁻¹ := by
  intro a ha
  obtain ⟨c,hc⟩ := std_zero_iff.mp ha
  ugrow [hp, ht, hc]

theorem huge_h : Huge 0 h⁻¹ := huge_of_tiny ev_h_pos h_tiny

theorem huge_r0 : Huge 0 r0⁻¹ := huge_of_tiny ev_r0_pos r0_tiny

theorem same_h : h ≐[bh] 1 := by
  ugrow [ev_h_pos, huge_h.same_poly]

theorem same_r0 : r0 ≐[b0] 1 := by
  ugrow [ev_r0_pos, huge_r0.same_poly]

theorem bh_le_b0 : bh ≤ b0 := by
  have hr : Ev (r0 < h) := .of_forall r0_lt_h
  refine (huge_h.poly_le_iff (Budget.poly_powers ..)).mpr ?_
  ugrow [ev_r0_pos, hr, same_r0]

theorem log_m_bound [Sparse] : Real.log m ≲[bh] 1 := by
  have he : Ev (Real.log m = S 800 * Real.log d) := .of_forall (Real.log_rpow d_pos _)
  have hh : Nat.cast (S 800) * Real.log d ≲[bh] 1 := by price [same_h]
  ugrow [he, hh]

theorem m_r0 [Sparse] : m ≺[bh] r0 := by
  rw [show bh = Budget.poly 0 h⁻¹ from rfl, huge_h.strict_poly_iff]
  intro a ha
  obtain ⟨c,hc⟩ := std_zero_iff.mp ha
  suffices hh : Ev ((h⁻¹)^c * |m| < |r0|) from
    filter_all _ => by rw [¡hc]; exact ¡hh
  unfold r0
  price []

namespace Outer

theorem frac_tiny (hx : Outer x) : frac x ≺ 1 := by
  unfold frac; ugrow [hx.large]

theorem frac_mul (hx : Outer x) : frac x * χ x ≐ m := by
  unfold frac; ugrow [hx.nz]

theorem err_bound (hx : Outer x) : err x ≲ frac x := by
  unfold err
  ugrow [hx.frac_tiny, hx.frac_mul, hx.finite]

theorem log_nonneg (hx : Outer x) : Ev (0 ≤ Real.log (χ x / m)) := by
  have h' : Ev (1 ≤ χ x / m) := by ugrow [hx.large, hx.pos, ev_m_pos]
  exact h'.mono fun h => Real.log_nonneg h

theorem fee_tiny (hx : Outer x) : fee x ≺ χ x := by
  have hu : Ev (Real.log (χ x / m) / 2 ≤ Real.sqrt (χ x / m) - 1) :=
    hx.pos.mono fun hp => by
      have hp' := div_pos hp m_pos
      rw [← Real.log_sqrt hp'.le]
      exact Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp')
  unfold fee
  ugrow [hu, hx.log_nonneg, hx.large, hx.pos, ev_m_pos]

theorem log_bound [Sparse] (hx : Outer x) : Real.log (χ x / m) ≲[bh] 1 := by
  have hu : Ev (Real.log (χ x / m) ≤ Real.log (π / 2) - Real.log m) := by
    filter_upwards [hx.pos, hx.wall] with i hp hw
    rw [Real.log_div hp.ne' m_pos.ne']
    exact sub_le_sub_right (Real.log_le_log hp hw) _
  ugrow [hu, hx.log_nonneg, log_m_bound]

theorem fee_bound [Sparse] (hx : Outer x) : fee x ≲[bh] m := by
  unfold fee; ugrow [hx.log_bound]

end Outer

theorem m_fee (x : Hy (V 4)) : m ≲ fee x := by
  unfold fee; ugrow []

theorem m_err (x : Hy (V 4)) : m ≲ err x := by
  unfold err; ugrow [ev_m_pos]

theorem sq_err (x : Hy (V 4)) : frac x ^ 2 ≲ err x := by
  unfold err; ugrow [ev_m_pos]

theorem Nearby.frac_same (h : Nearby x y) : frac y ≐ frac x := by
  unfold frac; ugrow [h.comp]

theorem Nearby.err_same (h : Nearby x y) : err y ≐ err x := by
  unfold err; ugrow [ev_m_pos, h.frac_same]

end

/-! ## Leading terms -/

def strain (u : Mat 4 4) : Mat 4 4 := uᵀ * eta 4 + eta 4 * u

def tilt (x : V 4) : Mat 4 4 := Matrix.vecMulVec ds (dr x)

theorem strain_add (u v : Mat 4 4) : strain (u + v) = strain u + strain v := by
  simp only [strain, Matrix.transpose_add, add_mul, mul_add]
  exact add_add_add_comm ..

theorem strain_sub (u v : Mat 4 4) : strain (u - v) = strain u - strain v := by
  simp only [strain, Matrix.transpose_sub, sub_mul, mul_sub]
  exact sub_add_sub_comm ..

theorem strain_smul (u : Mat 4 4) (a : ℝ) : strain (a • u) = a • strain u := by
  simp only [strain, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

theorem eta_ds : eta 4 *ᵥ ds = -ds := by
  change timeFlip (tx 1 0) = -tx 1 0
  rw [timeFlip_tx, ← tx_neg, neg_zero]

theorem eta_dr (x : V 4) : eta 4 *ᵥ dr x = dr x := by
  change timeFlip (dr x) = dr x
  rw [dr, timeFlip_tx, neg_zero]

theorem strain_tilt (x : V 4) :
    strain (tilt x) = -Matrix.vecMulVec (dr x) ds - Matrix.vecMulVec ds (dr x) := by
  rw [strain, tilt, Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.mulVec_transpose, (isSymm_eta _).eq, eta_ds,
    Matrix.neg_vecMulVec, Matrix.vecMulVec_neg, sub_eq_add_neg]

theorem du_eq (x : V 4) : du x = ds - dr x := by
  rw [du, ds, dr, dir, ← tx_sub, zero_sub, sub_zero, neg_smul]

theorem pull_eta_sub (J : Mat 4 4) :
    pull (eta 4) J - eta 4 = strain (J - 1) + pull (eta 4) (J - 1) := by
  simp only [strain, pull, Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub,
    one_mul, mul_one]
  abel

protected theorem Patch.strain (hg : Patch b x L A g) : Patch b x L A (strain ∘ g) :=
  ((hg.transpose.matmul (.fixed (eta 4))).mono (by ugrow [])).add
    (((Patch.fixed (eta 4)).matmul hg).mono (by ugrow []))

theorem patch_dr (hx : Ev (0 < χ x)) : Patch .base x (χ x) 1 dr :=
  .tx .zero (Patch.angular hx)

theorem patch_tilt (hx : Ev (0 < χ x)) : Patch .base x (χ x) 1 tilt :=
  ((Patch.fixed ds).vecMulVec (patch_dr hx)).mono (by ugrow [])

variable [Request] [Design]

section
variable [Moment]

def amount (μ : ℝ) (x : V 4) : ℝ := 2 * μ * frac x

def shear (a μ : ℝ) (x : V 4) : Mat 4 4 := (a * amount μ x) • tilt x

/-- Leading term with a coefficient `k` on the cross part. -/
def leading (k μ : ℝ) (x : V 4) : Mat 4 4 :=
  massDiag μ x + strain (shear k μ x)

theorem leading_add (k a μ : ℝ) :
    leading (k+a) μ = leading k μ + strain ∘ shear a μ := by
  funext x
  simp only [leading, shear, Pi.add_apply, Function.comp_apply, add_mul, add_smul, strain_add,
    add_assoc]

theorem leading_zero (μ : ℝ) : leading 0 μ = massDiag μ := by
  funext x
  rw [leading, shear, strain_smul, zero_mul, zero_smul, add_zero]

theorem leading_one (μ : ℝ) : leading 1 μ = massFront μ := by
  funext x
  rw [leading, shear, massDiag, one_mul, strain_smul, strain_tilt, amount, frac, χ,
    ← smul_add, massFront, du_eq, Matrix.sub_vecMulVec,
    Matrix.vecMulVec_sub, Matrix.vecMulVec_sub]
  congr 1
  abel

theorem rev_leading (k μ : ℝ) : rev (leading k μ) = leading (-k) μ := by
  funext x
  have hdr : dr (timeFlip x) = dr x := by simp only [dr, sp_timeFlip]
  simp only [rev, leading, massDiag, shear, strain_smul, strain_tilt, amount, frac, χ,
    sp_timeFlip, hdr, add_pull, smul_pull, sub_pull, neg_pull, pull_vecMulVec,
    (isSymm_eta _).eq, eta_dr, eta_ds, Matrix.vecMulVec_neg, Matrix.neg_vecMulVec, neg_neg]
  rw [neg_mul, neg_smul, ← smul_neg, neg_sub, sub_neg_eq_add, sub_neg_eq_add, add_comm
    (Matrix.vecMulVec (dr x) ds)]

theorem shift_leading (t k μ : ℝ) : shift t (leading k μ) = leading k μ := by
  funext x
  simp only [shift, leading, massDiag, shear, amount, tilt, frac, χ, dr, sp_add, sp_tx, add_zero]

end

variable [Scene] {μ : Hy ℝ}

theorem patch_frac (hx : Ev (0 < χ x)) :
    Patch .base x (χ x) (frac x) frac :=
  (Patch.const_real m).div (Patch.chi hx) (by ugrow [hx]) (.refl _)

theorem patch_amount (hx : Ev (0 < χ x)) (hμ : μ ≲ 1) :
    Patch .base x (χ x) (frac x) (amount μ) :=
  ((Patch.const_real (2*μ)).mul (patch_frac hx)).mono (by ugrow [hμ])

theorem patch_shear (a : ℝ) (hx : Ev (0 < χ x)) (hμ : μ ≲ 1) :
    Patch .base x (χ x) (frac x) (shear a μ) :=
  (((Patch.fixed a).mul (patch_amount hx hμ)).smul (patch_tilt hx)).mono (by ugrow [])

theorem patch_massDiag (hx : Ev (0 < χ x)) (hμ : μ ≲ 1) :
    Patch .base x (χ x) (frac x) (massDiag μ) := by
  have hs : Patch .base x (χ x) 1 (fun _ => ds) := .fixed ds
  have hr := patch_dr hx
  exact ((patch_amount hx hμ).smul ((hs.vecMulVec hs).add (hr.vecMulVec hr))).mono (by ugrow [])

theorem patch_leading (k : ℝ) (hx : Ev (0 < χ x)) (hμ : μ ≲ 1) :
    Patch .base x (χ x) (frac x) (leading k μ) :=
  (patch_massDiag hx hμ).add (patch_shear k hx hμ).strain

/-- Expansion at `x`; arguments `g`, `u` are physical. -/
def Leads (x : Hy (V 4)) (g u : Hy (V 4 → Mat 4 4)) (k : ℝ) (μ : Hy ℝ) : Prop :=
  Patch bh x (χ x) (err x) (g - u - leading k μ)

variable {k k' : ℝ} {u u' : Hy (V 4 → Mat 4 4)}

theorem Leads.patch (hg : Leads x g u k μ) :
    Patch bh x (χ x) (err x) (g - u - leading k μ) := hg

theorem Leads.compare (hg : Leads x g u k μ) (hx : Outer x) (hμ : μ ≲ 1) :
    Patch bh x (χ x) (frac x) (g - u) :=
  (hg.patch.mono (bh.of_bound hx.err_bound)).of_sub ((patch_leading k hx.pos hμ).weaken bh)

theorem Leads.congr (hg : Leads x g u k μ) (he : Ev (g' =ᶠ[𝓝 x] g)) :
    Leads x g' u k μ :=
  hg.patch.congr (he.mono fun h => (h.sub .rfl).sub .rfl)

/-- The leading term is stable to a small deformation itself; its
transport error is the product of two small factors. -/
theorem Soft.pull_leading (hf : Soft x f) (k : ℝ) (hμ : μ ≲ 1)
    (hd : Patch bh x (χ x) A (f - id))
    (herr : frac x * (A / χ x) ≲[bh] err x) :
    Patch bh x (χ x) (err x) (Coord.pullback f (leading k μ) - leading k μ) := by
  refine (hf.reg.pullback_sub hd ?_).mono herr
  intro z hz
  have h := hf.near.along_rev hz
  exact (((patch_leading k h.symm.pos hμ).near_rescale h).weaken bh).mono
    (bh.of_bound h.frac_same.1)

/-- The change of leading term reads off just from pulling the fill. -/
theorem Leads.deform (hf : Soft x f) (hg : Leads (f x) g u k μ) (hμ : μ ≲ 1)
    (hd : Patch bh x (χ x) A (f - id))
    (herr : frac x * (A / χ x) ≲[bh] err x)
    (hfill : Patch bh x (χ x) (err x)
      (Coord.pullback f u - u' - (leading k' μ - leading k μ))) :
    Leads x (Coord.pullback f g) u' k' μ := by
  have hm := hf.pull_leading k hμ hd herr
  have he := (hf.pullback hg.patch).mono (bh.of_bound hf.near.err_same.1)
  simp only [pullback_sub] at he
  exact ((he.add hfill).add hm).eq (.of_forall fun z => by
    simp only [Pi.add_apply, Pi.sub_apply]
    abel)

/-- If the deformation is a small shear to first order, we can use
the same fill; add to the cross coefficient. -/
theorem Leads.shear_change (hf : Soft x f) (hg : Leads (f x) g u k μ) (hμ : μ ≲ 1)
    (a : ℝ)
    (hd : Patch bh x (χ x) m (f - id))
    (hj : Patch bh x (χ x) (err x) (jacmat f - 1 - shear a μ))
    (hu : ∀ z : Hy (V 4), Ev (z ∈ segment ℝ (f x) x) →
      Patch bh z (χ z) (χ z) (u - fun _ => eta 4)) :
    Leads x (Coord.pullback f g) u (k + a) μ := by
  have herr : frac x * (m / χ x) ≲[bh] err x := by
    change frac x * frac x ≲[bh] err x
    ugrow [sq_err x]
  refine hg.deform hf hμ hd herr ?_
  let flat : V 4 → Mat 4 4 := fun _ => eta 4

  have hrem : Patch bh x (χ x) (err x)
      (Coord.pullback f (u - flat) - (u - flat)) := by
    refine (hf.reg.pullback_sub (A := χ x) hd ?_).mono (by ugrow [m_err x])
    intro z hz
    have h := hf.near.along_rev hz
    exact ((hu z hz).near_rescale h).mono (bh.of_bound h.up)

  have hj' : Patch bh x (χ x) (frac x) (jacmat f - 1) := hf.reg.jac_sub hd
  have hquad : Patch bh x (χ x) (err x) (fun z => pull (eta 4) (jacmat f z - 1)) :=
    ((hj'.transpose.matmul (.fixed _)).matmul hj').mono (by ugrow [sq_err x])
  simp only [leading_add, add_sub_cancel_left]
  simp only [pullback_sub] at hrem
  refine (hrem.add (hj.strain.add hquad)).eq (.of_forall fun z => ?_)
  have he : Coord.pullback f flat z = strain (jacmat f z - 1) + pull (eta 4) (jacmat f z - 1)
      + flat z :=
    sub_eq_iff_eq_add.mp (pull_eta_sub _)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, he, Function.comp_apply]
  rw [strain_sub _ (shear a μ z)]
  abel

theorem Leads.time_shift (t : Hy ℝ) (hg : Leads (later t x) g u k μ) :
    Leads x (shift t g) (shift t u) k μ := by
  have h := hg.patch
  simp only [err, frac, chi_later] at h
  refine (h.time_shift t).eq (.of_forall fun z => ?_)
  exact congrArg (shift t g z - shift t u z - ·) (congrFun (shift_leading ..) z).symm

theorem leads_zero_iff :
    Leads x g u 0 μ ↔ Patch bh x (χ x) (err x) (g - u - massDiag μ) := by
  simp only [Leads, leading_zero]

theorem leads_one_iff :
    Leads x g u 1 μ ↔ Patch bh x (χ x) (err x) (g - u - massFront μ) := by
  simp only [Leads, leading_one]

/-! ## Changing time orientation -/

section
omit [Request] [Design] [Scene]

@[simp] theorem chi_flip (x : V 4) : χ (timeFlip x) = χ x := by simp only [χ, sp_timeFlip]

theorem rev_sub (g u : V 4 → Mat 4 4) : rev (g - u) = rev g - rev u :=
  funext fun _ => sub_pull ..

theorem Patch.flip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : Hy (V 4 → F)} (hv : Patch b (timeFlip x) L A v) :
    Patch b x L A (v ∘ timeFlip) := by
  unfold Patch
  simp only [Function.comp_apply, timeFlip, Matrix.mulVec_add, Matrix.mulVec_smul]
  refine AllJetAt.comp_centered (f := timeFlip) (g := fun z => v (timeFlip x + L • z)) ?_ ?_
  · rw [timeFlip_zero]
    exact hv.zoom
  · simp only [timeFlip_zero, sub_zero]
    have hi : AllJetAt b 1 (fun z : V 4 => z) 0 := .id (.const _)
    simpa only [timeFlip, matCL_apply] using hi.map (matCL 4 4 (eta 4))

protected theorem Patch.rev (hg : Patch b (timeFlip x) L A g) :
    Patch b x L A (rev g) :=
  hg.flip.pull (.fixed _)

theorem jet_rev (hg : AllJetAt b A g (timeFlip x)) : AllJetAt b A (rev g) x :=
  (Patch.of_jet hg (.refl _)).rev.one_jet

end

protected theorem Leads.rev (hg : Leads (timeFlip x) g u k μ) :
    Leads x (rev g) (rev u) (-k) μ := by
  simpa only [Leads, rev_sub, rev_leading, err, frac, chi_flip] using hg.patch.rev

end

/-!
# Delay estimates and the EF convention

We give the delay estimates and shear calculation; prove the transfer
to EF (`Delay.API`). The delay shift costs one log (cheap for budget
`bh`), but it also costs little compared with radius for *all*
unlimited core radii, even ones very small compared to the global log.
-/

section

open Canvas Launch Ultra _root_.Set _root_.Filter
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

open Delay

/-! ## Helpers for bounds and tubes -/

section
variable {u : Hy ℝ} {a b : ℝ} {x y z : Hy (V 4)}

theorem weaker (hu : Ev (u ≤ a)) (h : a ≤ b := by norm_num) : Ev (u ≤ b) :=
  hu.mono fun hu => hu.trans h

theorem looser (hu : Ev (u ≤ a)) (h : a < b := by norm_num) : Ev (u < b) :=
  hu.mono fun hu => hu.trans_lt h

theorem closed (hu : Ev (u < a)) : Ev (u ≤ a) := hu.mono fun h => h.le

theorem wall_of (hx : Ev (χ x ≤ a)) (h : a ≤ 1 := by norm_num) :
    Ev (χ x ≤ π / 2) := weaker hx (h.trans one_lt_wall.le)

theorem tube_mono (hx : Ev (x ∈ Canvas.tube a)) (h : a ≤ b := by norm_num) :
    Ev (x ∈ Canvas.tube b) :=
  hx.mono fun hx => ⟨hx.1, hx.2.trans h⟩

theorem tube_chord (hz : Ev (z ∈ segment ℝ x y))
    (hx : Ev (x ∈ Canvas.tube a)) (hy : Ev (y ∈ Canvas.tube a)) :
    Ev (z ∈ Canvas.tube a) := by
  filter_upwards [hz, hx, hy] with _ hz hx hy using
    ⟨segment_chi hz hx.1 hy.1, segment_time hz hx.2 hy.2⟩

theorem tube_bounds : Ev (x ∈ Canvas.tube a) ↔
    Ev (χ x ≤ π / 2) ∧ Ev (|x 0| ≤ a) :=
  ev_and

end

variable [Request] [Design]

/-! ## Logarithmic slides -/

omit [Request] [Design] in
theorem fderiv_chi {p : V 4} (hp : 0 < χ p) (v : V 4) :
    fderiv ℝ χ p v = dr p ⬝ᵥ v := by
  have h : spCLM 3 p ≠ 0 := rad_pos_iff.mp hp
  change fderiv ℝ (rad ∘ spCLM 3) p v = _
  rw [fderiv_comp p (differentiableAt_rad h) (spCLM 3).differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
  rw [fderiv_rad h]
  symm
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [dr, tx_zero, zero_mul, zero_add, tx_succ]
  rfl

omit [Request] [Design] in
theorem add_ds (p : V 4) (a : ℝ) :
    p + a • ds = tx (p 0 + a) (sp p) := by
  calc
    _ = tx (p 0) (sp p) + tx a 0 := by
      rw [ds, ← tx_smul, smul_zero, mul_one, tx_sp]
    _ = _ := by rw [← tx_add, add_zero]

section
variable [Moment]

def lag (μ ρ : ℝ) := m * massDelay μ (ρ / m)

/-- Slide the clock by a multiple of the delay. -/
def slide (a μ : ℝ) (p : V 4) := p + (a * lag μ (χ p)) • ds

variable {μ : ℝ} {p : V 4}

private theorem log_arg (h : 0 < χ p) :
    χ p / m / 2 - μ = (χ p / m / 2) * (1 - amount μ p) := by
  unfold amount frac
  field_simp [h.ne', m_pos.ne']

private theorem arg_ne (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    χ p / m / 2 - μ ≠ 0 := by
  rw [log_arg h]
  have hm := m_pos
  exact mul_ne_zero (by positivity) ha

theorem smooth_lag (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    ContDiffAt ℝ ∞ (lag μ) (χ p) :=
  contDiffAt_const.mul (contDiffAt_const.mul
    ((((contDiffAt_id.div_const m).div_const 2).sub contDiffAt_const).log (arg_ne h ha)))

theorem hasDerivAt_lag (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    HasDerivAt (lag μ) (amount μ p / (1 - amount μ p)) (χ p) := by
  have e : amount μ p / (1 - amount μ p) =
      m * (2 * μ * (1 / m / 2 / (χ p / m / 2 - μ))) := by
    rw [log_arg h]
    nth_rw 1 [amount]
    unfold frac
    field_simp [ha, h.ne', m_pos.ne']
  rw [e]
  have hd := (((hasDerivAt_id' (χ p)).div_const m).div_const 2).sub_const μ
  exact ((hd.log (arg_ne h ha)).const_mul (2 * μ)).const_mul m

theorem jac_slide (a : ℝ) (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    jacmat (slide a μ) p =
      1 + (1 - amount μ p)⁻¹ • shear a μ p := by
  have hc := (smooth_chi h).differentiableAt (by simp)
  have hd := ((hasDerivAt_lag h ha).const_mul a).comp_hasFDerivAt p hc.hasFDerivAt
  have hf := (hasFDerivAt_id p).add (hd.smul_const ds)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec]
  change fderiv ℝ (id + fun z => ((fun ρ => a * lag μ ρ) ∘ χ) z • ds) p _ = _
  rw [hf.fderiv, shear, tilt, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, fderiv_chi h, ContinuousLinearMap.id_apply,
    smul_eq_mul, smul_smul]
  congr 2
  ring

theorem jac_slide_sub (a : ℝ) (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    jacmat (slide a μ) p - 1 - shear a μ p =
      (amount μ p / (1 - amount μ p)) • shear a μ p := by
  rw [jac_slide a h ha, add_sub_cancel_left]
  have e : amount μ p / (1 - amount μ p) = (1 - amount μ p)⁻¹ - 1 := by
    field_simp [ha]
    ring
  rw [e, sub_smul, one_smul]

theorem near_safe (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    ∀ᶠ z in 𝓝 p, 0 < χ z ∧ 1 - amount μ z ≠ 0 := by
  have hc := continuous_chi.continuousAt (x := p)
  have hm : ContinuousAt (amount μ) p :=
    continuousAt_const.mul (continuousAt_const.div hc h.ne')
  exact (hc.eventually (lt_mem_nhds h)).and ((continuousAt_const.sub hm).eventually_ne ha)

end

section
variable [Scene] {μ : Hy ℝ} {x y : Hy (V 4)}

theorem Outer.amount_tiny (hx : Outer x) (hμ : μ ≲ 1) :
    amount μ x ≺ 1 := by unfold amount; ugrow [hμ, hx.frac_tiny]

theorem Outer.safe (hx : Outer x) (hμ : μ ≲ 1) :
    Ev (∀ᶠ z in 𝓝 x, 0 < χ z ∧ 1 - amount μ z ≠ 0) := by
  have ha : Ev (1 - amount μ x ≠ 0) := by ugrow [hx.amount_tiny hμ]
  exact filter_all _ => near_safe ¡(hx.pos) ¡ha

/-- Jacobian expansion applies also where the slide appears as a germ. -/
theorem patch_slide_jac (a : ℝ) (hx : Outer x) (hμ : μ ≲ 1) {f : Hy (V 4 → V 4)}
    (he : Ev (f =ᶠ[𝓝 x] slide a μ)) :
    Patch bh x (χ x) (err x) (jacmat f - 1 - shear a μ) := by
  have ha := patch_amount hx.pos hμ
  have hb : Patch .base x (χ x) 1 (fun z => 1 - amount μ z) :=
    (Patch.fixed 1).sub (ha.mono (by ugrow [hx.frac_tiny]))
  have hd := ha.div hb (by ugrow []) (by ugrow [hx.amount_tiny hμ])
  have hs := hd.smul (patch_shear a hx.pos hμ)
  refine ((hs.weaken bh).mono (B := err x) (by ugrow [sq_err x])).congr ?_
  filter_upwards [he, hx.safe hμ] with i he hs
  filter_upwards [hs, he.eventuallyEq_nhds] with z hs he
  simp only [Pi.sub_apply, Pi.one_apply, he.jacmat_eq]
  exact jac_slide_sub a hs.1 hs.2

/-- The log estimate, also at a slightly changed radius. Freeze a large
factor inside the log at its base point. -/
theorem patch_lag (hx : Outer x) (hμ : μ ≲ 1)
    {ρ : Hy (V 4 → ℝ)} (hρ : Patch .base x (χ x) (χ x) ρ)
    (hd : ρ x - χ x ≺ χ x) :
    Patch .base x (χ x) (fee x) (lag μ ∘ ρ) := by
  let w : Hy (V 4 → ℝ) := fun z => (ρ z - χ x - 2 * μ * m) / (2 * χ x)
  let u : Hy (V 4 → ℝ) := fun z => 1 / 2 + w z
  have hp : Patch .base x (χ x) 1 u := by
    have hn := (hρ.sub (.const_real _)).sub
      ((Patch.const_real (2 * μ * m)).mono (by ugrow [hμ, hx.large]))
    have hw := hn.div (Patch.const_real (2 * χ x)) (by ugrow [hx.pos]) (.refl _)
    exact (Patch.fixed _).add (hw.mono (by ugrow []))
  have hu : Near (𝓝 (1 / 2)) (u x) :=
    near_tiny (by simp only [u, w, add_sub_cancel_left]; ugrow [hd, hμ, hx.large])
  have hl := hp.post_near (g := Real.log) (contDiffAt_id.log (by norm_num)) hu
  let D : Hy ℝ := Real.log (χ x / m)
  have hall : Patch .base x (χ x) (1 + |D|) (fun z => D + Real.log (u z)) :=
    ((Patch.const_real D).mono (B := 1 + |D|) (by ugrow [])).add (hl.mono (by ugrow []))
  refine (((hall.scale (2*μ)).scale m).mono (B := m * (1 + |D|)) (by ugrow [hμ])).congr ?_
  have hu' : Ev (0 < u x) := hu.ev (lt_mem_nhds (by norm_num))
  filter_upwards [hp.cd hx.nz 0, hu', hx.nz] with i hc hu hn
  filter_upwards [hc.continuousAt.eventually_ne hu.ne'] with z hz
  have e : ρ z / m / 2 - μ = χ x / m * u z := by
    dsimp only [u, w]
    field_simp [hn, m_pos.ne']
    ring
  rw [Function.comp_apply, lag, massDelay, e, Real.log_mul (div_ne_zero hn m_pos.ne') hz]
  rfl

end

/-! ## The cutoff delay -/

namespace Delay

section
variable [Moment]

theorem delay_add (μ : ℝ) (p : V 4) :
    delay μ p = p + (cut (χ p) * lag μ (χ p)) • ds :=
  (add_ds ..).symm

@[simp] theorem chi_delay (μ : ℝ) (p : V 4) : χ (delay μ p) = χ p := by
  simp only [χ, sp_delay]

theorem after_act (μ : ℝ) (g : V 4 → Mat 4 4) :
    after μ g = (inside (delay μ)).act g := by
  funext p
  have h : (inside (delay μ)).scale p = 1 := by
    simp only [inside]
    split
    · next hp =>
      have e : factor 1 (delay μ p) = factor 1 p := by simp only [factor, sp_delay]
      rw [e, div_self (factor_pos_one (hp.trans one_lt_wall)).ne']
    · rfl
  rw [Gauge.act, h, one_pow, one_smul]
  rfl

variable [BlendAPI]

theorem delay_slide (μ : ℝ) {p : V 4} (hp : χ p < 0.3) :
    delay μ =ᶠ[𝓝 p] slide 1 μ := by
  filter_upwards [continuous_chi.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  rw [delay_add, cut_one hq.le, slide]

theorem smooth_delay {μ : ℝ} {p : V 4} (h : 0 < χ p) (ha : 1 - amount μ p ≠ 0) :
    ContDiffAt ℝ ∞ (delay μ) p := by
  simp only [funext (delay_add μ)]
  exact contDiffAt_id.add (((smooth_cut.contDiffAt.comp _ (smooth_chi h)).mul
    ((smooth_lag h ha).comp _ (smooth_chi h))).smul contDiffAt_const)

end

variable [Scene] {g f : Hy (V 4 → Mat 4 4)} {μ : Hy ℝ} {x : Hy (V 4)}

section
variable [BlendAPI]

theorem patch_delay (hx : Outer x) (hμ : μ ≲ 1) :
    Patch .base x (χ x) (fee x) (delay μ - id) := by
  have hr := Patch.chi hx.pos
  have hc := (hr.mono (Budget.base.of_bound hx.finite)).post_smooth smooth_cut
  have hl := patch_lag hx hμ hr (by ugrow [hx.pos])
  refine (((hc.mul hl).smul (.fixed ds)).mono (B := fee x) (by ugrow [])).eq ?_
  exact .of_forall fun _ => by rw [Pi.sub_apply, id_eq, delay_add, add_sub_cancel_left]; rfl

theorem soft_delay (hx : Outer x) (hμ : μ ≲ 1) : Soft x (delay μ) := by
  refine ⟨hx.finite, ⟨_, hx.fee_tiny, patch_delay hx hμ⟩, ?_⟩
  exact (hx.safe hμ).mono fun h => h.mono fun _ hp => smooth_delay hp.1 hp.2

theorem patch_delay_m [Sparse] (hx : Outer x) (hμ : μ ≲ 1) :
    Patch bh x (χ x) m (delay μ - id) :=
  ((patch_delay hx hμ).weaken bh).mono hx.fee_bound

theorem FarWorld.after_delay [Canvas.API] [EmptyAPI] [Gauge.API]
    (hg : FarWorld g) (hμ : μ ≲ 1) :
    FarWorld (after μ g) := by
  simp only [after_act]
  exact hg.act _ (fun _ hx _ => soft_delay hx hμ)
    (fun _ _ hx => hx.mono fun h => delay_far ((by norm_num : (0.6:ℝ) < 0.8).trans h) _)

end

/-! ## Transfer of estimates to the delay convention -/

namespace Input

theorem mass_bdd (H : Input g f μ) : μ ≲ 1 := by ugrow [H.mass]

variable [EmptyAPI]

/-- The fill is regular on the fixed tube. -/
theorem fill_patch (H : Input g f μ) {L : Hy ℝ}
    (hx : Ev (x ∈ Canvas.tube 0.65)) (hL : L ≲ 1) :
    Patch bh x L 1 f := by
  have he := patch_empty (chi_bound_of_le (tube_bounds.mp hx).1) hL
  have hd := Patch.of_jet (H.fill_close hx) (Budget.base.of_bound hL)
  exact ((hd.mono (B := 1) (by ugrow [M_tiny, ev_M_pos])).of_sub he).weaken bh

theorem fill_eta [Canvas.API] (H : Input g f μ) (hx : Outer x)
    (hc : Ev (χ x ≤ 1)) (ht : Ev (|x 0| ≤ 0.65)) :
    Patch bh x (χ x) (χ x) (phys 1 f - fun _ => eta 4) := by
  refine phys_eta (tx (x 0) 0) hc (.of_forall (sp_tx ..)) (bh.of_bound (axis_dist x))
    ((H.fill_center ht).trans (by ugrow [hx.large])) ?_
  have ha : Ev (tx (x 0) 0 ∈ Canvas.tube 0.65) := by
    apply tube_bounds.mpr
    simp only [χ, sp_tx, rad_zero, tx_zero]
    exact ⟨.of_forall (zero_le_one.trans one_lt_wall.le), ht⟩
  exact fun _ hz => H.fill_patch (tube_chord hz (hx.wall.and ht) ha) (.refl _)

variable [BlendAPI] [Sparse]

/-- The diagonal mass becomes the outgoing EF term. -/
theorem leads_after [Canvas.API] (H : Input g f μ)
    (hc : Ev (χ x ≤ 0.2)) (ht : Ev (|x 0| ≤ 0.55)) (hl : m ≺[bh] χ x) :
    Leads x (phys 1 (after μ g)) (phys 1 f) 1 μ := by
  have hx : Outer x := ⟨by ugrow [hl], wall_of hc⟩
  have hs := soft_delay hx H.mass_bdd
  have hg : Leads (delay μ x) (phys 1 g) (phys 1 f) 0 μ := by
    refine leads_zero_iff.mpr (H.leading (ev_and.mpr ⟨?_,?_⟩) ?_)
    · simpa only [sp_delay]
    · exact closed (hs.near.time_lt hx.finite ht (by norm_num))
    · simpa only [sp_delay]

  have he : Ev (delay μ =ᶠ[𝓝 x] slide 1 μ) :=
    (looser (b := 0.3) hc).mono fun h => delay_slide μ h
  simp only [after_act]
  suffices Leads x (phys 1 ((inside (delay μ)).act g)) (phys 1 f) (0+1) μ by simpa only [zero_add]
  refine (hg.shear_change hs H.mass_bdd 1 (patch_delay_m hx H.mass_bdd)
    (patch_slide_jac 1 hx H.mass_bdd he) ?_).congr (inside_phys_ev _ _ (looser hc))
  intro z hz
  have h := hs.near.along_rev hz
  exact H.fill_eta (hx.near (weaker hc) h) (closed (h.chi_lt hc (by norm_num)))
    (closed (h.time_lt hx.finite ht (by norm_num)))

/-- Through the wall, the match to the fill costs only `m` with losses. -/
theorem far_after (H : Input g f μ) (hx : Ev (x ∈ Canvas.tube 0.55))
    (hc : Ev (0.1 ≤ χ x)) : AllJetAt bh m (after μ g - f) x := by
  obtain ⟨hw,ht⟩ := tube_bounds.mp hx
  have hx' : Outer x := ⟨by ugrow [hc, m_tiny], hw⟩
  have hs := soft_delay hx' H.mass_bdd
  have hy : Ev (delay μ x ∈ Canvas.tube 0.6) := by
    apply tube_bounds.mpr
    simp only [chi_delay]
    exact ⟨hw, closed (hs.near.time_lt hx'.finite ht (by norm_num))⟩
  have hd := H.far (ev_and.mpr ⟨hy, by simpa only [sp_delay]⟩)
  have hu := hs.reg.pullback (Patch.of_jet hd (bh.of_bound hx'.finite))
  simp only [Map.pullback_sub] at hu
  refine (hu.trans ?_).jet (by ugrow [hc])
  refine (hs.reg.pullback_sub (A := 1) (patch_delay_m hx' H.mass_bdd) ?_).mono (by ugrow [hc])
  intro z hz
  exact H.fill_patch (tube_chord hz (tube_mono hy) (tube_mono hx)) hx'.finite

end Input

omit [Request] [Design] [Scene] in
theorem later_bound {e : Hy ℝ} (he : e ≺ 1)
    (ht : Ev (|x 0| ≤ 0.5)) : Ev (|later e x 0| ≤ 0.55) := by
  have hd : Ev (|e| ≤ 0.05) := by ugrow [he]
  filter_upwards [ht, hd] with i ht hd
  rw [later_time]
  exact (abs_add_le ..).trans ((add_le_add ht hd).trans (by norm_num))

theorem provideAPI [Sparse] [Canvas.API] [EmptyAPI] [Gauge.API] [BlendAPI] : API where
  transfer {g f μ} H {e} he {g'} hg := by
    refine ⟨((H.toFarWorld.after_delay H.mass_bdd).time_shift e).congr
      (fun p hp => hg p hp.large hp.wall), ?_, ?_⟩
    · intro p hp hl
      obtain ⟨hc,ht⟩ := ev_and.mp hp
      have ht' := later_bound he (ev_and.mp ht).1
      have heq := hg p (by ugrow [hl]) (wall_of hc)
      have h := H.leads_after (by simpa only [chi_later]) ht' (by simpa only [chi_later])
      have h' := h.time_shift e
      simp only [← phys_shift] at h'
      refine leads_one_iff.mp (h'.congr ?_)
      filter_upwards [heq] with i hi
      filter_upwards [hi] with q hq
      simp only [phys, hq]
    · intro p hp
      obtain ⟨hb,hc⟩ := ev_and.mp hp
      obtain ⟨hw,ht⟩ := tube_bounds.mp hb
      have ht' := later_bound he ht
      have heq := hg p (by ugrow [hc, m_tiny]) hw
      have h := H.far_after (tube_bounds.mpr ⟨by simpa only [chi_later], ht'⟩)
        (by simpa only [chi_later])
      exact ((Patch.of_jet h (.refl _)).time_shift e).one_jet.congr
        (heq.mono fun h => h.sub .rfl)

end Delay
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Map.Delay.provideAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map
