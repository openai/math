module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Static

/-!
# Aiming for the target radius (VI §JC2)

The macroscopic target `2m` will be the radius exactly at launch from
the static region into the old future box. To hit it, first choose
the shot's seam crossing radius arbitrarily large. This gives an
advanced time; at this time there is a canonical launch sphere near
the corner of the box. Now choose ε so that the launch radius scales
to exactly `2m`.

Highlights: `Aimed` (the aiming condition), `middle_cover` (AP coverage
from seam to launch), `small` and `extract` (getting a sequence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Launch at the bent rim

For a face of given small y (later, y = stamp J), the intersection
with the **bent** bottom will be at a fixed isotropic radius
close to 10R, the old boxed rim. We continue the launch sphere even
to negative y. This smooth choice is used to measure affine depth.
-/

section
open SmoothBranching.Static

/-- Root of `ρ y = R/ρ - 1/10` near 10R. -/
def rim (R y : ℝ) : ℝ := (2 * R) / (1 / 10 + √(1 / 100 + 4 * R * y))

structure Narrow (R y : ℝ) : Prop where
  large : R ∈ largeR
  discriminant : 0 < 1 / 100 + 4 * R * y
  far : 4 * R < rim R y
  small : 4 * R * y < 1 / 10

def launch (R y : ℝ) (n : V 3) : V 4 := tx 0 (rim R y • n)
def launchDN (R y : ℝ) (n : V 3) : V 4 := bend 1 R (launch R y n)

/-- Smooth multiplier: launch areal radius times y. -/
def rimL (R y : ℝ) := L 1 (launchDN R y north)

/-- Launch areal radius. -/
def rimR (R y : ℝ) := rimL R y / y

@[simp] lemma rim_zero (R) : rim R 0 = 10 * R := by
  rw [rim, mul_zero, add_zero, show √(1 / 100) = (1 : ℝ) / 10 from
    (Real.sqrt_eq_iff_eq_sq (by rarith) (by rarith)).mpr (by rarith)]
  rarith

variable {R y : ℝ}

lemma narrow_zero (h : R ∈ largeR) : Narrow R 0 :=
  ⟨h, by rarith, by rw [rim_zero]; rarith [large_pos h], by rarith⟩

namespace Narrow
variable (h : Narrow R y)
include h

lemma rim_large : rim R y ∈ largeR :=
  lt_trans (show _ < R from h.large) (by rarith [large_pos h.large, h.far])

lemma pos : 0 < rim R y := large_pos h.rim_large

lemma cd : ContDiffAt ℝ ∞ (rim R) y :=
  contDiffAt_const.div (contDiffAt_const.add
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).sqrt h.discriminant.ne'))
    (by positivity)

lemma ev : ∀ᶠ u in 𝓝 y, Narrow R u := by
  have c : ContinuousAt (fun u => 4 * R * u) y := continuousAt_const.mul continuousAt_id
  filter_upwards [(continuousAt_const.add c).eventually (lt_mem_nhds h.discriminant),
    h.cd.continuousAt.eventually (lt_mem_nhds h.far), c.eventually (gt_mem_nhds h.small)]
  exact fun _ => Narrow.mk h.large

lemma rim_eq : R / rim R y - 1 / 10 = rim R y * y := by
  let d := √(1 / 100 + 4 * R * y)
  have hn : (1 : ℝ) / 10 + d ≠ 0 := by unfold d; positivity
  have he : rim R y * (1 / 10 + d) = 2 * R := div_mul_cancel₀ _ hn
  have he' : R / rim R y = (1 / 10 + d) / 2 := (div_eq_iff h.pos.ne').mpr (by rarith [he])
  rw [he']
  apply mul_right_cancel₀ hn
  have hd : d ^ 2 = _ := Real.sq_sqrt h.discriminant.le
  rarith [hd, he * y]

variable {n x : V 3}

lemma outer (hn : rad n = 1) : Outer 1 (rim R y • n) :=
  outer_rad h.rim_large hn

lemma rim_B (he : rad x = rim R y) : B 1 R x = rad x * y := by
  rw [B_tail (he.symm ▸ h.pos) (h.far.le.trans_eq he.symm), he, h.rim_eq]

lemma launchDN_eq (hn : rad n = 1) :
    launchDN R y n = tx (rim R y * y) (rim R y • n) := by
  rw [launchDN, launch, bend, sp_tx, h.rim_B (radius h.pos hn),
    radius h.pos hn, tx_zero, sub_zero]

lemma y_launch (hn : rad n = 1) : Far.y (launchDN R y n) = y := by
  rw [h.launchDN_eq hn, y_ratio (by rw [sp_tx]; exact (h.outer hn).ne_zero),
    sp_tx, tx_zero, radius h.pos hn, mul_div_cancel_left₀ _ h.pos.ne']

private lemma inner (hx : Outer 1 x) (hx' : rad x ≤ 4 * R) (hy : 0 ≤ y) :
    rad x * y < B 1 R x := by
  have hz : 1 / 10 ≤ B 1 R x := by
    have h1 : (1 : ℝ) / 10 ≤ F 1 x := by rarith [hx.F_bounds.1]
    have h2 : 2 / 10 ≤ R / rad x :=
      (le_div_iff₀ hx.rad_pos).mpr (by rarith [hx', hx.rad_pos])
    have ha : 0 ≤ Raw.lat (R / rad x) := Real.smoothTransition.nonneg _
    have hb : Raw.lat (R / rad x) ≤ 1 := Real.smoothTransition.le_one _
    simp only [B]
    rarith [ha * h1, hb * h2]
  rarith [hx' * hy, h.small, hz]

lemma B_le (hx : Outer 1 x) (hy : 0 ≤ y) :
    B 1 R x ≤ rad x * y ↔ rim R y ≤ rad x := by
  rcases le_total (rad x) (4 * R) with hi | hi
  · exact iff_of_false (h.inner hx hi hy).not_ge (hi.trans_lt h.far).not_ge
  have ha : StrictAntiOn (fun ρ => R / ρ - 1 / 10 - ρ * y) (Ioi 0) :=
    fun _ hx _ _ hxy => by
      rarith [div_lt_div_of_pos_left (large_pos h.large) hx hxy, hxy * hy]
  simpa only [B_tail hx.rad_pos hi, h.rim_eq, sub_self, sub_nonpos] using
    ha.le_iff_ge hx.rad_pos h.pos

lemma r_launch (hn : rad n = 1) : r 1 (launchDN R y n) = rimR R y := by
  rw [r, h.y_launch hn, rimR, rimL, h.launchDN_eq hn, h.launchDN_eq north_rad]
  simp only [L, z, sp_tx, tx_zero, radius h.pos hn, radius h.pos north_rad]

variable [Static.API]

lemma zone (hn : rad n = 1) : Zone 1 (launchDN R y n) :=
  (h.outer hn).outerFacts.bend_zone (large_pos h.large).le

lemma rimL_pos : 0 < rimL R y :=
  (h.zone north_rad).L_pos

lemma rimR_pos (hy : 0 < y) : 0 < rimR R y := div_pos h.rimL_pos hy

lemma rim_le (hy : 0 ≤ y) : rim R y ≤ 10 * R := by
  have hr := radius h.pos north_rad
  exact hr ▸ ((h.outer north_rad).outerFacts.B_nonneg R).mp
    (by rw [h.rim_B hr]; exact mul_nonneg (rad_nonneg _) hy)

lemma rimL_cd : ContDiffAt ℝ ∞ (rimL R) y := by
  refine (h.zone north_rad).L_smooth.cd.comp
    (f := fun y => launchDN R y north) y ?_
  exact (Static.API.bend_cd R (p := launch R y north)
    (by rw [launch, sp_tx]; exact h.outer north_rad)).comp y
      (contDiffAt_const.tx (h.cd.smul contDiffAt_const))

lemma rimR_cd (hy : 0 < y) : ContDiffAt ℝ ∞ (rimR R) y :=
  h.rimL_cd.div contDiffAt_id hy.ne'

end Narrow

lemma rimL_zero [Static.API] (h : R ∈ largeR) : rimL R 0 = 1 :=
  ((narrow_zero h).zone north_rad).zoneFacts.L_scri
    (Far.y_eq_zero.mp ((narrow_zero h).y_launch north_rad))

end

/-!
## Middle part of the static face

Between the seam and the launch sphere, the face lies on the
appended static region. We describe exactly this piece here;
it begins at w = seam and ends exactly at w = (2m)⁻¹.
-/

section
open SmoothBranching.Static Side

variable {p q : V 4} {R m : ℝ}

/-- The appended region for unbending the future, in DN coordinates. -/
structure Apron (R : ℝ) (p : V 4) : Prop where
  wide : R ≤ rad (sp p)
  sign : 0 ≤ p 0
  lo : B 1 R (sp p) ≤ p 0
  hi : p 0 ≤ F 1 (sp p)

namespace Apron

lemma outer (hp : Apron R p) (h : R ∈ largeR) : Outer 1 (sp p) :=
  Ideal.outer.mpr (lt_of_lt_of_le h hp.wide)

lemma zone (hp : Apron R p) (h : R ∈ largeR) : Zone 1 p :=
  atZone (hp.outer h) ⟨hp.sign, hp.hi⟩

end Apron

namespace Shot

variable (s : Shot)

/-- Parameter conditions to get the given macroscopic target
at the launch sphere. -/
structure Aimed (R m : ℝ) : Prop where
  narrow : Narrow R s.e
  huge : 10 * R < s.J
  scale : s.ε * rimR R s.e = 2 * m
  target : 0.9 < m

structure Middle (R : ℝ) (p : V 4) : Prop extends Apron R p where
  eq : Far.y p = s.e

def middle (m : ℝ) : Set (V 4) :=
  {p | p 0 = 0 ∧ W p ∈ Icc s.seam ((2 * m)⁻¹)}

variable {s : Shot}

lemma Middle.pos (hp : s.Middle R p) : 0 < Far.y p := hp.eq.symm ▸ s.e_small.1

lemma Middle.zone (hp : s.Middle R p) (h : s.Aimed R m) : Zone 1 p :=
  hp.toApron.zone h.narrow.large

lemma Middle.time (hp : s.Middle R p) (h : s.Aimed R m) :
    p 0 = rad (sp p) * s.e :=
  (hp.zone h).mul_y.symm.trans (by rw [hp.eq])

lemma Middle.range (hp : s.Middle R p) (h : s.Aimed R m) :
    rad (sp p) ∈ Icc (rim R s.e) s.J := by
  have hx := (hp.zone h).outer
  have h₀ := hp.lo.trans_eq (hp.time h)
  have h₁ := (hp.time h).symm.trans_le hp.hi
  exact ⟨(h.narrow.B_le hx s.e_small.1.le).mp h₀, (stamp_le hx s.large).mp h₁⟩

lemma Middle.w_lt (hp : s.Middle R p) (hq : s.Middle R q) (h : s.Aimed R m) :
    s.w p < s.w q ↔ rad (sp q) < rad (sp p) :=
  s.w_fall (hp.zone h) (hq.zone h) hp.pos (hp.eq.trans hq.eq.symm)

namespace Aimed
variable (h : s.Aimed R m)
include h

lemma middle_of_range (hr : rad (sp p) ∈ Icc (rim R s.e) s.J)
    (ht : p 0 = rad (sp p) * s.e) : s.Middle R p := by
  have hx := outer.mpr (lt_of_lt_of_le h.narrow.rim_large hr.1)
  exact {
    wide := by rarith [h.narrow.far, hr.1, large_pos h.narrow.large]
    sign := ht.symm ▸ mul_nonneg hx.rad_pos.le s.e_small.1.le
    lo := ((h.narrow.B_le hx s.e_small.1.le).mpr hr.1).trans_eq ht.symm
    hi := ht.trans_le ((stamp_le hx s.large).mpr hr.2)
    eq := by rw [y_ratio hx.ne_zero, ht, mul_div_cancel_left₀ _ hx.rad_pos.ne'] }

lemma last_lt : (2 * m)⁻¹ < 2 := by
  rw [inv_eq_one_div, div_lt_iff₀ (by linarith only [h.target])]
  linarith only [h.target]

lemma middle_lt (hp : p ∈ s.middle m) : W p < 2 := hp.2.2.trans_lt h.last_lt

lemma launch_w {n} (hn : rad n = 1) : s.w (launchDN R s.e n) = (2 * m)⁻¹ := by
  rw [w_r, h.narrow.r_launch hn, h.scale]

variable [Static.API]

lemma rim_lt : rim R s.e < s.J :=
  (h.narrow.rim_le s.e_small.1.le).trans_lt h.huge

lemma left {x} (hx : rad x = s.J) : s.Middle R (bottom 1 x) := by
  apply h.middle_of_range
  · rw [sp_bottom, hx]; exact ⟨h.rim_lt.le, le_rfl⟩
  rw [sp_bottom, bottom_zero]
  exact ((stamp_eq (outer.mpr (hx.symm ▸ s.large)) s.large).mpr hx).symm

lemma right {n} (hn : rad n = 1) : s.Middle R (launchDN R s.e n) := by
  rw [h.narrow.launchDN_eq hn]
  apply h.middle_of_range
  · rw [sp_tx, radius h.narrow.pos hn]; exact ⟨le_rfl, h.rim_lt.le⟩
  rw [sp_tx, radius h.narrow.pos hn, tx_zero]

lemma endpoints :
    (∃ l, s.Middle R l ∧ rad (sp l) = s.J ∧ s.w l = s.seam) ∧
      (∃ r, s.Middle R r ∧ rad (sp r) = rim R s.e ∧ s.w r = (2 * m)⁻¹) := by
  have hx := radius s.J_pos north_rad
  exact ⟨⟨_, h.left hx, by rwa [sp_bottom], s.seam_w hx⟩,
    ⟨_, h.right north_rad, by rw [h.narrow.launchDN_eq north_rad, sp_tx,
      radius h.narrow.pos north_rad], h.launch_w north_rad⟩⟩

lemma seam_strict : s.seam < (2 * m)⁻¹ := by
  obtain ⟨⟨l, hl, x, y⟩, r, hr, z, w⟩ := h.endpoints
  rw [← y, ← w, hl.w_lt hr h, x, z]
  exact h.rim_lt

lemma seam_lt : s.seam < 2 := h.seam_strict.trans h.last_lt

end Aimed

variable [Static.API]

namespace Middle

lemma bound_w (hp : s.Middle R p) (h : s.Aimed R m) :
    s.w p ∈ Icc s.seam ((2 * m)⁻¹) := by
  obtain ⟨⟨l, hl, x, y⟩, r, hr, z, w⟩ := h.endpoints
  rw [← y, ← w, mem_Icc, ← not_lt, ← not_lt, hp.w_lt hl h, hr.w_lt hp h, x, z, not_lt, not_lt]
  exact (hp.range h).symm

lemma dom (hp : s.Middle R p) (h : s.Aimed R m) : s.Dom future p :=
  s.dom_future (hp.zone h) hp.pos ((hp.bound_w h).2.trans_lt h.last_lt)

lemma fly_mem (hp : s.Middle R p) (h : s.Aimed R m) : s.fly future p ∈ s.middle m :=
  ⟨by rw [fly_time, v, hp.eq, high_e], by rw [(hp.dom h).fly_W]; exact hp.bound_w h⟩

lemma base (hp : s.Middle R p) (h : s.Aimed R m) :
    AtBase p ↔ s.w p = s.seam := by
  obtain ⟨l, hl, x, y⟩ := h.endpoints.1
  rw [AtBase, hp.time h, ← y, s.w_eq (hp.zone h) (hl.zone h) hp.pos
    (hp.eq.trans hl.eq.symm), x]
  exact stamp_eq (hp.zone h).outer s.large

end Middle

namespace Aimed
variable (h : s.Aimed R m)
include h

lemma middle_cover (hp : p ∈ s.middle m) : ∃ q, s.Middle R q ∧ s.fly future q = p := by
  let n := s.t.act (N p)
  have hn : rad n = 1 := (s.t.rad_act _).trans (rad_N (h.middle_lt hp))
  let line (ρ : ℝ) := tx (ρ * s.e) (ρ • n)
  have hm {ρ} (hr : ρ ∈ Icc (rim R s.e) s.J) : s.Middle R (line ρ) := by
    have he : rad (sp (line ρ)) = ρ := by rw [sp_tx, radius (h.narrow.pos.trans_le hr.1) hn]
    apply h.middle_of_range (by rwa [he])
    rw [he]; rfl
  have cl : Continuous line := (continuous_id.mul continuous_const).tx
    (continuous_id.smul continuous_const)
  have hc : ContinuousOn (s.w ∘ line) (Icc (rim R s.e) s.J) :=
    fun _ hr => ((s.w_cd ((hm hr).zone h)).continuousAt.comp cl.continuousAt).continuousWithinAt
  have hl : s.w (line s.J) = s.seam :=
    ((hm ⟨h.rim_lt.le, le_rfl⟩).base h).mp (by
      change s.J * s.e = _
      rw [sp_tx]
      have he := (stamp_eq (outer_rad s.large hn) s.large).mpr (radius s.J_pos hn)
      rwa [radius s.J_pos hn] at he)
  have hr : s.w (line (rim R s.e)) = (2 * m)⁻¹ := by
    dsimp only [line]
    rw [← h.narrow.launchDN_eq hn, h.launch_w hn]
  obtain ⟨ρ, hρ, hw⟩ := intermediate_value_Icc' h.rim_lt.le hc
    ⟨hl.trans_le hp.2.1, hp.2.2.trans_eq hr.symm⟩
  refine ⟨_, hm hρ, ?_⟩
  have hd := (hm hρ).dom h
  refine ap_ext (((hm hρ).fly_mem h).1.trans hp.1.symm) (hd.fly_W.trans hw) ?_
  rw [hd.fly_N, Raw.ang, sp_tx, angle (h.narrow.pos.trans_le hρ.1) hn]
  exact Turn.rev_act ..

end Aimed
end Shot

end

/-!
## Availability of small shots

Aimed shots with J → ∞, with target and rotation fixed. This
will be the only smallness needed to get the buffered configurations.
-/

namespace Shot

/-- Large seam. -/
def far : Filter Shot := comap J atTop

def small (R m : ℝ) (t : Turn) : Filter Shot :=
  far ⊓ 𝓟 {s | s.Aimed R m ∧ s.t = t}

lemma far_J : Tendsto J far atTop := tendsto_comap

lemma far_e : Tendsto e far (𝓝 0) := stamp_tendsto.comp far_J

variable {R m : ℝ} {t : Turn}

lemma small_far : small R m t ≤ far := inf_le_left

lemma small_aim : ∀ᶠ s in small R m t, s.Aimed R m ∧ s.t = t :=
  le_principal_iff.mp inf_le_right

lemma small_e : Tendsto e (small R m t) (𝓝 0) := far_e.mono_left small_far

variable [Static.API]

lemma small_ε (hR : R ∈ largeR) : Tendsto ε (small R m t) (𝓝 0) := by
  have h0 := narrow_zero hR
  have hl := h0.rimL_cd.continuousAt.tendsto.comp (small_e (m := m) (R := R) (t := t))
  have h := ((tendsto_const_nhds (x := 2 * m)).mul small_e).div hl h0.rimL_pos.ne'
  rw [mul_zero, zero_div] at h
  refine h.congr' (small_aim.mono ?_)
  intro s hs
  change 2 * m * s.e / rimL R s.e = s.ε
  rw [← hs.1.scale, rimR, mul_assoc, div_mul_cancel₀ _ s.e_small.1.ne',
    mul_div_cancel_right₀ _ hs.1.narrow.rimL_pos.ne']

lemma aim_above (hR : R ∈ largeR) (hm : 0.9 < m) (t : Turn) (A : ℝ) :
    ∃ s : Shot, A ≤ s.J ∧ s.Aimed R m ∧ s.t = t := by
  obtain ⟨ρ, hρ, ha, hN, hr⟩ := ((eventually_gt_atTop (20000 * (1 : ℝ))).and
    ((eventually_ge_atTop A).and ((stamp_tendsto.eventually (narrow_zero hR).ev).and
      (eventually_gt_atTop (10 * R))))).exists
  have hp := hN.rimR_pos (stamp_small hρ).1
  refine ⟨⟨ρ, hρ, 2 * m / rimR R (stamp ρ), div_pos (by linarith only [hm]) hp, t⟩,
    ha, ⟨hN, hr, div_mul_cancel₀ _ hp.ne', hm⟩, rfl⟩

lemma extract {P : Shot → Prop} (hR : R ∈ largeR) (hm : 0.9 < m)
    (hp : ∀ᶠ s in small R m t, P s) :
    ∃ S : ℕ → Shot, Tendsto S atTop (small R m t) ∧ ∀ i, P (S i) := by
  obtain ⟨A, hA, hA'⟩ := mem_comap.mp (mem_inf_principal.mp hp)
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp hA
  choose S hf h using fun i : ℕ => aim_above hR hm t (max a i)
  refine ⟨S, tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, ?_⟩, ?_⟩
  · exact tendsto_atTop_mono (fun i => (max_le_iff.mp (hf i)).2) tendsto_natCast_atTop_atTop
  · exact tendsto_principal.mpr (Eventually.of_forall h)
  · exact fun i => hA' (ha _ (le_max_left .. |>.trans (hf i))) (h i)

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
