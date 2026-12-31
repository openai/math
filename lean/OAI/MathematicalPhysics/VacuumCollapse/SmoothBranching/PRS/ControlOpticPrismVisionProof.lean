module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismFocus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.CameraJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismFieldProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticPlotFacts

/-!
# Implementation of exterior geometry and transfers

Includes transfers through a chamber and through a zoom (provider of
`FocusAPI`); those use the exact Bank results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section

open Ultra Control Control.Optic Set Filter

namespace Site

open Cyl WJ EAlg Stab.Laser.Ray
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Apertures and phase extension -/

structure Observed (s : Site) : Prop extends s.Plotted where
  good : s.way.Good
  reg : s.Regular
  high {i} : s.has i → 2 ≤ s.H i
  covers {i} : s.has i → s.way.Covers i (s.H i)
  bounded : ∃ c, ∀ i, s.has i → 4 * s.H i ≤ c

def rayExpr (s : Site) (b : Bool) (i : UnitID) (y : V 4) : ℝ :=
  Real.smoothTransition (14 - s.way.size i (s.way.label b y)) *
    Real.smoothTransition (4 - i.age (y 0) / s.H i) * s.way.phase b y

open Classical in
def phaseExpr (s : Site) (b : Bool) (y : V 4) : ℝ :=
  if y ∈ s.way.lanes b then s.rayExpr b (s.way.index b y) y else 0

theorem carrier_chart (s : Site) (x : V 4) :
    s.carrier x = s.phaseExpr (chart x) (getAt (chart x) x) :=
  rfl

namespace Observed

variable {s : Site} {b c : Bool} {y z : V 4} {i : UnitID} {l : Label} {d : ℝ}
variable (g : s.Observed)
include g

theorem H_pos (hi : s.has i) : 0 < s.H i := lt_of_lt_of_le (by norm_num) (g.high hi)

omit g in
theorem flip (h : c ≠ b) : c = !b := by cases c <;> cases b <;> simp_all

theorem match_on (hy : s.way.On b i l y) (hz : z ∈ Way.field) (e : putAt b y = putAt c z) :
    s.way.On c i l z := by
  by_cases h : c = b
  · subst c; exact putAt_injective b e ▸ hy
  · obtain rfl := flip h
    exact (g.good.on_swap hy hz e).1

theorem short (hy : s.way.On b i l y) (hz : z ∈ Way.field)
    (e : putAt b y = putAt c z) (h : c ≠ b) : i.age (y 0) < s.H i := by
  obtain rfl := flip h
  exact g.good.overlap_age_lt (g.covers hy.has) hy ⟨z, hz, e.symm⟩

theorem window_iff {age} (ha : ∀ i, s.has i → s.H i ≤ age i) (hy : y ∈ Way.field) :
    putAt b y ∈ s.window d age ↔
      putAt b y ∈ s.exterior ∧
      ∃ i l, s.way.On b i l y ∧ s.way.size i l < d ∧ i.age (y 0) < age i := by
  constructor
  · rintro ⟨hx, c, z, i, l, hz, e, hl, ht⟩
    have hn := g.match_on hz hy e
    refine ⟨hx, i, l, hn, hl, ?_⟩
    by_cases h : c = b
    · subst c; exact putAt_injective b e ▸ ht
    · exact (g.short hn (g.good.on_field hz) e.symm h).trans_le (ha i hn.has)
  · rintro ⟨hx, i, l, hn, hl⟩; exact ⟨hx, b, y, i, l, hn, rfl, hl⟩

theorem open_window (d age) : IsOpen (s.window d age) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨hx, b, y, i, l, hy, rfl, hl, ht⟩
  let U := {z | s.way.On b i (s.way.label b z) z ∧
    s.way.size i (s.way.label b z) < d ∧ i.age (z 0) < age i}
  have hU : U ∈ 𝓝 y := by
    have e := g.good.label_eq hy
    have a := (s.way.cd_size i).continuous.continuousAt.comp (g.good.label_cd hy.lanes).continuousAt
    have t : Continuous (fun z : V 4 => i.age (z 0)) := (continuous_apply _).sub continuous_const
    filter_upwards [g.good.near_on hy, a.eventually (gt_mem_nhds (by simpa [e])),
      t.continuousAt.eventually (gt_mem_nhds ht)] with _ hn hl ht
    exact ⟨hn.1, hl, ht⟩
  filter_upwards [g.open_exterior.mem_nhds hx, (isOpenMap_putAt b).image_mem_nhds hU]
  rintro _ hx ⟨z, hz, rfl⟩
  exact ⟨hx, b, z, i, _, hz.1, rfl, hz.2⟩

theorem phase_lane (hy : s.way.On b i l y) :
    s.phaseExpr b y = s.rayExpr b i y := by
  rw [phaseExpr, ite_eq_left hy.lanes, g.good.index_eq hy]

theorem phase_short (hy : s.way.On b i l y) (ha : i.age (y 0) < 3 * s.H i) :
    s.phaseExpr b y =
      Real.smoothTransition (14 - s.way.size i l) * s.way.phase b y := by
  have h := (div_lt_iff₀ (g.H_pos hy.has)).mpr ha
  rw [g.phase_lane hy, rayExpr, g.good.label_eq hy,
    Real.smoothTransition.one_of_one_le (by linarith only [h] :
      1 ≤ 4 - i.age (y 0) / s.H i), mul_one]

theorem phase_match (hy : y ∈ Way.field) (hz : z ∈ Way.field) (e : putAt b y = putAt c z) :
    s.phaseExpr b y = s.phaseExpr c z := by
  by_cases h : c = b
  · subst c; rw [putAt_injective b e]
  by_cases hon : y ∈ s.way.lanes b
  · obtain ⟨i, l, hn⟩ := hon
    have hn' := g.match_on hn hz e
    have hp : s.H i ≤ 3 * s.H i := by linarith only [g.H_pos hn.has]
    rw [g.phase_short hn ((g.short hn hz e h).trans_le hp),
      g.phase_short hn' ((g.short hn' hy e.symm (Ne.symm h)).trans_le hp),
      g.good.phase_eq hn, g.good.phase_eq hn']
  · have hon' : z ∉ s.way.lanes c :=
      fun h => hon (g.match_on (g.good.on_lane h) hy e.symm).lanes
    rw [phaseExpr, phaseExpr, ite_eq_right hon, ite_eq_right hon']

theorem carrier_chamber (hy : y ∈ Way.field) :
    s.carrier (putAt b y) = s.phaseExpr b y := by
  rw [carrier_chart]
  exact g.phase_match (chart_field (putAt_ne _ _)) hy (chart_put (putAt_ne _ _))

theorem carrier_loc (hy : s.way.On b i l y) :
    s.carrier ∘ putAt b =ᶠ[𝓝 y] s.rayExpr b i := by
  filter_upwards [g.good.near_on hy] with z hz
  rw [Function.comp_apply, g.carrier_chamber (g.good.on_field hz.1), g.phase_lane hz.1]

theorem surround (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround) :
    ∃ i l, s.way.On b i l y ∧ s.way.size i l < 12 ∧ i.age (y 0) < 3 * s.H i :=
  ((g.window_iff (age := fun i => 3 * s.H i)
    (fun _ hi => by linarith only [g.H_pos hi]) hy).mp hx).2

theorem carrier_eq (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround) :
    s.carrier ∘ putAt b =ᶠ[𝓝 y] s.way.phase b := by
  filter_upwards [Way.isOpen_field.mem_nhds hy,
    (contDiff_putAt b).continuous.continuousAt ((g.open_window _ _).mem_nhds hx)] with z hz hx
  obtain ⟨i, l, hn, hl, ht⟩ := g.surround hz hx
  rw [Function.comp_apply, g.carrier_chamber hz, g.phase_short hn ht,
    Real.smoothTransition.one_of_one_le (by linarith only [hl]), one_mul]

theorem carrier_grad (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround)
    (he : s.way.On b i l y) :
    grad (s.carrier ∘ putAt b) y = (s.way.ζ i)⁻¹ • s.way.k b y := by
  rw [← g.good.grad_phase he]
  ext j
  simp only [grad, pd, (g.carrier_eq hy hx).fderiv_eq]

def Live (s : Site) (b : Bool) (y : V 4) : Prop :=
  ∃ i l, s.way.On b i l y ∧ s.way.size i l ≤ 14 ∧ i.age (y 0) ≤ 4 * s.H i

theorem carrier_dead (hy : y ∈ s.way.exterior b) (h : ¬Live s b y) :
    s.carrier ∘ putAt b =ᶠ[𝓝 y] 0 := by
  filter_upwards [Way.isOpen_field.mem_nhds hy.1, g.good.off_exterior (H := fun i => 4 * s.H i)
    (q := 14) g.bounded hy (by norm_num) (fun i l hl ht hn => h ⟨i, l, hn, hl, ht⟩)] with z hz hd
  rw [Function.comp_apply, g.carrier_chamber hz, Pi.zero_apply]
  by_cases hn : z ∈ s.way.lanes b
  · obtain ⟨i, l, hn⟩ := hn
    rw [g.phase_lane hn, rayExpr, g.good.label_eq hn]
    rcases le_total 14 (s.way.size i l) with hl | hl
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl), zero_mul, zero_mul]
    · have ht : 4 ≤ i.age (z 0) / s.H i :=
        (le_div_iff₀ (g.H_pos hn.has)).mpr (le_of_not_gt fun he => hd i l hl he.le hn)
      rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), mul_zero, zero_mul]
  · rw [phaseExpr, ite_eq_right hn]

theorem H_shift (hi : s.has i) (k : ℤ) :
    s.H (i.shift (k * s.ticks)) = s.H i := by rw [Site.H, g.reg.wait i hi, Site.H]

omit g in
theorem age_shift (i : UnitID) (k : ℤ) (t : ℝ) :
    (i.shift k).age (t + shift k) = i.age t := by
  simp [UnitID.age, shift_add]

theorem window_echo (f : ℝ → ℝ) (k : ℤ) {x} (hx : x ∈ s.window d (f ∘ s.H)) :
    dy (k * s.ticks) x ∈ s.window d (f ∘ s.H) := by
  obtain ⟨hx, b, y, i, l, hn, rfl, hl, ht⟩ := hx
  have he : s.way.Repeat (k * s.ticks) := g.good.repeat_echo k
  refine ⟨g.dy_exterior.mpr hx, b, _, _, _, he.on.mpr hn, putAt_dy .., ?_, ?_⟩
  · rwa [he.size hn.has]
  · rwa [Function.comp_apply, Pi.add_apply, tx_zero, age_shift, g.H_shift hn.has]

theorem dy_window (f : ℝ → ℝ) {k : ℤ} {x} :
    dy (k * s.ticks) x ∈ s.window d (f ∘ s.H) ↔ x ∈ s.window d (f ∘ s.H) :=
  ⟨fun hx => by simpa only [neg_mul, dy_neg_dy] using g.window_echo f (-k) hx, g.window_echo f k⟩

theorem carrier_echo {k : ℤ} {x} (hx : x ∈ s.exterior) :
    s.carrier (dy (k * s.ticks) x) = s.carrier x := by
  obtain ⟨b, y, hy, rfl⟩ := hx
  have he : s.way.Repeat (k * s.ticks) := g.good.repeat_echo k
  rw [← putAt_dy, g.carrier_chamber hy.1, g.carrier_chamber (he.exterior.mpr hy).1]
  by_cases h : y ∈ s.way.lanes b
  · have hn := g.good.on_lane h
    rw [g.phase_lane hn, g.phase_lane (he.on.mpr hn), rayExpr, rayExpr, he.size hn.has,
      he.label h, he.phase h, Pi.add_apply, tx_zero, age_shift, g.H_shift hn.has]
  · rw [phaseExpr, phaseExpr, ite_eq_right (he.lanes.not.mpr h), ite_eq_right h]

theorem null (hy : y ∈ Way.field) (hx : putAt b y ∈ s.surround) :
    symb (Reduced.psym (s.mint.base b y)) (grad (s.carrier ∘ putAt b) y) = 0 := by
  obtain ⟨i, l, he, -⟩ := g.surround hy hx
  have e : Reduced.decode (s.mint.base b y) = s.way.met b y :=
    Reduced.decode_encode_sliced (g.good.sliced b ((show _ < _ from hy).le.trans (by norm_num)))
  have f (a : Mat 4 4) (k : V 4) : symb a k = bil a k k := by
    simp only [symb, boxJet, bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [g.carrier_grad hy hx he, Reduced.psym_decode, e, f, bil_smul_left, bil_smul_right, bil,
    Matrix.smul_mulVec, dotProduct_smul, ← bil, g.good.k_null he.lanes]
  simp

theorem brim (c : Cue) : c.brim ⊆ s.exterior := by
  rintro _ ⟨y, hy : rad (sp y) = _, rfl⟩
  have hlo : 0.125 ≤ rad (sp y) := by rw [hy]; unfold Cue.size; split <;> norm_num
  have hhi : y ∈ Way.field := by
    change rad (sp y) < 0.138; rw [hy]; unfold Cue.size; split <;> norm_num
  refine ⟨c.side, y, ⟨hhi, ?_⟩, rfl⟩
  intro i hi _ hh
  exact not_lt_of_ge hlo ((g.good.centered _ hi _ (g.good.hole_tile hi hh)).trans (by norm_num))

theorem sighted (hc : ∀ x ∈ s.exterior, ContDiffAt ℝ ∞ s.carrier x) : s.Sighted where
  toPlotted := g.toPlotted
  age_high := g.high
  open_window := g.open_window
  window_iff ha := g.window_iff ha
  dy_window := g.dy_window
  brim_exterior := g.brim
  carrier_cd := hc _
  carrier_echo := g.carrier_echo
  carrier_eq := g.carrier_eq
  carrier_grad hy hx := g.carrier_grad hy hx
  null := g.null

end Observed
end Site

/-! ## Costs of the phase and application to theaters -/

namespace Control.Optic.VisionProof

open WJ Site
open scoped Topology ContDiff FastInstances FastInstances.Normed

local notation "Cd" => ContDiffAt ℝ ∞

theorem chain (c : Bool) (y : V 4) {f : V 4 → ℝ} (hf : Cd f (putAt c y)) :
    ‖grad (f ∘ putAt c) y‖ ≤ 4 * ‖(Render.rj1 f (putAt c y)).2‖ *
      ‖fderiv ℝ (fun z => (rad (putAt c y))⁻¹ • putAt c z) y‖ := by
  have h := (contDiff_putAt c).differentiable (by simp) y
  have hg : ‖grad (f ∘ putAt c) y‖ ≤ ‖fderiv ℝ (f ∘ putAt c) y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_pd_le ..)
  have g : ‖fderiv ℝ f (putAt c y)‖ ≤ 4 * ‖grad f (putAt c y)‖ := by
    refine (norm_fderiv_le_sum_pd ..).trans ((Finset.sum_le_sum
      (fun j _ => norm_le_pi_norm (grad f (putAt c y)) j)).trans ?_)
    simp
  rw [fderiv_comp y (hf.differentiableAt (by simp)) h] at hg
  refine (hg.trans ((ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_right g (norm_nonneg _)))).trans ?_
  have hp := (rad_pos_iff.mpr (putAt_ne c y)).ne'
  rw [show (Render.rj1 f (putAt c y)).2 = rad (putAt c y) • grad f (putAt c y) from rfl,
    fderiv_fun_const_smul h, norm_smul, norm_smul, norm_inv]
  exact le_of_eq (by field_simp)

theorem transition {B : Budget} (x : Hy ℝ) :
    SmoothJetAt B 1 Real.smoothTransition x := by
  by_cases h : Ev (x < 0)
  · exact JAt.zero.congr (h.mono fun h => (gt_mem_nhds h).mono fun _ h =>
      Real.smoothTransition.zero_of_nonpos h.le)
  by_cases k : Ev (1 < x)
  · exact (JAt.const (c := 1) (F := ℝ) (by ugrow [])).congr
      (k.mono fun k => (lt_mem_nhds k).mono fun _ k => Real.smoothTransition.one_of_one_le k.le)
  have e := (ev_not.mpr h).and (ev_not.mpr k)
  simp only [not_lt] at e
  exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) e

structure Witness (w : Theater) : Prop where
  fair : w.Fair
  rig : Way.Rig w.site.way w.site.K w.site.H
  plotted : Ev w.site.Plotted

namespace Witness
open scoped Ultra.JGrow

variable {w : Theater} (h : Witness w)
include h

theorem observed : Ev w.site.Observed := by
  have high : Ev (∀ i, w.site.has i → 2 ≤ w.site.H i) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => (h.fair.H_huge hi 2 (.const _)).mono le_of_lt
  have covers : Ev (∀ i, w.site.has i → w.site.way.Covers i (w.site.H i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hi => h.rig.covers hi (h.fair.H_huge hi)
  filter_upwards [h.plotted, h.rig.good, h.fair.regular, high, covers, h.fair.tent]
    with _ hp hg hr hh hc ht
  refine ⟨hp, hg, hr, hh _, hc _, ?_⟩
  by_cases e : ∃ i, w.site.has i
  · obtain ⟨j, hj⟩ := e
    exact ⟨4 * (1.1 * w.site.H j), fun _ hi =>
      mul_le_mul_of_nonneg_left (ht _ _ hi hj) (by norm_num)⟩
  · exact ⟨0, fun i hi => (e ⟨i, hi⟩).elim⟩

open Stab.Laser.Ray Control.Optic.FieldProof

local notation "S" => w.scale.sub

variable {b : Hy Bool} {y : Hy (V 4)}
variable {i : Hy UnitID} {l : Hy Label}

theorem bill (hy : Ev (y ∈ w.site.way.exterior b)) (hn : Ev (w.site.way.On b i l y))
    (ha : Ev (i.age (y 0) ≤ 4 * w.site.H i)) : Way.LaneBill w.site.way S b i y := by
  refine h.rig.lane hn (h.rig.far hn hy) ?_
  filter_upwards [h.observed, hn, ha] with _ g hn ha
  exact ha.trans (mul_le_mul_of_nonneg_right (by norm_num) (g.H_pos hn.has).le)

theorem ray (hy : Ev (y ∈ w.site.way.exterior b)) (hn : Ev (w.site.way.On b i l y))
    (ha : Ev (i.age (y 0) ≤ 4 * w.site.H i)) :
    SmoothJetAt S 1 (w.site.rayExpr b i) y := by
  have hi := hn.mono fun hn => hn.has
  have t := h.bill hy hn ha
  have f := h.rig.fare hi
  have hl : Ev (w.site.way.label b y ∈ w.site.way.labels i) := by
    filter_upwards [h.rig.good, hn] with _ g hn
    exact (g.label_eq hn).symm ▸ hn.small
  have size : SmoothJetAt S 1 (fun z => w.site.way.size i (w.site.way.label b z)) y :=
    t.label.comp_left ((f.size ((Budget.level 1).of_bound (f.label hl))).mono_budget w.level_le_sub)
  have age : SmoothJetAt S 1 (fun z => i.age (z 0)) y := by
    have k := ((jet_diff (B := S) y).apply 0).add
      (.const (c := i.age (y 0)) (by ugrow [t.age]))
    simpa only [Pi.sub_apply, UnitID.age, ← add_sub_assoc, sub_add_cancel] using k
  have u : SmoothJetAt S 1 (fun z => Real.smoothTransition
      (14 - w.site.way.size i (w.site.way.label b z))) y :=
    JAt.comp_left (by jgrow [size]) (transition _)
  have v : SmoothJetAt S 1 (fun z => Real.smoothTransition
      (4 - i.age (z 0) / w.site.H i)) y :=
    JAt.comp_left (by jgrow [age, (h.fair.H_huge hi).one_lt]) (transition _)
  unfold rayExpr
  jgrow [u, v, t.phase]

theorem chamber (hy : Ev (y ∈ w.site.way.exterior b)) :
    SmoothJetAt S 1 (w.site.carrier ∘ putAt b) y := by
  by_cases hd : Ev (Observed.Live w.site b y)
  · obtain ⟨i, hi⟩ := ev_exists.mp hd
    obtain ⟨l, hl⟩ := ev_exists.mp hi
    exact (h.ray hy hl.left hl.right.right).congr ((h.observed.and hl.left).mono
      fun h => h.1.carrier_loc h.2)
  · refine JAt.zero.congr ?_
    filter_upwards [h.observed, hy, ev_not.mpr hd] with _ g hy hd
    exact g.carrier_dead hy hd

omit h in
theorem field_rad {v} (hv : v ∈ Way.field) : rad (sp v) ≤ 0.14 :=
  le_trans (le_of_lt hv) (by norm_num)

variable {x : Hy (V 4)}

variable [FieldAPI]

theorem carrier_cj (hx : Ev (x ∈ w.site.exterior)) : CJ S 1 w.site.carrier x := by
  obtain ⟨b, hb⟩ := ev_exists.mp hx
  obtain ⟨y, hy⟩ := ev_exists.mp hb
  have t := (FieldAPI.cj_put (hy.left.mono fun hy => field_rad hy.1)).mpr (h.chamber hy.left)
  exact (t.congr_point (hy.right.mono fun e => congrArg dir e)).congr
    (hy.right.mono fun e => by simp only [e]; exact .rfl)

theorem sighted : Ev w.site.Sighted := by
  have hc : Ev (∀ x ∈ w.site.exterior, Cd w.site.carrier x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      (h.carrier_cj hx).cd ((h.plotted.and hx).mono fun h => h.1.exterior_X h.2)
  exact (h.observed.and hc).mono fun h => h.1.sighted h.2

theorem carrier_lo (hx : Ev (x ∈ w.site.aperture)) :
    1 ≲[S] ‖(Render.rj1 w.site.carrier x).2‖ := by
  have hs : Ev (x ∈ w.site.surround) :=
    (h.sighted.and hx).mono fun t => t.1.aperture_surround t.2
  obtain ⟨b, hb⟩ := ev_exists.mp hs.right
  obtain ⟨y, hy⟩ := ev_exists.mp hb
  obtain ⟨i, hi⟩ := ev_exists.mp hy
  obtain ⟨l, hl⟩ := ev_exists.mp hi
  have hn := hl.left
  have e := hl.right.left
  have he : Ev (y ∈ w.site.way.exterior b) := by
    filter_upwards [h.observed, hn, e, hs.left] with _ g hn e hx
    rwa [← g.exterior_iff (g.good.on_field hn), e]
  have ha : Ev (i.age (y 0) ≤ 4 * w.site.H i) := by
    filter_upwards [h.observed, hn, hl.right.right.right] with _ g hn ht
    exact ht.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (g.H_pos hn.has).le)
  have lo := (h.bill he hn ha).phase_grad.2
  have hj := (jet_Z (B := S) b (he.mono fun h => field_rad h.1)).fderiv.val
  refine lo.trans (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (y :=
    4 * ‖(Render.rj1 w.site.carrier x).2‖ *
      ‖fderiv ℝ (fun z => (rad (putAt b y))⁻¹ • putAt b z) y‖) ?_) (by ugrow [hj]))
  filter_upwards [h.sighted, he, hs, e] with _ g he hs e
  rw [← e] at hs ⊢
  have eg : grad (w.site.carrier ∘ putAt b) y = grad (w.site.way.phase b) y := by
    ext j; simp only [grad, pd, (g.carrier_eq he.1 hs).fderiv_eq]
  rw [← eg]
  exact chain _ _ (g.carrier_cd hs.1)

end Witness

lemma witness {w : Theater} (h : w.Online) : Witness w where
  fair := h.climate.toFair
  rig := h.climate.rig
  plotted := h.climate.rig.good.mono plotted

lemma wind {w : Theater} {r : Ask} {d : Hy (Bool → ℝ)} (hr : Proper w r d) :
    Wind w r := by
  have one (r : Ask) (h : Ev (‖r.z‖ = 1)) : Wind w r :=
    ⟨hr.online.climate.toFair, h.mono (fun e => e.ge),
      .of_le (.of_forall (norm_nonneg _)) (h.mono fun e => e.le)⟩
  cases r with
  | run => exact one _ (.of_forall norm_one)
  | reply j =>
    have v := hr.valid j rfl
    by_cases pin : j.pin
    · have c := v.challenge pin
      refine ⟨hr.online.climate.toFair, ?_, c.upper⟩
      filter_upwards [c.lower, hr.online.cert.one_le_toll, hr.online.climate.regular] with _ l t p
      exact (Real.one_le_exp (mul_nonneg (zero_le_one.trans t)
        (zero_le_one.trans p.one_le_period))).trans l
    · exact one _ (v.ctrl pin).left

public theorem makeSight [FieldAPI] : SightAPI where
  wind := wind
  sighted h := (witness h).sighted
  carrier_cj h := (witness h).carrier_cj
  carrier_lo h := (witness h).carrier_lo

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.VisionProof.makeSight

end Control.Optic.VisionProof
end

namespace Control.Optic

open Cyl WJ EAlg Stab.Laser Stab.Laser.GlobalK Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "Cd" => ContDiffAt ℝ ∞

structure Strong (s : Site) : Prop extends s.Sighted where
  domain : s.mint.Domain
  geo : s.way.Good
  effective {i} (hi : s.has i) : s.way.Effective s.T i

namespace Strong

lemma D_bil (l : LC SymIx ℝ) (u v : V 4) :
    -(l.vec u ⬝ᵥ v) = bil l.a v u + bil l.a u v := by
  rw [LC.vec, neg_dotProduct, neg_neg, Matrix.add_mulVec, add_dotProduct]
  exact congrArg₂ _ (dotProduct_comm ..) (dot_mv ..).symm

lemma dTheta_cd {v : WaveFn} {x : V 4} {θ : ℝ} (hv : Cd v (x, θ)) :
    Cd (fun y => dTheta v (y, θ)) x :=
  (cd_dTheta hv (by decide)).comp x (contDiffAt_id.prodMk contDiffAt_const)

variable {s : Site} (a : Strong s)
include a

/-! ## Independence between chambers -/

section

lemma chart_here {x} (hx : x ≠ 0) :
    s.mint.Here (chart x) (getAt (chart x) x) :=
  ⟨a.domain, (chart_radius hx).trans (by norm_num)⟩

variable [Bank.API]

section
variable {b : Bool} {y : V 4} (hy : rad (sp y) ≤ 0.139)
include hy

lemma merge : Bank.MergeLaws s.mint b y (chart (putAt b y))
    (getAt (chart (putAt b y)) (putAt b y)) :=
  Bank.API.merge ⟨a.domain, hy⟩ (a.chart_here (putAt_ne b y)) (chart_put (putAt_ne b y)).symm

variable (hx : putAt b y ∈ s.exterior)
include hx

lemma D {p : PhaseFn} (hp : Cd p (putAt b y)) :
    s.D p (putAt b y) = -((s.mint.localOp b y).vec (grad (s.carrier ∘ putAt b) y)
      ⬝ᵥ grad (p ∘ putAt b) y) := by
  dsimp only [Site.D, project]
  rw [D_bil, D_bil]
  have m := a.merge (b := b) hy
  have hc := a.carrier_cd hx
  exact congrArg₂ (· + ·) (m.bil hp hc).symm (m.bil hc hp).symm

lemma drift (g : Fabric) :
    s.drift g (putAt b y) =
      symb (fderiv ℝ Bank.qform.a (s.mint.par b y, 0) (0, g (putAt b y)))
        (grad (s.carrier ∘ putAt b) y) :=
  ((a.merge hy).drift (a.carrier_cd hx) _).symm

lemma transport {u : Fabric} (hu : Cd u (putAt b y)) :
    s.transport u (putAt b y) = (s.mint.localOp b y).transport
      (jCov (s.carrier ∘ putAt b) y) (j1 (u ∘ putAt b) y) :=
  ((a.merge hy).transport (a.carrier_cd hx) hu).symm

lemma W {v : WaveFn} {θ} (hv : Cd v (putAt b y, θ)) :
    s.W v (putAt b y, θ) = (s.mint.localOp b y).transport
      (jCov (s.carrier ∘ putAt b) y)
      (jFast (fun z => v (putAt b z.1, z.2)) (y, θ)).2.1 := by
  rw [dTheta_jFast (hv.of_le (by decide))]
  exact a.transport hy hx (dTheta_cd hv)

end

lemma Lin_congr {x} (hx : x ≠ 0) {g g' j j' : Fabric} {β β' : Cmd}
    (hg : Cd g x) (hβ : Cd β x)
    (eg : g =ᶠ[𝓝 x] g') (eβ : β =ᶠ[𝓝 x] β') (ej : j x = j' x) :
    s.Lin g β j x = s.Lin g' β' j' x := by
  obtain ⟨b, y, rfl, h⟩ : ∃ b y, putAt b y = x ∧ s.mint.Here b y :=
    ⟨_, _, chart_put hx, a.chart_here hx⟩
  have ej' : (-j) (putAt b y) = (-j') (putAt b y) := congrArg Neg.neg ej
  rw [Site.Lin, Site.Lin, ← h.laws.baseLin hg hβ,
    ← h.laws.baseLin (hg.congr_of_eventuallyEq eg.symm) (hβ.congr_of_eventuallyEq eβ.symm),
    Bank.dp_congr eβ ej',
    j2_congr (eg.comp_tendsto ((contDiff_putAt b).continuous.tendsto y))]

end

section
open SmoothBranching.Extensions

/-! ## Exterior geometry at the zoom -/

open Way (maxT)
open Stab.Port Stab.Laser.Ray Stab.Laser.Polar.Reef

variable {i : UnitID} (hi : s.has i)
include hi

local notation "q" => s.inlet i
local notation "params" => s.way.zoomParam s.T i

section

variable {T : ℝ} (hT : T ≤ maxT) {z : V 4}
include hT

lemma diamond (hz : z ∈ (q).c.diamond T) : s.way.blow i z ∈ s.way.diamond i T := by
  rw [← a.geo.inlet_diamond hi params hT, a.geo.zoom_blow hi]
  exact hz

lemma tile (hz : z ∈ (q).c.diamond T) : s.way.blow i z ∈ s.way.tile i :=
  a.geo.diamond_tile hi hT (a.diamond hi hT hz)

lemma global (hz : z ∈ (q).c.diamond T) : s.way.here i z ∈ s.diamond i T :=
  ⟨_, a.diamond hi hT hz, rfl⟩

lemma image : s.way.here i '' (q).c.diamond T = s.diamond i T := by
  ext x
  constructor
  · rintro ⟨_, hz, rfl⟩; exact a.global hi hT hz
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, (a.geo.inlet_diamond hi params hT y).mpr hy, ?_⟩
    rw [Way.here, a.geo.blow_zoom hi]

lemma overlap (hz : z ∈ (q).c.diamond T) :
    z ∈ (q).overlap T ↔ s.way.here i z ∈ s.exterior := by
  have h := a.geo.inlet_overlap hi params hT (s.way.blow i z)
  rw [a.geo.zoom_blow hi, and_iff_right (a.diamond hi hT hz)] at h
  rw [Way.here, a.exterior_iff (a.geo.tile_field hi (a.tile hi hT hz))]
  exact h

end

variable {z : V 4}
local notation "Y" => s.way.blow i z
local notation "Z" => s.way.here i z

lemma small (hz : z ∈ (q).c.diamond maxT) : ‖z‖ < 1 := by
  obtain ⟨y, hy, he⟩ := a.diamond hi le_rfl hz
  have h : ‖y‖ < 0.5 := (Way.dia_small hy).trans (by norm_num [maxT, Way.L])
  rw [← a.geo.zoom_blow hi z, ← he]
  refine (a.geo.chart_bound hi (h.le.trans (by norm_num))).trans_lt ?_
  linarith only [h]

section

variable (hz : z ∈ (s.inlet i).overlap maxT)
include hz

lemma field : Y ∈ Way.field := a.geo.tile_field hi (a.tile hi le_rfl hz.1)

lemma age : i.age (Y 0) < s.H i := by
  refine (a.geo.tile_slot hi (a.tile hi le_rfl hz.1)).2.trans_le ?_
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num), a.age_high hi]

lemma ext : Z ∈ s.exterior :=
  (a.overlap hi le_rfl hz.1).mp hz

lemma lane {h d} : z ∈ (q).lane h d ↔
    ∃ l, s.way.On i.origin i l Y ∧ s.way.size i l < d ∧ s.way.leg i.origin i l (Y 0) = h := by
  have f (l) : (q).On h (s.way.zoomLabel i l) z ↔
      s.way.On i.origin i l Y ∧ s.way.leg i.origin i l (Y 0) = h := by
    have e := a.geo.inlet_on hi params h l (a.diamond hi le_rfl hz.1)
    rw [a.geo.zoom_blow hi] at e
    exact e
  constructor
  · rintro ⟨l', ho, hl⟩
    obtain ⟨l, rfl⟩ : ∃ l, s.way.zoomLabel i l = l' :=
      ⟨_, a.geo.zoomLabel_relabel hi l'⟩
    rw [f] at ho
    exact ⟨l, ho.1, hl, ho.2⟩
  · rintro ⟨l, ho, hl, he⟩
    exact ⟨_, (f l).mpr ⟨ho, he⟩, hl⟩

lemma from_aperture (hx : Z ∈ s.aperture) : ∃ h, z ∈ (q).lane h 10 := by
  obtain ⟨-, j, l, ho, hl, -⟩ := (a.aperture_iff (a.field hi hz)).mp hx
  obtain rfl := a.geo.tile_own hi rfl (a.tile hi le_rfl hz.1) ho
  exact ⟨_, (a.lane hi hz).mpr ⟨l, ho, hl, rfl⟩⟩

lemma to_young (hx : ∃ h, z ∈ (q).lane h 10) : Z ∈ s.young := by
  obtain ⟨h, hl⟩ := hx
  obtain ⟨l, ho, hd, -⟩ := (a.lane hi hz).mp hl
  exact (a.young_iff (a.field hi hz)).mpr ⟨a.ext hi hz, i, l, ho, hd, a.age hi hz⟩

lemma carrier {h} (hl : z ∈ (q).lane h 12) :
    (q).c.φ h =ᶠ[𝓝 z] s.way.liftPhi i s.carrier := by
  obtain ⟨l, ho, hd, he⟩ := (a.lane hi hz).mp hl
  have hs : Z ∈ s.surround :=
    (a.surround_iff (a.field hi hz)).mpr ⟨a.ext hi hz, i, l, ho, hd, by
      linarith only [a.age hi hz, a.age_high hi]⟩
  have eq : ((q).c.φ h ∘ s.way.zoom i) =ᶠ[𝓝 Y] s.carrier ∘ putAt i.origin := by
    refine EventuallyEq.trans ?_ (a.carrier_eq (a.field hi hz) hs).symm
    filter_upwards [a.geo.near_on ho,
      (a.geo.diamond_open hi le_rfl).mem_nhds (a.diamond hi le_rfl hz.1)] with y hn hy
    have leg : s.way.leg i.origin i (s.way.label i.origin y) (y 0) = h := by
      rw [← he]
      classical
      exact if_congr hn.2 rfl rfl
    rw [← leg]
    exact a.geo.inlet_phase hn.1 hy params
  filter_upwards [((s.way.cd_blow i).continuous.tendsto z).eventually eq] with x hx
  rw [Function.comp_apply, a.geo.zoom_blow hi] at hx
  exact hx

end

/-! ## Operator transfers into a diamond -/

lemma laws [Bank.ZoomAPI] (hz : z ∈ (q).c.diamond maxT) :
    s.way.ZoomLaws s.T i z :=
  (a.effective hi).laws (a.small hi hz)

lemma dTheta_lift [Bank.ZoomAPI] (hz : z ∈ (q).c.diamond maxT)
    {v : WaveFn} {θ} (hv : Cd v (Z, θ)) :
    (jFast (s.way.liftV i v) (z, θ)).2.1 =
      j1 (s.way.liftU i (fun x => dTheta v (x, θ))) z := by
  have H := a.laws hi hz
  have hl : Cd (s.way.liftV i v) (z, θ) :=
    (H.link_cd.comp (z, θ) contDiffAt_fst).matrix_mulVec
      (hv.comp (z, θ) ((H.here_cd.comp (z, θ) contDiffAt_fst).prodMk contDiffAt_snd))
  have e : (fun y => dTheta (s.way.liftV i v) (y, θ)) =ᶠ[𝓝 z]
      s.way.liftU i (fun x => dTheta v (x, θ)) := by
    filter_upwards [
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
        ((hl.of_le (show 1 ≤ _ by decide)).eventually (by decide)),
      (H.here_cd.continuousAt.prodMk_nhds tendsto_const_nhds).eventually
        ((hv.of_le (show 1 ≤ _ by decide)).eventually (by decide))] with y hy hx
    have dy := dTheta_slice (hy.differentiableAt (by decide))
    have dx := dTheta_slice (hx.differentiableAt (by decide))
    exact dy.unique ((s.way.link i y).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ dx)
  rw [← j1_congr e]
  have d := cd_dTheta hl (m := ∞) (by decide)
  exact Prod.ext rfl (funext (dSpace_slice (d.differentiableAt (by decide))))

variable [Bank.API] [Bank.ZoomAPI]

lemma zoom_Lin (hz : z ∈ (q).c.diamond maxT)
    {g : Fabric} {β : Cmd} {j : Fabric} (hg : Cd g Z)
    (hβ : β =ᶠ[𝓝 Z] 0) (hj : j Z = 0) :
    (q).c.mean (s.way.liftU i g) z = s.way.liftR i (s.Lin g β j) z := by
  refine ((a.laws hi hz).baseLin hg).trans ?_
  have h : s.Lin g 0 0 Z = s.Lin g β j Z :=
    a.Lin_congr (putAt_ne _ _) hg contDiffAt_const .rfl hβ.symm hj.symm
  dsimp only [Way.liftR, Way.liftU]
  rw [← h, Site.Lin, neg_zero]
  rfl

variable (hz : z ∈ (s.inlet i).overlap maxT)
  {h : Half} (hl : z ∈ (s.inlet i).lane h 12)
include hz hl

lemma zoom_D {p : PhaseFn} (hp : Cd p Z) :
    (q).c.D ((q).c.φ h) (s.way.liftPhi i p) z =
      s.way.liftSe i (s.D p) z := by
  have H := a.laws hi hz.1
  have hx := a.ext hi hz
  have ch : s.D p Z = _ := a.D H.at_blow.radius hx hp
  rw [Cove.D, grad_congr (a.carrier hi hz hl), D_bil,
    Way.liftSe, ch, D_bil, mul_add]
  exact congrArg₂ (· + ·) (H.bil hp (a.carrier_cd hx)) (H.bil (a.carrier_cd hx) hp)

lemma zoom_drift (g : Fabric) :
    (q).c.h ((q).c.φ h) (s.way.liftU i g) z =
      s.way.liftSe i (s.drift g) z := by
  have H := a.laws hi hz.1
  have hx := a.ext hi hz
  have ch : s.drift g Z = _ := a.drift H.at_blow.radius hx g
  rw [Cove.h, grad_congr (a.carrier hi hz hl), Way.liftSe, ch]
  exact H.drift (a.carrier_cd hx) (g Z)

lemma zoom_W {v : WaveFn} {θ} (hv : Cd v (Z, θ)) :
    (q).c.W ((q).c.φ h) (s.way.liftV i v) (z, θ) =
      s.way.liftR i (fun x => s.W v (x, θ)) z := by
  have H := a.laws hi hz.1
  have hx := a.ext hi hz
  have ch : s.W v (Z, θ) = _ := a.transport H.at_blow.radius hx (dTheta_cd hv)
  dsimp only [Cove.W, Way.liftR, Way.liftU]
  rw [jCov_congr (a.carrier hi hz hl), a.dTheta_lift hi hz.1 hv, ch]
  exact H.transport (a.carrier_cd hx) (dTheta_cd hv)

end

lemma focused [Bank.API] [Bank.ZoomAPI] : s.Focused where
  toSighted := a.toSighted
  D_eqn := a.D
  drift_eqn := a.drift
  transport_eqn := a.transport
  W_eqn := a.W
  Lin_congr := a.Lin_congr
  zoom_small := a.small
  zoom_diamond := a.global
  zoom_overlap := a.overlap
  zoom_image := a.image
  zoom_aperture hi _ hz :=
    ⟨a.from_aperture hi hz, fun h => a.young_aperture (a.to_young hi hz h)⟩
  zoom_young hi _ hz ha := a.to_young hi hz (a.from_aperture hi hz ha)
  zoom_carrier := a.carrier
  zoom_Lin hi _ hz := a.zoom_Lin hi hz
  zoom_D hi _ hz := a.zoom_D hi hz
  zoom_drift hi _ hz := a.zoom_drift hi hz
  zoom_W hi _ hz := a.zoom_W hi hz

end Strong

/-! ## The slow metric contribution preserves slowness -/

lemma drift_twist [Bank.API] {s : Site} (h : s.Focused) (he : s.mint.Echo s.ticks)
    {z : ℂ} {g : Duo Fabric} (hg : Twist s z s.exterior g) :
    Twist s z s.exterior (fun b => s.drift (g b)) := by
  intro x hx b
  obtain ⟨c, y, hy, rfl⟩ := hx
  have hx : putAt c y ∈ s.exterior := ⟨c, y, hy, rfl⟩
  have hr : rad (sp y) ≤ 0.139 :=
    (show rad (sp y) < 0.138 from hy.1).le.trans (by norm_num)
  let v : V 4 := tx (Cyl.shift s.ticks) 0
  have hx' : putAt c (y + v) ∈ s.exterior := by
    rw [putAt_dy]; simpa only [one_mul] using (h.dy_exterior (k := 1)).mpr hx
  have hr' : rad (sp (y + v)) ≤ 0.139 := by
    simpa only [v, sp_add, sp_tx, add_zero] using hr
  have germ : (fun y => (s.carrier ∘ putAt c) (y + v)) =ᶠ[𝓝 y] s.carrier ∘ putAt c := by
    filter_upwards [((contDiff_putAt c).continuous.tendsto y).eventually
      (h.open_exterior.eventually_mem hx)] with y hy
    rw [Function.comp_apply, putAt_dy]
    simpa only [one_mul, Function.comp_apply] using h.carrier_echo (k := 1) hy
  have grad_echo : grad (s.carrier ∘ putAt c) (y + v) = grad (s.carrier ∘ putAt c) y := by
    funext i
    simpa only [grad, pd, fderiv_comp_add_right] using congrFun (grad_congr germ) i
  let a := Replay.probe b * z
  have e : ((0 : Bank.Param), g b (putAt c (y + v))) =
      a.re • (0, g false (putAt c y)) - a.im • (0, g true (putAt c y)) :=
    Prod.ext (by simp) (by rw [putAt_dy]; exact hg _ hx b)
  dsimp only [rotate]
  rw [← putAt_dy, h.drift_eqn hr' hx', he.echoes.par, grad_echo,
    h.drift_eqn hr hx, h.drift_eqn hr hx, e, map_sub, map_smul, map_smul,
    symb_sub, symb_smul, symb_smul]
  rfl

lemma symb_jet {B : Budget} {w : Hy ℝ} {a : Hy (V 4 → Mat 4 4)} {k : Hy (V 4 → V 4)}
    {y : Hy (V 4)} (ha : SmoothJetAt B w a y) (hk : SmoothJetAt B 1 k y) :
    SmoothJetAt B w (fun y => symb (a y) (k y)) y := by
  unfold symb boxJet
  refine JAt.sum fun i _ => JAt.sum fun j _ => ?_
  simpa only [mul_one] using ((ha.apply i).apply j).smul ((hk.apply i).mul (hk.apply j))

lemma drift_slow [SightAPI] [FieldAPI] [Bank.API] {w : Theater} (hw : w.Online)
    (hf : Ev w.site.Focused) (he : Ev (w.site.mint.Echo w.site.ticks))
    (ha : ∀ (c : Hy Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.139) →
      SmoothJetAt w.scale.sub 1
        (fun y => fderiv ℝ Bank.qform.a (w.site.mint.par c y, 0)) y)
    {r : Ask} {g : Hy (Duo Fabric)} (hg : Slow w r g) :
    Slow w r (fun b => w.site.drift (g b)) := by
  constructor
  · filter_upwards [hf, he, hg.twist] with _ f e t using drift_twist f e t
  · filter_upwards [hg.support] with _ h x hx hshape b
    dsimp only [Site.drift, project]
    rw [h x hx hshape b, Prod.mk_zero_zero, map_zero]
    simp [symb, boxJet]
  · intro b x hx
    obtain ⟨c, hc⟩ := ev_exists.mp hx
    obtain ⟨y, hy⟩ := ev_exists.mp hc
    have hput : Ev (putAt c y ∈ w.site.exterior) :=
      (hx.and hy.right).mono fun h => h.2.symm ▸ h.1
    have hr : Ev (rad (sp y) < 0.139) := hy.left.mono fun h =>
      (show rad (sp y) < 0.138 from h.1).trans (by norm_num)
    have hr' : Ev (rad (sp y) ≤ 0.14) := hr.mono fun h => h.le.trans (by norm_num)
    have hgc : CJ w.scale.sub (w.site.weight r.z x) (g b) (putAt c y) :=
      ((hg.jets b x hx).congr_point (hy.right.mono fun e => congrArg dir e.symm)).congr
        (hy.right.mono fun e => by simp only [e]; exact .rfl)
    have hg' := (cj_put hr').mp hgc
    have k : SmoothJetAt w.scale.sub 1 (grad (w.site.carrier ∘ putAt c)) y :=
      JAt.pi fun j => ((cj_put hr').mp (hw.carrier_cj hput)).pd j
    have t := symb_jet ((ha c y (hr.mono (·.le))).clm_apply (JAt.zero.prodMk hg')) k
    simp only [one_mul] at t
    suffices h : CJ w.scale.sub (w.site.weight r.z x) (w.site.drift (g b)) (putAt c y) from
      (h.congr_point (hy.right.mono fun e => congrArg dir e)).congr
        (hy.right.mono fun e => by simp only [e]; exact .rfl)
    refine (cj_put hr').mpr (t.congr ?_)
    filter_upwards [hf, hr, hput] with _ f hr hput
    have d : ∀ᶠ z in 𝓝 y, rad (sp z) < 0.139 :=
      (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hr)
    filter_upwards [d, ((contDiff_putAt c).continuous.tendsto y).eventually
      (f.open_exterior.eventually_mem hput)] with z hz hx
    exact f.drift_eqn hz.le hx _

section
variable [SightAPI] [Bank.API] [Bank.ZoomAPI] [Bank.SafeAPI] [Bank.SpotAPI]

lemma getFocus {w : Theater} (hw : w.Online) : Ev w.site.Focused := by
  filter_upwards [hw.sighted, hw.safe.domain, hw.climate.rig.good, hw.equipped]
    with _ s d g e using (Strong.focused ⟨s, d, g, e.effective⟩)

end

public theorem makeFocus [FieldAPI] [SightAPI] [Bank.API] [Bank.ZoomAPI]
    [Bank.SafeAPI] [Bank.SpotAPI] : FocusAPI where
  focused := getFocus
  drift_slow {w} _ hw := drift_slow hw (getFocus hw) hw.safe.echo fun c _ hy => by
    have q := hw.safe.chamber c hy
    have m := q.margin (u := 0) (by simp only [norm_zero]; ugrow [])
    exact ((q.par.prodMk JAt.zero).comp_left m.a.fderiv).mono_budget w.level_le_sub

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Optic.makeFocus
end Control.Optic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
