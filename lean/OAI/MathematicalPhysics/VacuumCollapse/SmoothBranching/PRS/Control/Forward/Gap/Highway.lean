module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap.PreBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.ReferenceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlLightHalf
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# The lane tube

We build a straight tube for gap propagation in one chamber. Its
base is an aperture in lane coordinates; time there is just
outward chamber time.

We spell out the geometry in ordinary terms. The tube is anchored
by a single test point — think of the last point to test.

We use the geometry in `Traveler.quiet` given the box and crossing
properties. Finally we apply this to a `Concert`, using half-transport
on the lanes to verify the crossing hypotheses.

See PRS III.H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

section
namespace Road

open Ultra EAlg WJ Stab.Laser Stab.Laser.Ray
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open Way (L L_pos)
open Stab.Laser.Focus (X)

section Geometry

variable (s : Site) (b : Bool) (i : UnitID) (j : Bool) (a : X)

/-- Test point. We needn't test too close to the rim. -/
structure Aim (x : X) : Prop where
  pass : passing s b i j x
  time : x 0 ≤ 2 * s.period
  rim : rad (sp x) ≤ 0.132

structure Plan : Prop where
  good : s.way.Good
  period : 1 ≤ s.period
  age : 2 ≤ s.H i
  aim : Aim s b i j a

def dt := s.way.span i * (0.006 * L)

def lo := if j then s.way.kick b i else s.way.blowTime i (0.024 * L)

def hi := a 0 + dt s i

def aperture : Set (V 3) :=
  {z | s.way.size i (z 0, sp z) ≤ 9.5}

def lid (y : X) :=
  Real.smoothTransition (2 * (9.5 - s.way.size i (Label.unpack y)))

def box : Set X :=
  {y | lo s b i j ≤ y 0 ∧ y 0 ≤ hi s i a ∧ sp y ∈ aperture s i}

def debut : Set X :=
  {y | y 0 ≤ lo s b i j + dt s i} ∩ box s b i j a

def seat : Set X :=
  {y | y ∈ box s b i j a ∧ lo s b i j + dt s i ≤ y 0 ∧ y 0 ≤ hi s i a - dt s i ∧ lid s i y = 1}

def lane : Set X :=
  {y | s.way.Pass b i (Label.unpack y) (y 0)}

variable {s b i j a} {x y : X}

lemma Aim.has (h : Aim s b i j x) : s.way.has i := by
  obtain ⟨_, k, _⟩ := h.pass.1
  exact k.has

lemma Aim.apart (h : Aim s i.origin i j x) (g : s.way.Good) :
    0.05 * L < |s.way.zoomTime i (x 0)| := by
  obtain ⟨_, k, _⟩ := h.pass.1
  by_contra! near
  have e := g.chart_loc h.has (near.trans (by norm_num [Way.L]))
  have z := g.short_bound h.has k.small (near.trans (by linarith only [L_pos]))
  rw [k.eq] at z
  linarith only [near, z, h.pass.2.2.2 rfl _ e.symm, L_pos]

lemma Aim.out (h : Aim s b i false x) (g : s.way.Good) :
    b = i.origin ∧ 0.05 * L < s.way.zoomTime i (x 0) := by
  obtain ⟨_, k, _⟩ := h.pass.1
  have r := h.pass.2.1
  rw [incoming, g.index_eq k, g.label_eq k] at r
  split at r
  · next e =>
    obtain ⟨rfl, t⟩ := e
    refine ⟨rfl, (lt_abs.mp (h.apart g)).resolve_right ?_⟩
    have lt := g.zoomTime_mono h.has t
    have z := (abs_lt.mp (g.clock_zoom h.has k.small)).1
    linarith only [z, lt, show 5 * Way.tw ≤ 0.05 * L by norm_num [Way.tw, Way.L]]
  · cases r

lemma Aim.rear (h : Aim s i.origin i true x) (g : s.way.Good) :
    s.way.zoomTime i (x 0) < -(0.05 * L) := by
  obtain ⟨_, k, _⟩ := h.pass.1
  have r := h.pass.2.1
  rw [incoming, g.index_eq k, g.label_eq k] at r
  split at r
  · cases r
  next e =>
    have le := (g.zoomTime_mono h.has).monotone (not_lt.mp (fun t => e ⟨rfl, t⟩))
    have z := (abs_lt.mp (g.clock_zoom h.has k.small)).2
    rcases lt_abs.mp (h.apart g) with f | f
    · linarith only [z, le, f, show 5 * Way.tw ≤ 0.05 * L by norm_num [Way.tw, Way.L]]
    · linarith only [f]

lemma gap (g : s.way.Good) (h : s.way.has i) (t : ℝ) :
    s.way.zoomTime i (t + dt s i) = s.way.zoomTime i t + 0.006 * L := by
  rw [Way.zoomTime, add_sub_right_comm, add_div, dt,
    mul_div_cancel_left₀ _ (g.span_pos h).ne']
  rfl

lemma kick_gap (g : s.way.Good) (h : s.way.has i) (b : Bool) {l : Label} (k : l ∈ s.way.labels i) :
    s.way.kick b i + dt s i < s.way.reach b i l 0.136 := by
  refine (g.kick_window b h k ?_).2
  rw [add_sub_cancel_left, dt, abs_of_pos (mul_pos (g.span_pos h) (by norm_num [Way.L]))]
  exact mul_le_of_le_one_right (g.span_pos h).le (by norm_num [Way.L])

lemma Aim.lower (h : Aim s b i j x) (g : s.way.Good) :
    lo s b i j + dt s i ≤ x 0 := by
  cases j
  · apply (g.zoomTime_mono h.has).le_iff_le.mp
    rw [gap g h.has, lo, ite_eq_right (by decide), g.zoom_blowTime h.has]
    linarith only [(h.out g).2, L_pos]
  · obtain ⟨_, k, _⟩ := h.pass.1
    exact (kick_gap g h.has b k.small).le.trans
      (((g.on_reach k Way.sleeve_kick).2.mpr (h.rim.trans_lt (by norm_num))).le)

lemma lid_sm : ContDiff ℝ ∞ (lid s i) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub
    ((Way.cd_size _ _).comp Label.cd_unpack)))

lemma lid_supp (n : lid s i y ≠ 0) : sp y ∈ aperture s i := by
  show s.way.size i (Label.unpack y) ≤ _
  by_contra! e
  exact n (Real.smoothTransition.zero_of_nonpos (by linarith only [e]))

namespace Plan

variable (p : Plan s b i j a)
include p

lemma has : s.way.has i := p.aim.has

lemma pos : 0 < dt s i := mul_pos (p.good.span_pos p.has) (by norm_num [Way.L])

lemma le : lo s b i j ≤ hi s i a := by
  rw [hi]
  linarith only [p.pos, p.aim.lower p.good]

lemma small : dt s i < 1 := calc
  _ ≤ s.way.span i := mul_le_of_le_one_right (p.good.span_pos p.has).le (by norm_num [Way.L])
  _ < _ := (p.good.span_small p.has).trans (by norm_num)

/-- All earlier test points are seated. -/
lemma seats (h : Aim s b i j x) (le : x 0 ≤ a 0) :
    x ∈ s.way.map b i '' seat s b i j a := by
  obtain ⟨l, on, size⟩ := h.pass.1
  have k : lid s i (l.pack (x 0)) = 1 := by
    rw [lid, Label.unpack_pack]
    exact Real.smoothTransition.one_of_one_le (by linarith only [size])
  refine ⟨l.pack (x 0), ⟨⟨?_, ?_, lid_supp (k ▸ one_ne_zero)⟩, h.lower p.good, ?_, k⟩, ?_⟩
  · rw [Label.pack_time]; linarith only [p.pos, h.lower p.good]
  · rw [Label.pack_time, hi]; linarith only [le, p.pos]
  · rwa [Label.pack_time, hi, add_sub_cancel_right]
  · rw [Way.map_pack, on.eq]

end Plan

structure Legal (s : Site) (b : Bool) (i : UnitID) (y : X) : Prop where
  pass : s.way.Pass b i (Label.unpack y) (y 0)
  sep : b = i.origin → 0.02 * L < |s.way.zoomTime i (y 0)|
  size : s.way.size i (Label.unpack y) < 10
  age : i.age (y 0) < 2 * s.H i + 2
  short : i.age (y 0) ≤ 6 * s.H i
  long : i.age (y 0) ≤ 100 * s.H i
  early : y 0 < 3 * s.period

lemma out_lower (g : s.way.Good) (h : s.way.has i) (le : lo s b i false ≤ y 0) :
    0.024 * L ≤ s.way.zoomTime i (y 0) := by
  simpa [lo, g.zoom_blowTime h] using (g.zoomTime_mono h).monotone le

lemma Plan.sep (p : Plan s b i j a) (k : y ∈ box s b i j a) (e : b = i.origin) :
    0.02 * L < |s.way.zoomTime i (y 0)| := by
  subst b
  cases j
  · exact lt_abs.mpr (.inl ((by norm_num [Way.L] : 0.02 * L < 0.024 * L).trans_le
      (out_lower p.good p.has k.1)))
  · have t := (p.good.zoomTime_mono p.has).monotone k.2.1
    rw [hi, gap p.good p.has] at t
    refine lt_abs.mpr (.inr ?_)
    linarith only [t, p.aim.rear p.good, L_pos]

lemma Plan.legal (p : Plan s b i j a) (k : y ∈ box s b i j a) : Legal s b i y := by
  have size : s.way.size i (Label.unpack y) < 10 :=
    (show s.way.size i (Label.unpack y) ≤ 9.5 from k.2.2).trans_lt (by norm_num)
  have lab : Label.unpack y ∈ s.way.labels i := size.trans (by norm_num)
  have clock : |s.way.zoomTime i (s.way.clock i (Label.unpack y).1)| ≤ 0.02 * L :=
    (p.good.clock_zoom p.has lab).le.trans (by norm_num [Way.tw, Way.L])
  have after : s.way.start b i (Label.unpack y) < y 0 := by
    cases j
    · obtain ⟨rfl, _⟩ := p.aim.out p.good
      apply (p.good.start_clock p.has lab).trans
      apply (p.good.zoomTime_mono p.has).lt_iff_lt.mp
      linarith only [(abs_le.mp clock).2, L_pos, out_lower p.good p.has k.1]
    · exact (p.good.start_kick b p.has lab).trans_le k.1
  have u : y 0 ≤ a 0 + dt s i := k.2.1
  have age : i.age (y 0) < 2 * s.H i + 2 := by
    have z := p.aim.pass.2.2.1
    unfold UnitID.age at z ⊢
    linarith only [z, u, p.small]
  refine ⟨⟨p.has, lab, after, ?_⟩, p.sep k, size, age, ?_, ?_, ?_⟩
  · intro e f
    rw [← f] at clock
    exact (p.sep k e).not_ge clock
  · linarith only [age, p.age]
  · linarith only [age, p.age]
  · linarith only [p.period, u, p.small, p.aim.time]

namespace Legal

variable (k : Legal s b i y)
include k

lemma on : s.way.On b i (Label.unpack y) (s.way.map b i y) := k.pass.on

lemma aperture : Aperture s b (s.way.map b i y) :=
  ⟨_, _, k.on, k.size, k.age⟩

lemma far : s.way.Far b i (y 0) :=
  fun e => (show 0.001 * L ≤ 0.02 * L by norm_num [Way.L]).trans (k.sep e).le

lemma clean (g : s.way.Good) :
    ∀ᶠ x in 𝓝 (s.way.map b i y), pristine s b x := by
  have n : ∀ᶠ x in 𝓝 (s.way.map b i y), b = i.origin → 0.02 * L < |s.way.zoomTime i (x 0)| := by
    by_cases e : b = i.origin
    · have h : Continuous (fun x : X => |s.way.zoomTime i (x 0)|) :=
        (((continuous_apply _).sub continuous_const).div_const _).abs
      exact ((h.continuousAt (x := s.way.map b i y)).eventually (lt_mem_nhds (k.sep e))).mono (fun x hx _ => hx)
    · exact .of_forall (fun _ eb => (e eb).elim)
  filter_upwards [n, g.near_on k.on,
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds k.early)] with x sep h t
  refine ⟨⟨g.on_field h.1, t.le⟩, ?_⟩
  rintro m ⟨⟨hm, e⟩, z, small, rfl⟩
  have tile := g.chart_bound hm (small.trans (by norm_num [Way.L]))
  cases g.tile_own hm e (tile.trans (by
    have : L = 0.001 := rfl
    linarith only [small, this])) h.1
  specialize sep e
  rw [Way.chart_time] at sep
  have nz : |z 0| ≤ L / 100 := (norm_le_pi_norm z 0).trans small
  have err := g.stamp_err hm (nz.trans (by norm_num [Way.L]))
  linarith only [abs_sub_abs_le_abs_sub (s.way.zoomTime i (s.way.stamp i (z 0))) (z 0),
    err, sep, nz, L_pos]

end Legal

lemma Plan.rear (p : Plan s b i true a) (k : y ∈ debut s b i true a) :
    0.130 < rad (sp (s.way.map b i y)) := by
  have h := (p.legal k.2).on
  have w : y 0 ≤ s.way.kick b i + dt s i := k.1
  have r := (p.good.on_reach h Way.sleeve_kick).1.mp
    (w.trans_lt (kick_gap p.good p.has _ h.small))
  exact lt_trans (by norm_num) r

/-- Launch strip. Small enough for box tests; also away from axis. -/
structure Launch (s : Site) (b : Bool) (i : UnitID) (x : X) : Prop where
  time : x 0 ≤ 2 * s.period
  box : boxed s b i (L / 16) x
  radial : 0.01 * L ≤ rad (sp (s.way.loc i x))
  aperture : Aperture s b x

lemma radial {l : Label} (g : s.way.Good) (h : s.way.On i.origin i l x)
    (m : x ∈ s.way.diamond i Way.maxT) (w : 0.02 * L ≤ s.way.loc i x 0) :
    0.01 * L ≤ rad (sp (s.way.loc i x)) := by
  have k := (abs_le.mp (g.cone_width h m)).2
  generalize s.way.leg _ _ _ _ = c at k
  cases c <;> simp only [Half.sign] at k <;>
    linarith only [w, k, L_pos, rad_nonneg (sp (s.way.loc i x))]

lemma Plan.launch (p : Plan s b i false a) (k : y ∈ debut s b i false a) :
    Launch s b i (s.way.map b i y) := by
  obtain ⟨rfl, _⟩ := p.aim.out p.good
  have time : y 0 ≤ _ := le_trans k.1 (p.aim.lower p.good)
  have ok := p.legal k.2
  let x := s.way.map i.origin i y
  have u := (p.good.zoomTime_mono p.has).monotone k.1
  rw [gap p.good p.has, lo, ite_eq_right (by decide), p.good.zoom_blowTime p.has] at u
  have v := out_lower p.good p.has k.2.1
  have d : |s.way.zoomTime i (y 0)| ≤ 0.031 * L := abs_le.mpr (by
    constructor <;> linarith only [u, v, L_pos])
  have sm := d.trans (show 0.031 * L ≤ 4 * L by linarith only [L_pos])
  have m : |s.way.zoomTime i (x 0)| ≤ 1.2 := d.trans (by norm_num [Way.L])
  refine ⟨time.trans p.aim.time, ?_, ?_, ok.aperture⟩
  · refine ⟨⟨p.has, rfl⟩, _, ?_, (p.good.chart_loc p.has m).symm⟩
    exact (p.good.short_bound p.has ok.pass.small sm).trans (by linarith only [d, L_pos])
  · apply radial p.good ok.on (s.way.diamond_mono i (by unfold Way.maxT; linarith only [L_pos])
      (p.good.short_diamond p.has ok.pass.small sm))
    change _ ≤ s.way.loc i x 0
    change _ ≤ s.way.zoomTime i (x 0) at v
    change |s.way.zoomTime i (x 0)| ≤ _ at d
    linarith only [v, d, (abs_le.mp (p.good.loc_time_err p.has m)).1, L_pos]

lemma closed : IsClosed (aperture s i) :=
  isClosed_le ((Way.cd_size s.way i).continuous.comp
    ((continuous_apply _).prodMk continuous_sp)) continuous_const

lemma bounded (g : s.way.Good) (h : s.way.has i) :
    ∀ z ∈ aperture s i, ‖z‖ ≤ 1 := by
  intro z hz
  have k : (z 0, sp z) ∈ s.way.labels i :=
    (show s.way.size i _ ≤ 9.5 from hz).trans_lt (by norm_num)
  have tw : 4 * Way.tw ≤ 1 := by norm_num [Way.tw, Way.L]
  have w := g.w_small h
  rw [← tx_sp z, norm_tx]
  refine max_le ?_ ((norm_le_rad _).trans ((g.label_dir h k).le.trans (by linarith only [tw, w])))
  have t : |z 0 / s.way.ζ i| ≤ 1 := (g.label_time h k).le.trans tw
  rw [abs_div, abs_of_pos (g.ζ_pos h), div_le_one (g.ζ_pos h)] at t
  exact t.trans (pow_le_one₀ (g.w_pos h).le (by linarith only [tw, w]))

lemma aperture_zero : 0 ∈ aperture s i := by
  show s.way.size i 0 ≤ _
  rw [Way.size_zero]
  norm_num

lemma Plan.vertical (p : Plan s b i j a) (t : ℝ) (e : t = lo s b i j ∨ t = hi s i a) :
    Legal s b i (tx t 0) := by
  apply p.legal
  rcases e with rfl | rfl
  · exact ⟨le_rfl, p.le, aperture_zero⟩
  · exact ⟨p.le, le_rfl, aperture_zero⟩

/-! ## Lane coordinates -/

lemma pass (h : y ∈ lane s b i) : s.way.Pass b i (Label.unpack y) (y 0) := h

section
variable (g : s.way.Good)
include g

lemma lane_open : IsOpen (lane s b i) :=
  (g.pass_open b i).preimage
    ((Label.cd_unpack (m := ∞)).continuous.prodMk (continuous_apply _))

lemma patch : Turn.Patch (lane s b i) (s.way.map b i '' lane s b i)
    (s.way.map b i) (s.way.inv b) := by
  refine Turn.Patch.make (lane_open g) ?_ ?_ ?_
  · intro y h
    exact (g.inv_eq (pass h).on).trans (Label.pack_unpack y)
  · intro y h
    have k := pass h
    exact (g.place_cd k.has k.small k.after.le).comp y
      (Label.cd_unpack.prodMk (contDiff_apply ..)).contDiffAt
  · intro y h
    exact Label.cd_pack.contDiffAt.comp _
      ((g.label_cd (pass h).on.lanes).prodMk (contDiff_apply ..).contDiffAt)

def pitch (s : Site) (i : UnitID) : X := Pi.single 1 (s.way.ζ i)⁻¹

lemma linear_pitch (h : y ∈ lane s b i) :
    s.way.phase b (s.way.map b i y) = linear (pitch s i) y := by
  rw [linear, pitch, single_dotProduct, mul_comm, ← div_eq_mul_inv]
  exact g.phase_eq (pass h).on

lemma direction (h : y ∈ lane s b i) :
    (jacmat (s.way.inv b) (s.way.map b i y))ᵀ *ᵥ pitch s i =
      (s.way.ζ i)⁻¹ • s.way.k b (s.way.map b i y) := by
  have d := ((patch g).cd' _ ((patch g).fwd h)).differentiableAt (by decide)
  funext j
  rw [pitch, Matrix.mulVec, dotProduct_single, Matrix.transpose_apply, jacmat_apply,
    ← pd_apply d, mul_comm]
  rfl

lemma velocity (h : y ∈ lane s b i) :
    pd 0 (s.way.map b i) y = s.way.velocity b (s.way.map b i y) := by
  have e : tx 1 0 = (Pi.single 0 1 : X) := by ext j; fin_cases j <;> rfl
  let z (t : ℝ) := tx t (sp y)
  have d : HasDerivAt z (Pi.single 0 1) (y 0) :=
    e ▸ (hasDerivAt_id' _).tx (hasDerivAt_const _ _)
  have zy : z (y 0) = y := tx_sp y
  have w := ((patch g).cd _ (show z (y 0) ∈ lane s b i from zy.symm ▸ h)).differentiableAt (by decide)
  have f := w.hasFDerivAt.comp_hasDerivAt (y 0) d
  rw [zy] at f
  have m : s.way.map b i ∘ z = s.way.place b i (Label.unpack y) := by
    funext t
    simp [z, Way.map, Label.unpack]
  rw [m] at f
  have j := g.deriv_place (pass h).on
  rw [Way.place_time] at j
  exact f.unique j

end
end Geometry

/-! ## Tube assembly -/

variable (l : Loc) (b : Bool) (i : Hy UnitID) (j : Bool) (a : Hy X)

local notation "W" => l.site.way
local notation "K" => l.scale.K

/-- A tube anchored at the last test point. -/
structure Drive : Prop where
  rig : Way.Rig W K l.site.H
  plan : Ev (Plan l.site b i j a)

variable {l b i j a} {y : Hy X}

local notation "ok" => Ev (Legal l.site b i y)
local notation "rig" => Way.Rig l.site.way l.scale.K l.site.H
local notation "β" => l.scale.sub

lemma bill (r : rig) (k : ok) :
    Way.LaneBill W β b i (l.site.way.map b i y) :=
  r.lane (k.mono Legal.on) (k.mono Legal.far) (k.mono Legal.long)

lemma age (r : rig) (k : ok) : i.age (y 0) ≲[β] 1 := (bill r k).age

namespace Drive
variable (d : Drive l b i j a)
include d

lemma has : Ev (l.site.way.has i) := d.plan.mono Plan.has

lemma length : hi l.site i a - lo l.site b i j ≲[β] 1 := by
  have z := age d.rig (d.plan.mono (fun p => p.vertical _ (.inl rfl)))
  have w := age d.rig (d.plan.mono (fun p => p.vertical _ (.inr rfl)))
  simpa [UnitID.age] using w.sub z

def tube : Tube l.scale where
  lo := lo l.site b i j
  hi := hi l.site i a
  aperture := aperture l.site i
  le := d.plan.mono Plan.le
  size := d.length
  rad := 1
  rad_size := .refl _
  closed := .of_forall closed
  bounded := d.plan.mono fun p => bounded p.good p.has

lemma legal (m : Ev (y ∈ d.tube.box)) : ok := filter_all _ => (¡d.plan).legal ¡m

end Drive

open Stab.Laser.Focus

section Center
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {c : Budget} {x : Hy E}

lemma centered_id : SJ c 1 (fun z => z - x) x := by
  simp only [sub_eq_neg_add]
  apply JAt.comp_add_left (-x) (f := fun y => y)
  simpa only [neg_add_cancel] using (sj_id_zero E).mono_budget (Budget.base_le c)

lemma center {f : Hy (E → F)} (h : SJ c 1 f x) :
    SJ c 1 (fun y => f y - f x) x := h.sub (.const h.val)

end Center

lemma unpack_jet {c : Budget} : SJ c 1 (fun z => Label.unpack z - Label.unpack y) y :=
  ((sj_sp centered_id).apply 0).prodMk (sj_sp (sj_sp centered_id))

lemma lid_jet (r : rig) (k : ok) :
    SJ β 1 (lid l.site i) y := by
  have f := r.fare (k.mono fun h => h.pass.has)
  have z := f.label (k.mono fun h => h.pass.small)
  have n := (f.size ((Budget.level 1).of_bound z)).mono_budget l.level_le_sub
  have m : SJ β 1 (fun z => 2 * (9.5 - l.site.way.size i (Label.unpack z))) y := by
    fjgrow [n.comp_centered (f := Label.unpack) unpack_jet]
  exact sj_transition (m.sm.mono ContDiffAt.continuousAt) (fun _ => m)

def Drive.stops (d : Drive l b i j a) : Stops d.tube where
  dt := dt l.site i
  pos := d.plan.mono Plan.pos
  cost := by
    unfold dt
    ugrow [(d.rig.fare d.has).span.2.mono l.level_le_sub, L_pos]
  lid := lid l.site i
  sm := .of_forall lid_sm
  supp := .of_forall (fun _ => lid_supp)
  jet m := lid_jet d.rig (d.legal m)

lemma chart_jet (r : rig) (k : ok) :
    CJ l.scale (l.site.way.map b i) y := by
  have h := (r.ray_pass (k.mono Legal.pass) (k.mono Legal.long)).map
  simp only [Label.pack_unpack] at h
  unfold CJ
  simpa only [sub_sub_sub_cancel_right] using center h

lemma inv_jet (r : rig) (k : ok) :
    CJ l.scale (l.site.way.inv b) (l.site.way.map b i y) := by
  have h := center (bill r k).label
  unfold CJ Way.inv Label.pack
  simp only [← tx_sub]
  exact sj_tx (centered_id.apply 0) (sj_tx h.fst h.snd)

variable {P : Hy Pattern}

lemma phase_jet (r : rig) (p : Pattern.Canon l b P) (k : ok) :
    SJ β (l.scale.a ^ 2) (fun x => P.Φ x - l.site.way.phase b x)
      (l.site.way.map b i y) := by
  have m : Ev (pristine l.site b (l.site.way.map b i y)) := filter_all _ => ((¡k).clean ¡r.good).self_of_nhds
  exact (((p.edge _ (m.mono fun h => h.1.1)).outer
    (m.mono pristine.outer)).regular (k.mono Legal.aperture)).phase

lemma phase_cd (r : rig) (p : Pattern.Canon l b P) (k : ok) :
    Ev (ContDiffAt ℝ ∞ P.Φ (l.site.way.map b i y)) := by
  filter_upwards [(phase_jet r p k).sm, r.good, k] with j e g h
  simpa using e.add (g.phase_cd h.on.lanes)

/-! ## Launching on the front lane -/

section Radar
variable {s : Site} {i : UnitID} {x y : X} {r : Forward.Radar}

lemma Launch.smooth (g : s.way.Good) (k : Launch s b i x) (h : r.Pair) :
    ContDiffAt ℝ ∞ (r.κ s.way i) x := by
  obtain ⟨⟨m, _⟩, z, n, rfl⟩ := k.box
  refine h.front.cd.comp_contDiffAt _ (g.loc_cd m ?_)
  rw [Way.chart_time]
  have v : |z 0| ≤ 0.1 := (norm_le_pi_norm z 0).trans (n.trans (by norm_num [Way.L]))
  have e := g.stamp_err m (v.trans (by norm_num))
  linarith only [v, e, abs_sub_abs_le_abs_sub (s.way.zoomTime i (s.way.stamp i (z 0))) (z 0)]

lemma Launch.radar (g : s.way.Good) (h : r.Pair)
    (n : ‖y‖ ≤ L / 8) (k : Launch s b i (r.χ s.way i y)) :
    radius y ∈ Icc (0.005 * L) 1 ∧ ‖r.back y‖ ≤ 0.6 ∧
    r.κ s.way i ∘ r.χ s.way i =ᶠ[𝓝 y] id := by
  have z : radius y ≤ 1 := calc
    _ ≤ _ := rad_le _
    _ ≤ 2 * (L / 8) := mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num)
      ((norm_sp_le y).trans n) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num [Way.L]
  have m : ‖r.back y‖ ≤ 0.6 := by
    linarith only [h.back.near y, z, n.trans (show L / 8 ≤ 0.1 by norm_num [Way.L]),
      norm_sub_norm_le (r.back y) y]
  have e : ∀ᶠ w in 𝓝 y, s.way.loc i (r.χ s.way i w) = r.back w :=
    (h.back.cd.continuous.continuousAt.norm.eventually
      (gt_mem_nhds (m.trans_lt (by norm_num : (0.6:ℝ) < 2)))).mono fun w t =>
        g.loc_chart k.box.1.1 ((norm_le_pi_norm _ _).trans t.le)
  refine ⟨⟨?_, z⟩, m, e.mono (fun w f => (congrArg _ f).trans (h.right_inv w))⟩
  have q : 0.01 * L ≤ radius (r.back y) := e.self_of_nhds ▸ k.radial
  linarith only [q, (h.back.ratio y).2, L_pos]

end Radar

section Zoom
variable {r : Hy Forward.Radar} {h : Hy ℝ}

local notation "χ" => r.χ l.site.way i
local notation "κ" => r.κ l.site.way i

lemma launch_wave (g : rig) (c : Radar.Clear l b P i r)
    (n : Ev (‖y‖ ≤ L/8)) (m : Ev (Launch l.site b i (χ y))) (w : Hy ℝ) :
    CJ l.scale χ y ∧ Magnify β h 0 y 1
      (fun z => Real.cos (K * P.Φ (χ z) - K * κ (χ z) 0 + w)) := by
  have d := filter_all _ => Launch.radar ¡g.good ¡c.globe.tuning.pair ¡n ¡m
  have z : Ev (0.005 * L ≤ radius y ∧ radius y ≤ 1) := filter_all _ => (¡d).1
  have pow : rr K y ≐[Budget.base] 1 := by ugrow [rr_size l.scale y, l.scale.huge.one_lt, z, L_pos]
  constructor
  · obtain ⟨e, t, bk⟩ := c.globe.tuning.back.near y
    have bk' : SJ Budget.base 1 r.back y := by
      have j := (bk.sj (.refl _) pow.2).mono (show e * rr K y ≲[Budget.base] 1 by ugrow [pow, t])
      simpa only [sub_add_cancel] using j.add (.id (by ugrow [n]))
    have u := (g.fare (m.mono fun k => k.box.1.1)).chart (filter_all _ => (¡d).2.1)
    have v := u.comp_centered (f := r.back) (center (bk'.mono_budget (Budget.base_le _)))
    have v' := (center v).mono_budget l.level_le_sub
    unfold CJ Radar.χ
    simpa only [sub_sub_sub_cancel_right, Function.comp_def] using v'
  · let f : Hy (X → ℝ) := fun z =>
      Real.cos (K * (sign (incoming l.site b (χ y)) * radius z) + w)
    have t : Magnify β h 0 y 1 f := by
      unfold Magnify
      apply (JAt.const (c := f y) (.of_abs_le (.of_forall (by
        simp [f, Real.abs_cos_le_one])))).congr
      refine .of_forall (Eventually.of_forall fun v => ?_)
      simp [f, radius, zoom, sp_add]
    apply t.local_eq
    have far : Ev (FarY K y) := by
      unfold FarY
      ugrow [z, L_pos, l.scale.K_pos, l.scale.K_sub, l.scale.log_slim, l.scale.slim_le]
    have sh := c.sharp y ((n.mono (fun k => k.trans (by norm_num [Way.L]))).and far)
    filter_upwards [(sh.carrier (m.mono Launch.aperture)).1, d] with j e d
    filter_upwards [e, d.2.2] with x e k
    rw [Function.comp_apply] at e k
    rw [e, k]
    unfold f cone
    simp only [id_eq]
    congr 1; ring

end Zoom

open Turn

lemma shrink_pitch {h A : Hy ℝ} (p : Pitch l.scale h) (q : A ≲[l.scale.poly] 1) :
    ∃ h' : Hy ℝ, Rates l h' A ∧ h' ≲[β] h := by
  obtain ⟨h', j, n, z, m, _⟩ := p.tighter (d := K⁻¹) ⟨by ugrow [l.scale.K_sub], .refl _⟩
  exact ⟨_, ⟨n, j.large, z, q⟩, m⟩

variable (l b P) (D : Hy (UnitID → Forward.Radar)) (u : Hy (X → Ten ℝ))

/-- What we need of a solution in order to derive gap pairing
on the lanes. The box tests are an input; the last field
will be supplied using `Track.Runs.cross`. -/
structure Traveler : Prop where
  fair : l.Fair
  optics : Way.Rig l.site.way l.scale.K l.site.H
  canon : Pattern.Canon l b P
  radar : Radar.All l b P D
  sm : Sm u
  rim : Ev (∀ x : X, 0.130 < rad (sp x) → u x = 0)
  box {h A : Hy ℝ} {c : Hy (X → ℝ)} {i : Hy UnitID} :
    BoxTest l b D h A c i →
    silent l u c (fun x => (D i).κ l.site.way i x 0)
  lane {i : Hy UnitID} {j : Bool} {a : Hy X} (d : Drive l b i j a) :
    QuietOn l.scale u P.Φ (l.site.way.map b i '' d.stops.debut) →
    QuietOn l.scale u P.Φ (l.site.way.map b i '' d.stops.seat)

variable {l b P D u} (v : Traveler l b P D u)
variable {h A : Hy ℝ} {c : Hy (X → ℝ)}

include v in
lemma Traveler.launch (d : Drive l b i false a) :
    QuietOn l.scale u P.Φ (l.site.way.map b i '' d.stops.debut) := by
  intro h A c p poly m k z
  let F : Hy (X → ℝ) := fun x => K * (D i).κ l.site.way i x 0
  let G : Hy (X → ℝ) := fun x => K * P.Φ x
  have rad := v.radar.clear i (d.plan.mono (fun e => ⟨e.has, (e.aim.out e.good).1⟩))
  have launch : Ev (∀ x ∈ tsupport c, Launch l.site b i x) := by
    filter_upwards [m.supp, d.plan] with n e dn x hx
    obtain ⟨_, t, rfl⟩ := e hx
    exact dn.launch t
  have soft : Ev (∀ y, Legal l.site b i y →
      ContDiffAt ℝ ∞ P.Φ (l.site.way.map b i y)) :=
    ev_forall.mpr fun y => ev_imp.mpr (phase_cd d.rig v.canon)
  have recvr : Ev (Receiver univ univ id id F G c) := by
    filter_upwards [d.plan, m.sm, m.supp, k, rad.globe.tuning.pair, launch, soft]
      with n t sm supp k pair launch soft
    have q : Patch univ univ (id : X → X) id :=
      ⟨isOpen_univ, isOpen_univ, mapsTo_univ .., mapsTo_univ ..,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => contDiffAt_id, fun _ _ => contDiffAt_id⟩
    refine ⟨q, sm, k, subset_univ _, ?_, ?_⟩
    · intro y hy
      obtain ⟨_, e, rfl⟩ := supp hy
      exact contDiffAt_const.mul (soft _ (t.legal e.2))
    · intro x _ hx
      exact contDiffAt_const.mul ((contDiff_apply ..).comp_contDiffAt x
        ((launch x hx).smooth t.good pair))
  apply Turn.tune recvr (v.sm.mono ContDiff.continuous) (.of_forall (fun _ _ _ => rfl))
  intro w z
  obtain ⟨h', r, s⟩ := shrink_pitch p poly
  apply v.box (h := h') (A := A) (i := i) _ z
  have e : Ev (∀ x ∈ tsupport (mix univ id F G c w), Launch l.site b i x) :=
    filter_all _ => fun x hx => (¡launch) x ((¡recvr).mix_supp w hx).2
  refine ⟨⟨r, recvr.mono (fun q => q.mix_cd w), recvr.mono (fun q => q.mix_compact w),
    e.mono (fun k x hx => (k x hx).time)⟩,
    e.mono (fun k x hx => (k x hx).box), ?_⟩
  intro y hy
  obtain ⟨j, g⟩ := launch_wave (h := h') d.rig rad (hy.mono And.left)
    (filter_all _ => (¡e) _ (¡hy).2) w
  have n := j.map p.small p.ne (m.jet _)
  have z := (n.shrink p.ne p.ne s (show 0 ≲[β] h by ugrow [])).mul g
  simp only [mul_one] at z
  simp only [mix, indicator_univ, Turn.jac, jacmat_id, Matrix.det_one, abs_one, one_mul]
  exact z

include v in
lemma Traveler.seats (d : Drive l b i j a) :
    QuietOn l.scale u P.Φ (l.site.way.map b i '' d.stops.seat) := by
  apply v.lane d
  cases j
  · exact v.launch d
  · intro h A c _ _ m _
    apply vacuous
    filter_upwards [d.plan, v.rim, m.supp] with n p r e x hx
    obtain ⟨_, k, rfl⟩ := e hx
    exact r _ (p.rear k)

/-! ## Testing and choosing the anchor -/

def fence (x : X) := Real.smoothTransition (66 - 500 * radius x)

lemma fence_one {x : X} (h : radius x ≤ 0.130) : fence x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

lemma fence_supp : tsupport fence ⊆ {x | radius x ≤ 0.132} := by
  refine closure_minimal ?_ (isClosed_le continuous_radius continuous_const)
  intro x n
  show radius x ≤ _
  by_contra! e
  exact n (Real.smoothTransition.zero_of_nonpos (by linarith only [e]))

lemma fence_jet {c : Budget} (x : Hy X) : SJ c 1 fence x := by
  apply sj_transition
  · apply Ev.of_forall
    intro
    exact ((continuous_const.sub (continuous_const.mul continuous_radius)).continuousAt)
  intro n
  have e : Ev (0.13 ≤ radius x ∧ radius x ≤ 1) := by
    filter_upwards [n] with j n
    constructor <;> linarith only [n.1, n.2]
  have z := mag_radius (x := x) 1 (by ugrow [e]) (show 1 ≲[c] radius x by ugrow [e])
  fjgrow [z.sj (.refl _) (.refl _), e]

lemma fence_sm : Sm fence := by
  have t : Ev (∀ x : X, ContDiffAt ℝ ∞ fence x) :=
    ev_forall.mpr fun x => (fence_jet (c := Budget.base) x).sm
  exact t.mono contDiff_iff_contDiffAt.mpr

include v

lemma Traveler.aim (p : Pitch l.scale h) (poly : A ≲[l.scale.poly] 1)
    (m : Note l.scale {x | Aim l.site b i j x} h A c)
    (k : Ev (HasCompactSupport c)) : silent l u c P.Φ := by
  by_cases n : Ev (tsupport c).Nonempty
  swap
  · exact vacuous ((ev_not.mpr n).mono fun e x hx => (e ⟨x, hx⟩).elim)
  have e : Ev (∃ a, Aim l.site b i j a ∧ ∀ x ∈ tsupport c, x 0 ≤ a 0) := by
    filter_upwards [m.supp, k, n] with z s k n
    obtain ⟨a, t, u⟩ := k.exists_isMaxOn n (continuous_apply 0).continuousOn
    exact ⟨_, s t, fun _ hx => u hx⟩
  obtain ⟨a, e⟩ := ev_exists.mp e
  have age := v.fair.H_huge (e.mono fun r => r.1.has) _ (.const 2)
  have d : Drive l b i j a := ⟨v.optics, filter_all _ =>
    ⟨¡v.optics.good, (¡v.fair.regular).one_le_period, (¡age).le, (¡e).1⟩⟩
  refine v.seats d p poly ⟨m.sm, ?_, m.jet⟩ k
  filter_upwards [d.plan, m.supp, e] with z plan t e x hx
  exact plan.seats (t hx) (e.2 x hx)

/-- Given the crossing property and quiet at focus, all gap tests succeed. -/
theorem Traveler.quiet : Quiet l b P D u := by
  refine ⟨v.box, ?_⟩
  intro h A c i j t z
  let g : Hy (X → ℝ) := fun x => c x * fence x
  have p : Pitch l.scale h := ⟨by ugrow [t.rates.high], t.rates.low⟩
  have m : Note l.scale {x | Aim l.site b i j x} h A g := by
    apply Note.make (filter_all _ => (¡t.smooth).mul ¡fence_sm)
    · filter_upwards [t.early, t.zone] with n e u x hx
      have k := tsupport_mul_subset_left hx
      exact ⟨u x k, e x k, fence_supp (tsupport_mul_subset_right hx)⟩
    · intro x hx
      have w := t.jet x (hx.mono fun k => tsupport_mul_subset_left k)
      have r := w.mul (Magnify.of_sj (fence_jet x) p.small p.small)
      simp only [mul_one] at r
      exact r
  let f : Hy ((X → ℝ) → Ten ℝ) := fun q => ∫ x, (q x * Real.cos (K * P.Φ x + z)) • u x
  have q : ‖f g‖ ≺[l.scale.poly] 1 :=
    v.aim p t.rates.poly m (t.compact.mono fun k => k.mul_right) z
  have e : Ev (f c = f g) := by
    filter_upwards [v.rim] with n r
    unfold f g
    congr 1
    funext x
    rcases le_or_gt (radius x) 0.130 with h | h
    · rw [fence_one h, mul_one]
    · rw [r x h, smul_zero, smul_zero]
  show ‖f c‖ ≺[l.scale.poly] 1
  vgrow [e, q]

end Road
end

/-! ## Crossing hypotheses on the lanes -/

section

open Ultra WJ Stab.Laser Stab.Laser.Focus EAlg Gap.Road
open _root_.Set _root_.Filter Stab.Laser.Ray Turn
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Road

section Coordinates

variable (s : Site) (b : Bool)

def null (x : X) := House.outA b s.g x *ᵥ s.way.k b x

variable {s b} (g : s.way.Good)
include g

lemma null_eq {x : X} (h : x ∈ s.way.lanes b) :
    null s b x = ((s.way.met b x)⁻¹ 0 0)⁻¹ • s.way.nullVec b x := by
  have e : Reduced.decode (Reduced.encode (s.way.met b x)) = s.way.met b x :=
    Reduced.decode_encode_sliced (g.sliced b (le_trans (LT.lt.le (g.lanes_field b h)) (by norm_num)))
  change Reduced.psym (Reduced.encode (s.way.met b x)) *ᵥ _ = _
  rw [Reduced.psym_decode, e, inv_neg, Matrix.smul_mulVec, Way.nullVec, neg_smul, smul_neg]

lemma helm {i : UnitID} {y : X} (h : y ∈ lane s b i) :
    null s b (s.way.map b i y) =
      null s b (s.way.map b i y) 0 • pd 0 (s.way.map b i) y := by
  have m : s.way.map b i y ∈ s.way.lanes b := (pass h).on.lanes
  rw [null_eq g m, velocity g h, Way.velocity, Pi.smul_apply, smul_eq_mul, smul_smul,
    mul_inv_cancel_right₀ (g.null_ne m)]

end Coordinates

def rate (s : Site) (b : Bool) (i : UnitID) (y : X) : Square SymIx :=
  let x := s.way.map b i y;
  -((2 * null s b x 0)⁻¹ • hit (s.way.k b x) (drift s b x))

/-! ### Transposed half-transport -/

section

variable (s : Site) (b : Bool) (i : UnitID)

/-- Half-transport along vertical lines in lane coordinates, transposed. -/
def tow (r : ℝ) (y : X) : Square SymIx :=
  (s.halfU b i (Label.unpack y) (y 0) (r + y 0))ᵀ

lemma tow_init (y : X) : tow s b i 0 y = 1 := by
  simp [tow, Site.halfU, Micro.ampAlong_self]

lemma rate_identity (q : X → LC SymIx ℝ) (x k : X) :
    -((2 * ((q x).a *ᵥ k) 0)⁻¹ •
      hit k ((q x).b - divPrincipal _ (grad (fun z => (q z).a) x))) =
    LC.rate (q x).a (LC.divA q x) (q x).b k := by
  rw [LC.rate, ← smul_neg, map_sub, neg_sub, hit_eq, hit_eq, dotProduct_comm]
  rw [show divPrincipal SymIx (grad (fun z => (q z).a) x) = (fun j => LC.divA q x j • 1) from rfl]
  simp only [dotProduct, smul_smul, Finset.sum_smul]

lemma rate_eq (y : X) : rate s b i y = s.halfRate b (s.way.map b i y) :=
  rate_identity (House.outP b s.g s.T) _ _

variable {s b i}

/-- Verticals in our tube lie in the half-transport corridor. -/
lemma Plan.hall {j : Bool} {a y : X} {r : ℝ} (p : Plan s b i j a)
    (h : y ∈ box s b i j a ∧ 0 ≤ r ∧ slide r y ∈ box s b i j a) :
    ∀ u ∈ uIcc (y 0) (r + y 0), s.Corridor b i (Label.unpack y) u := by
  rw [uIcc_of_le (le_add_of_nonneg_left h.2.1)]
  intro u hu
  let z := slide (u - y 0) y
  have t : z 0 = u := by simp only [z, slide_time, sub_add_cancel]
  have l : Label.unpack z = Label.unpack y := by simp only [z, Label.unpack, slide_sp]
  have m : z ∈ box s b i j a := by
    have e := h.2.2.2.1; rw [slide_time] at e
    exact ⟨by rw [t]; exact h.1.1.trans hu.1,
      by rw [t]; exact hu.2.trans e, by simpa only [z, slide_sp] using h.1.2.2⟩
  rw [← t, ← l]
  have k := p.legal m
  refine ⟨k.pass, ?_, fun eq => lt_trans ?_ (k.sep eq)⟩
  · linarith only [k.age, p.age]
  · linarith only [Way.L_pos]

lemma open_hall (g : s.way.Good) : IsOpen {p : Label × ℝ | s.Corridor b i p.1 p.2} := by
  have c : Continuous (fun p : Label × ℝ => |s.way.zoomTime i p.2|) :=
    ((continuous_snd.sub continuous_const).div_const _).abs
  refine (g.pass_open b i).inter ((isOpen_lt (continuous_snd.sub continuous_const)
    continuous_const).inter ?_)
  by_cases h : b = i.origin
  · simp only [h, true_implies]; exact isOpen_lt continuous_const c
  · simp [h]; exact isOpen_univ

variable {y : X} {r : ℝ}

lemma soft_tow (g : s.way.Good)
    (h : ∀ u ∈ uIcc (y 0) (r + y 0), s.Corridor b i (Label.unpack y) u)
    (cd : ∀ l t v, (∀ u ∈ uIcc t v, s.Corridor b i l u) →
      ContDiffAt ℝ ∞ (fun p : Label × ℝ × ℝ => s.halfU b i p.1 p.2.1 p.2.2) (l, t, v)) :
    Soft (Function.uncurry (tow s b i)) (r, y) := by
  have l : ContDiff ℝ ∞ (fun z : ℝ × X => Label.unpack z.2) := Label.cd_unpack.comp contDiff_snd
  have t : ContDiff ℝ ∞ (fun z : ℝ × X => z.2 0) := (contDiff_apply ..).comp contDiff_snd
  have v := contDiff_fst.add t
  have e : ∀ᶠ z in 𝓝 (r, y), ∀ u ∈ uIcc (z.2 0) (z.1 + z.2 0), s.Corridor b i (Label.unpack z.2) u := by
    refine Evolution.eventually_uIcc t.continuous.continuousAt v.continuous.continuousAt fun u m => ?_
    apply ((l.continuous.continuousAt.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually
      (p := fun z => s.Corridor b i z.1 z.2)
    exact (open_hall g).eventually_mem (h u m)
  refine e.mono fun z m => ?_
  have k := cd _ _ _ m
  exact (k.comp z (l.prodMk (t.prodMk v)).contDiffAt).matrix_transpose

lemma step_tow (ode : HasDerivAt
    (fun t => s.halfU b i (Label.unpack y) t (r + y 0))
    (-(s.halfU b i (Label.unpack y) (y 0) (r + y 0) * s.halfRate b (s.way.map b i y))) (y 0)) :
    HasStep (tow s b i) r y ((rate s b i y)ᵀ * tow s b i r y) := by
  have h : HasDerivAt (fun t => r - t + y 0) (-1) r :=
    ((hasDerivAt_id' r).const_sub _).add_const _
  rw [rate_eq]
  unfold HasStep tow
  simp only [Label.unpack, slide_time, slide_sp, ← add_assoc, add_sub_cancel]
  simpa only [neg_smul, one_smul, neg_neg, Matrix.transpose_mul] using!
    (ode.scomp_of_eq r h (by simp)).matrix_transpose

end

variable {w : Theater} {b : Bool} {i : Hy UnitID}

local notation "β" => w.scale.sub
local notation "s" => w.site

theorem flow [Light.HalfAPI] {j : Bool} {a y : Hy X} {r : Hy ℝ} (on : w.Online)
    (d : Drive w.toLoc b i j a) (h : Ev ((r, y) ∈ d.tube.start)) :
    Ev (Soft (Function.uncurry (tow s b i)) (r, y)) ∧
    SJ β 1 (tow s b i r) y ∧
    Ev (HasStep (tow s b i) r y ((rate s b i y)ᵀ * tow s b i r y)) := by
  have m : Ev (∀ u ∈ uIcc (y 0) (r + y 0), w.site.Corridor b i (Label.unpack y) u) :=
    filter_all _ => (¡d.plan).hall ¡h
  refine ⟨?_, ?_, ?_⟩
  · exact filter_all _ => soft_tow ¡d.rig.good ¡m ((¡(Light.HalfAPI.cd on)) _ _)
  · have le : Ev (y 0 ≤ r + y 0) := h.mono fun g => le_add_of_nonneg_left g.2.1
    have n := (Light.HalfAPI.jet on le m).mono (show _ ≲[β] 1 from
      .of_le (.of_forall (Real.exp_pos _).le) (le.mono fun k =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr k))))
    have v : SJ β 1 (fun z => r + z 0 - (r + y 0)) y := by
      simp only [add_sub_add_left_eq_sub]; exact centered_id.apply 0
    have sj := n.comp_centered (f := fun z => (Label.unpack z, z 0, r + z 0))
      (unpack_jet.prodMk ((centered_id.apply 0).prodMk v))
    unfold tow
    fjgrow [sj]
  · exact filter_all _ => step_tow ((¡(Light.HalfAPI.ode on)) _ _ _ _ _ ¡m)

/-! ## Crossing -/

variable (w b i)
variable (P : Hy Pattern) (u : Hy (X → Ten ℝ))

def chord : Track SymIx where
  S := lane s b i
  χ := w.site.way.map b i
  κ := w.site.way.inv b
  p := pitch s i
  α := (w.site.way.ζ i)⁻¹
  k := w.site.way.k b
  a₀ := House.outA b w.site.g
  a := P.g
  b := drift s b
  H := tow s b i
  φ := P.Φ
  u := u

variable {w b i P u}
variable {D : Hy (UnitID → Forward.Radar)}
variable {f : Hy (X → Ten ℝ)} {B : Hy (X × ℝ → Ten ℝ)} {M : Hy ℝ}
variable {x y : Hy X}

local notation "C" => chord w b i P u
local notation "x₀" => w.site.way.map b i y

variable (c : Concert w b P D u f B M)
include c

lemma raw (m : Ev (pristine s b x)) : SJ β 1 (House.outA b w.site.g) x :=
  (c.ref.raw _ (m.mono fun h => h.1.1)).fst.mono_budget w.level_le_sub

lemma regular (k : Ev (Legal s b i y)) :
    Ev (Soft P.g x₀ ∧ Soft (drift s b) x₀ ∧ Soft (C).speed x₀) := by
  have m : Ev (∀ x, pristine s b x → ContDiffAt ℝ ∞ P.g x ∧
      ContDiffAt ℝ ∞ (drift s b) x ∧ ContDiffAt ℝ ∞ (House.outA b w.site.g) x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun h =>
      (c.cost h).sm.and ((c.drift_cost h).sm.and (raw c h).sm)
  filter_upwards [k, m, c.online.climate.rig.good] with n k m g
  unfold Soft
  rw [← eventually_and, ← eventually_and]
  filter_upwards [k.clean g, (g.lanes_open b).mem_nhds k.on.lanes] with z h l
  exact ⟨(m z h).1, (m z h).2.1,
    (contDiff_apply ℝ ℝ 0).contDiffAt.comp z ((m z h).2.2.matrix_mulVec (g.k_cd l))⟩

lemma point (k : Ev (Legal s b i y)) : (C).Point w.scale (w.scale.a ^ 2) M y := by
  have r := c.online.climate.rig
  have h : Ev (y ∈ lane s b i) := k.mono Legal.pass
  have l : Ev (∀ᶠ z in 𝓝 x₀, pristine s b z) := filter_all _ => (¡k).clean ¡r.good
  have m := l.mono fun h => h.self_of_nhds
  have t := bill r k
  have d := chart_jet r k
  refine ⟨d, inv_jet r k, ?_, regular c k, (c.sm m.left.left).right, c.cost m,
    (c.outer m).a, c.drift_cost m, ?_, ?_, ?_, (c.bound _ m.left).1, c.wave l⟩
  · filter_upwards [r.good, h] with n g h
    filter_upwards [(lane_open g).mem_nhds h] with z hz
    exact ⟨direction g hz, helm g hz⟩
  · have eq : Ev ((C).speed x₀ = ((w.site.way.met b x₀)⁻¹ 0 0)⁻¹ * w.site.way.nullVec b x₀ 0) :=
      filter_all _ => congrFun (null_eq ¡r.good (¡k).on.lanes) 0
    change 1 ≲[β] (C).speed x₀
    ugrow [eq, (r.met_field m.left.left b).lapse.1.mono w.level_le_sub,
      (r.met_field m.left.left b).lapse.2.mono w.level_le_sub, t.null_order]
  · change SJ β 1 (fun x => (House.outA b w.site.g x *ᵥ w.site.way.k b x) 0) x₀
    fjgrow [raw c m, t.k]
  · apply ((phase_jet r c.canon k).comp_centered d).congr
    filter_upwards [r.good, h] with n g h
    filter_upwards [(lane_open g).mem_nhds h] with z hz
    rw [linear_pitch g hz]
    rfl

variable [Light.HalfAPI]

lemma runs {j : Bool} {a : Hy X} (d : Drive w.toLoc b i j a) :
    (C).Runs d.tube (w.scale.a ^ 2) M := by
  have z : (w.site.way.ζ i)⁻¹ ≐[β] 1 := by
    have n := (d.rig.fare d.has).ζ
    ugrow [n.1.mono w.level_le_sub, n.2.mono w.level_le_sub]
  refine ⟨⟨?_, ?_⟩, c.poly, c.smooth, z, ?_, ?_, d.rig.good.mono patch, ?_,
    fun h => point c (d.legal h), flow c.online d,
    fun _ => .of_forall (tow_init ..)⟩
  · ugrow [w.scale.a_sub]
  · ugrow [w.scale.a_sub, w.scale.a_pow]
  · change ‖pitch s i‖ ≐[β] 1
    simp only [pitch, Pi.norm_single, Real.norm_eq_abs]
    ugrow [z]
  · exact .of_forall (by simp [chord, pitch])
  · exact ev_forall.mpr fun y => ev_imp.mpr fun h => (d.legal h).mono Legal.pass

theorem concert [Way.API] [Shard.PreAPI] [Boiler.PlateAPI]
    (sh : w.Shadow) : Quiet w.toLoc b P D u := by
  apply Traveler.quiet
  refine ⟨c.online.climate.toFair, c.online.climate.rig, c.canon, c.radar, c.smooth, c.rim,
    fun t => c.box sh t, ?_⟩
  intro i j a d
  exact (runs c d).cross d.stops

end Road

theorem assemble [ReferenceAPI] [Way.API] [Shard.PreAPI] [Boiler.PlateAPI]
    [Light.HalfAPI] : API where
  gap on sh canon radar plays :=
    concert ⟨plays, on, canon, radar, ReferenceAPI.bounds _ on _ _ canon⟩ sh

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Gap.assemble

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Gap
