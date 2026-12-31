module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Single
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Diamond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.GeoExit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldWidthAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.RepairWidthAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.ShapeA
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd

/-!
# Finishing workspaces

Combining geometry in the placed regions, passage repair and signals with
causal reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

section
open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Closed chamber repair on a workforce of workspaces

The repaired and auxiliary arrays are equal on the pre-side, working up
to time coordinate zero. Thus on the horizon they give the same null
picture. The past-shortness property is supplied in the auxiliary metric;
the workspace sees the repaired one.
-/

section
open Closed
variable [Run] [Chambers] [BaseStation] [Helpers] [BiGauge] [ECore] [Passage] [PassageOK]

lemma solver (reg : ∀ᶠ n in atTop, ∀ p, ContDiffAt ℝ 1 (Chambers.ge n) p ∧
    ∀ᶠ q in 𝓝 p, Sliced (Chambers.ge n q)) : SolverA := by
  have ho := Chambers.o_pos
  have I : Iic 0 ⊆ Iio Chambers.o := Iic_subset_Iio.mpr ho
  constructor
  filter_upwards [reg, PassageOK.graph.valid, PassageOK.smooth, PassageOK.repair.vac,
    PassageOK.smooth_repaired] with n rg v sm rep sr
  intro r hr hle w F s ready
  have b := v.basic.mono I
  have top {t} (ht : t ≤ 0) : t < (situation Passage.h n).topTime :=
    ht.trans_lt (half_pos ho)
  have dep {p} (hp : (Passage.h n).gap p ≤ 0) : (situation Passage.h n).depth p ≤ 0 := by
    rw [Repair.Setup.depth_eq]
    exact (min_le_left ..).trans hp
  have order : (r : ℕ∞ω) + 1 ≤ Run.seamOrder := by
    exact_mod_cast (show r+1 ≤ Run.seamOrder by unfold Run.seamOrder; omega)
  have g := v.null.mono I
  refine
    { toReadyA := ready
      hr := hr
      basic := b.of_le order
      null := g.transfer b (fun _ ht hg => rep.eq (top ht) (dep hg.le))
      graph := sm.mono I
      reg_rp := ?_
      null_ge := g
      reg_ge := fun _ _ => rg _
      brief := v.brief.mono I
      agrees := fun _ hp hg => rep.eq (top hp.1) (dep hg)
      smooth := ?_ }
  · intro p ht hg
    have hp := rep.vacuum (top ht) (b.inside ht hg).1.le (dep hg.le)
    exact ⟨hp.self_of_nhds.2.1.of_le (le_add_self.trans order), hp.mono fun _ h => h.1⟩
  · intro x hx hg hm
    have hp := ready.ann_sub (ready.ebox.mapsTo hx)
    exact ready.e_smooth hx (sr _ (top hp.1) hp.2.1 hg hm)
end

open scoped Assembly.Merger in
public theorem makeSolverA [Run] [BaseStation] [BaseOK] [Stride] [IField] [EField]
    [Closed.Helpers] [BiGauge] [ECore] [Closed.Passage] [Closed.PassageOK] [Merger.ETracks] :
    SolverA := by
  apply solver
  have order : (1 : ℕ∞ω) ≤ Merger.order Run.r := by
    exact_mod_cast (show 1 ≤ Merger.order Run.r by unfold Merger.order; omega)
  filter_upwards [Merger.ETracks.reg] with n h p
  exact ⟨(h.1.of_le order).contDiffAt, Eventually.of_forall h.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.makeSolverA

/-! ## Preparing for the causal reduction -/

open Workspace Lor Cau

section Common

variable {w : Workspace} {B H S : Set w.N} {F : Sky w.N}
variable {p : Emitter.Profile} {wind massive : Bool}
variable {k l : ℕ∞ω} {d : Data} {gi : V 4 → Mat 4 4}

lemma chips (hw : w.Good) (dom : p.D = disk)
    (facts : Emitter.Facts p w.ic w.g (B ∩ w.P) wind) :
    ∃ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
      ∀ i, w.Chip p (B ∩ w.P) wind i (a i) (γ i) := by
  choose a γ e tip sample using facts.emit
  exact ⟨a, γ, fun i => ⟨e i, (hw.tip_iff dom).mpr (tip i), sample i⟩⟩

variable [PathTheory] [LimitAPI]

lemma signal [Signals] (hw : w.Good) (pre : w.Pre B)
    (h : w.P ∩ frontier (B ∩ w.P) = H)
    (bc : w.Broadcast p.P p.x H)
    (dom : p.D = disk) {a γ}
    (chip : w.Chip p (B ∩ w.P) wind massive a γ) :
    w.g.Signal (B ∩ w.P) w.σ w.P H B a γ := by
  have sub : H ⊆ closure B ∩ w.P := by
    rw [← h]
    exact fun _ hx => ⟨closure_mono inter_subset_left hx.2.1, hx.1⟩
  exact bc.signal hw pre (pre.cauchy hw) sub dom chip.emitter ((hw.tip_iff dom).mp chip.tip)
    chip.samples

variable [GeoAPI] [ObserverAPI] [EdgeGeoAPI]

lemma phys (ready : w.Ready k d gi F) (hl : l ≤ k)
    (pre : w.Pre B) (h : w.P ∩ frontier (B ∩ w.P) = H)
    (star : S ⊆ H)
    (panels : w.g.Panels (B ∩ w.P) S)
    (almost : w.N.Null 3 (H \ S))
    (dom : p.D = disk)
    (facts : Emitter.Facts p w.ic w.g (B ∩ w.P) wind)
    (sm : ∀ x ∈ B ∩ w.P, w.Smooth x)
    (sms : ∀ x ∈ S, w.Smooth x) :
    Physical l w.g (B ∩ w.P) w.σ w.P H S where
  dev := pre.dev ready sm
  pastMax := ready.past _ (pre.open_M ready.toGood) (pre.past_M ready.toGood)
  vacuum := ready.vacuum.of_le hl
  strong := by
    rw [ready.same.stronglyCausal]
    exact ready.strong.mono (ready.PD.trans ready.DW)
  subset := inter_subset_right
  past := pre.pastSet_physical ready.toGood
  frontier_eq := h
  observers := by rw [← h]; exact pre.observerExit ready dom facts
  star := star
  panels := panels
  smooth := sms
  almost := almost

end Common

/-! ## The two kinds of workspace -/

section

variable [PathTheory] [LimitAPI] [GeoAPI] [ObserverAPI] [EdgeGeoAPI]
variable [Emitter.API] [ReductionAPI] [Signals]

public theorem makeFinishAPI : FinishAPI where
  finishC := by
    intro w d gi F B M H S p ready pre m h star panels almost domain emission broadcast sky
      crease visible
    subst M
    have hw := ready.toGood
    have real := hw.realizes pre domain ready.i_match
    have facts := emission.facts real
    have sm (x) (hx : x ∈ w.P) : w.Smooth x := ⟨w.P,hx,ready.vacuum.toRegular⟩
    have pe := phys ready le_rfl pre h star panels almost domain facts
      (fun x hx => sm x hx.2) (fun x hx => sm x (h.symm.subset (star hx)).1)
    have red {a : Bool → ℝ} {γ : Bool → ℝ → Tangent w.N}
        (chip : ∀ i, w.Chip p (B ∩ w.P) false i (a i) (γ i)) :=
      ReductionAPI.creased pe (fun i => (chip i).emitter)
        (fun i => signal hw pre h broadcast domain (chip i)) sky
        (pre.gh hw (pre.cauchy hw)) (pre.exhausts hw domain facts) crease visible
    obtain ⟨a,γ,chip⟩ := chips hw domain facts
    exact ⟨ready, pre, (red chip).1, real, ⟨a,γ,chip⟩, fun _ _ he => (red he).2⟩

public theorem makeFinishOne [SignAPI] [CylinderAPI] : FinishOne where
  win := by
    intro w r d gi ge rp G F s p sol domain emission chat
    have hw := sol.toGood
    have sign := sol.sign
    have pre := sign.pre
    have real := hw.realizes pre domain sol.i_match
    have facts := emission.facts real
    have cyl := sol.cyl
    have pe := phys sol.toReady le_self_add pre cyl.frontier_eq cyl.good cyl.panels cyl.almost
      domain facts sign.smooth_pre cyl.smooth
    have bc := sol.shape.broadcast chat
    have red {a : Bool → ℝ} {γ : Bool → ℝ → Tangent w.N}
        (chip : ∀ i, w.Chip p (w.preA G s ∩ w.P) true i (a i) (γ i)) :=
      ReductionAPI.closed sol.hr pe (fun i => (chip i).emitter)
        (fun i => signal hw pre cyl.frontier_eq bc domain (chip i)) cyl.closed
        (pre.gh hw (pre.cauchy hw)) (pre.exhausts hw domain facts)
        cyl.null cyl.ending cyl.image rfl
    obtain ⟨a,γ,chip⟩ := chips hw domain facts
    exact ⟨sol, pre, (red chip).1, real, ⟨a,γ,chip⟩, fun _ _ he => (red he).2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.World.makeFinishAPI SmoothBranching.World.makeFinishOne

/-! ## Launches in the closed case -/

public theorem makeWinA
    [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart]
    [SolverA] [OutdoorA] [FinishOne] [Closed.Chatters] [EmitterGO true] :
    WinA where
  success := by
    filter_upwards [SolverA.solver, OutdoorA.ready, Closed.Chatters.chatter,
      EmitterGO.engine (wind := true)] with n solve ready chat emission
    have hr : 2 ≤ Run.r := (by decide : 2 ≤ 100).trans Run.hr
    exact FinishOne.win (solve hr le_rfl ready) rfl emission chat

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.World.makeWinA

end

/-! ## Width of smooth passage in the upper strip (Am2.2)

At sharp fold feet: on pre, already smooth; otherwise use the slope
square bound in the upper strip to see that such feet are all in the
smooth region supplied by the repair. Thus lifting gives smooth germs.

For chronological accessibility (Am2.3) we first enter timelike
at E, using the repair's power width there and trading powers for
constants from local charts over the compact fold sphere. Then run
up the narrow upper strip along rulings, all smooth, and push up.
-/

open Lor Workspace Set Filter
open scoped Topology

namespace SmoothWidth
open Cone.Extensions

/-- Choose the width for a power loss and an angle-square loss.
`D`, `d` are distances from the exceptional angle at target, foot.
`a` is angular displacement; `y` optical height at target,
`x` gap at foot in E coordinates. -/
lemma pick (m : ℕ) {c C K ε : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hK : 0 < K) (hε : 0 < ε) :
    let n := m + 2
    ∃ b : ℝ, 0 < b ∧
      ∀ D : ℝ, 0 ≤ D → D ≤ 2 → b * D ^ n ≤ ε ∧
        ∀ d a x y : ℝ, y < b * D ^ n → D ≤ a + d →
          a ^ 2 ≤ C * y → x ≤ K * y → 0 < d ∧ x < c * d ^ m := by
  let p := min ε (min (c / K) C⁻¹)
  let n := m + 2
  have hp : 0 < p := by unfold p; positivity
  refine ⟨p / 2 ^ n, by positivity, fun D hD hu => ?_⟩
  rw [show p / 2 ^ n * D ^ n = p * (D / 2) ^ n by rw [div_pow]; ring]
  have hdl : 0 ≤ D / 2 := by positivity
  have hdu : D / 2 ≤ 1 := by linarith
  have small (i : ℕ) (hi : i ≤ n) {r} (hr : p ≤ r) :
      p * (D / 2) ^ n ≤ r * (D / 2) ^ i :=
    mul_le_mul hr (pow_le_pow_of_le_one hdl hdu hi) (by positivity) (hp.le.trans hr)
  obtain ⟨pe, pk, pc⟩ : p ≤ ε ∧ p ≤ c / K ∧ p ≤ C⁻¹ := by
    rw [← le_min_iff, ← le_min_iff]
  refine ⟨by simpa using small 0 (Nat.zero_le _) pe, ?_⟩
  intro d a x y hy htri ha hx
  have hd : D / 2 < d := by
    have h1 := hy.trans_le (small 2 (by unfold n; omega) pc)
    have h2 := ha.trans_lt ((lt_inv_mul_iff₀ hC).mp h1)
    linarith only [htri, lt_of_pow_lt_pow_left₀ 2 hdl h2]
  refine ⟨hdl.trans_lt hd, ?_⟩
  have h1 := hy.trans_le (small m (by unfold n; omega) pk)
  rw [div_mul_eq_mul_div] at h1
  exact (hx.trans_lt ((lt_div_iff₀' hK).mp h1)).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdl hd.le _) hc.le)

lemma diameter {a b : V 3} (ha : rad a = 1) (hb : rad b = 1) : dist a b ≤ 2 :=
  (dist_le_norm_add_norm ..).trans (by linarith only [norm_le_rad a, norm_le_rad b, ha, hb])

variable {w : Workspace} {r : ℕ} {gi ge rp : V 4 → Mat 4 4}
variable {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N}
variable {d : Data} (sol : w.SolvedA r d gi ge rp G F s)

/-- Available physical region for accessing the strip. -/
def room (w : Workspace) (G : Graph.Horizon) (s : Strip w.N) : Set w.N :=
  {x ∈ w.P | w.Smooth x ∧ (x ∈ w.hzA G s → x ∈ (w.cylinder G s).good)}

def access (w : Workspace) (G : Graph.Horizon) (s : Strip w.N) : Set w.N :=
  w.g.future (room w G s) (w.cylinder G s).good

/-! ### Getting to fold feet (E region) -/

include sol

lemma mark {x} (he : x ∈ w.E) (hu : x ∈ w.Upper) (small : |s.u x| < s.ε) :
    G.mark (w.ec x) = (s.L x).val := by
  have t : w.ec x 0 = 0 := (sol.upper_iff he).mp hu
  rw [Graph.Horizon.mark, t, sol.basic.label_zero self_mem_Iic (rad_angle _),
    sol.shape.label he hu small]

lemma good {x} (he : x ∈ w.E) (hz : G.gap (w.ec x) = 0) (hne : G.mark (w.ec x) ≠ G.star) :
    x ∈ (w.cylinder G s).good := by
  let p := w.ec x
  have ht := sol.t_nonpos he
  let θ : sph 2 := ⟨G.mark p, rad_eq_one.mp (sol.basic.rad_mark ht)⟩
  refine ⟨(w.t x, θ), ⟨ht.trans_lt zero_lt_one,
    fun h => hne ((congrArg Subtype.val h).trans (w.cylinder_star G s sol.basic.rad_star))⟩, ?_⟩
  rcases ht.lt_or_eq with ht' | ht'
  · rw [cylinder_e_neg _ _ _ ht']
    exact (congrArg w.ec.symm (sol.basic.cyl_mark ht hz)).trans
      (w.ec.left_inv (sol.ebox.source he))
  rw [ht', cylinder_e_upper _ _ _ le_rfl]
  have hu := (sol.upper_iff he).mpr ht'
  have zero := (sol.strip.u_zero ⟨he, hu⟩).mpr hz
  have small : |s.u x| < s.ε := zero.symm ▸ ((abs_zero (α := ℝ)).trans_lt sol.strip.pos)
  have label : θ = s.L x := Subtype.ext (mark sol he hu small)
  have eq := sol.strip.F_coord hu small
  have t : s.T x = 0 :=
    (sol.strip.bottom _ (sol.strip.coord_mem hu small)).mp (eq.symm ▸ he)
  rw [Strip.coord, zero, t, ← label] at eq
  exact eq

omit sol in
lemma boost {c : Cone 4} (h : c.Good) (l : V 4 →L[ℝ] ℝ)
    (hl : ∀ u, c.causal u → 0 ≤ l u) {e} (he : l e = 1) :
    ∃ v, c.time v ∧ 1 < l v := by
  obtain ⟨u, hu⟩ := h.exists_time
  have ev : ∀ᶠ t : ℝ in 𝓝 0, c.time (u + (2*t) • e) :=
    (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)).continuousAt
      (h.isOpen_time.mem_nhds (by simpa using hu))
  obtain ⟨t, ht, hu'⟩ := (eventually_mem_nhdsWithin.and
    (ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < t at ht
  refine ⟨_, h.time_smul (inv_pos.mpr ht) hu', ?_⟩
  rw [map_smul, map_add, map_smul, he, smul_eq_mul, smul_eq_mul, lt_inv_mul_iff₀ ht]
  linarith [hl u (h.causal_of_time hu)]

/-- Local conditions for drawing a straight line in the chart,
using a boosted velocity to gain gap at rate at least one. -/
structure Course (w : Workspace) (G : Graph.Horizon) (v p : V 4) : Prop where
  chart : p ∈ w.ec.target
  phys : w.ec.symm p ∈ w.P
  ring : 0 ≤ w.ring (w.ec.symm p)
  causal : (w.g.inChart w.ec).causal p v
  diff : DifferentiableAt ℝ G.gap p
  gain : 1 ≤ fderiv ℝ G.gap p v

lemma course {a : V 4} (ht : a 0 ≤ 0) (hz : G.gap a = 0) :
    ∃ v, ∀ᶠ p in 𝓝 a, Course w G v p := by
  have sp := sol.basic.reg.sp_ne ht hz
  have cd := (sol.basic.reg.cd_gap_zero ht hz).of_le le_add_self
  obtain ⟨ann, phys⟩ := sol.e_full (sol.basic.mem_chamber ht hz) hz.le
  have ee := sol.ebox.mapsTo_symm ann
  have tg := sol.ebox.target ann
  have ring : 0 < w.ring (w.ec.symm a) := by
    refine (sol.ring_of_E ee).lt_of_ne ?_
    rw [Ne, eq_comm, sol.ring_e ee, w.ec.right_inv tg]
    exact (sol.basic.inside ht hz).1.ne'
  have contRing := (sol.ring_cut.continuousOn.continuousAt
    (mem_of_superset (sol.regular.isOpen.mem_nhds phys) (sol.PD.trans sol.DW))).comp
      (w.ec.symm.continuousAt tg)
  have reg := sol.regular.inChartOn (sol.ebox.chart.of_le (by decide))
  have nh := reg.isOpen.mem_nhds (x := a) ⟨tg, phys⟩
  obtain ⟨v, hv, gain⟩ := boost (reg.good a ⟨tg, phys⟩) _
    (by rw [sol.e_match ann]; exact fun _ h => sol.null.outflow ht hz h)
    (RadGraph.fderiv_gap_ray sp (cd.differentiableAt one_ne_zero))
  refine ⟨v, ?_⟩
  have gv := (cd.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := v))
  filter_upwards [nh, (reg.continuousOn.continuousAt nh).tendsto.eventually_time_const hv,
    contRing (Ici_mem_nhds ring), cd.eventually (by decide), gv (Ici_mem_nhds gain)]
    with p hp time hr diff gain
  exact ⟨hp.1, hp.2, hr, (reg.good p hp).causal_of_time time, diff.differentiableAt one_ne_zero, gain⟩

open scoped ContDiff Matrix.Norms.Elementwise

variable [PathTheory] [SignAPI]

/-- Enter from the horizon. Given the local conditions and width to
cover the course from gap zero in the smooth region, go back to a
horizon point still off the star. -/
lemma enter {x} (he : x ∈ w.E) (hg : 0 ≤ G.gap (w.ec x)) {v}
    (site : ∀ t ∈ Icc (-G.gap (w.ec x)) 0, Course w G v (w.ec x + t • v))
    (width : ∀ t ∈ Icc (-G.gap (w.ec x)) 0, let p := w.ec x + t • v
      p 0 ≤ 0 → 0 ≤ G.gap p → G.gap p ≤ G.gap (w.ec x) →
        G.mark p ≠ G.star ∧ ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ rp q) :
    x ∈ access w G s := by
  let b := -G.gap (w.ec x)
  let I := Icc b 0
  let p (t : ℝ) := w.ec x + t • v
  let y (t : ℝ) := w.ec.symm (p t)
  have le : b ≤ 0 := neg_nonpos.mpr hg
  have start : b ∈ I := left_mem_Icc.mpr le
  have last : 0 ∈ I := right_mem_Icc.mpr le
  have p0 : p 0 = w.ec x := by simp [p]
  have y0 : y 0 = x := by unfold y; rw [p0, w.ec.left_inv (sol.ebox.source he)]
  have der t : HasDerivAt p v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (w.ec x)

  change ∀ t ∈ I, Course w G v (p t) at site
  have causal {U t} (ht : t ∈ I) (sub : MapsTo y (Icc t 0) U) : w.g.Causal U (y t) x := by
    rw [← y0]
    have inc : Icc t 0 ⊆ I := Icc_subset_Icc ht.1 le_rfl
    refine Causal.of_inChart (S := w.ec.target ∩ w.ec.symm ⁻¹' U) ?_
      (sol.ebox.chart.of_le (by decide)) inter_subset_left (fun _ h => h.2)
    refine Causal.of_deriv ht.2 (fun t _ => (der t).differentiableAt)
      (fun _ h => ⟨(site _ (inc h)).chart, sub h⟩) ?_
    intro r hr
    rw [(der r).deriv]
    exact (site r (inc hr)).causal

  let f t := G.gap (p t)
  have top : f 0 = G.gap (w.ec x) := congrArg G.gap p0
  have deriv t (ht : t ∈ I) : HasDerivAt f (fderiv ℝ G.gap (p t) v) t :=
    (site t ht).diff.hasFDerivAt.comp_hasDerivAt t (der t)
  have diff : DifferentiableOn ℝ f I :=
    fun t ht => (deriv t ht).differentiableAt.differentiableWithinAt
  have step := (convex_Icc ..).mul_sub_le_image_sub_of_le_deriv diff.continuousOn
    (diff.mono interior_subset) fun t ht =>
      (site _ (interior_subset ht)).gain.trans_eq (deriv _ (interior_subset ht)).deriv.symm
  have mono : MonotoneOn f I := fun _ hs _ ht h => by linarith only [h, step _ hs _ ht h]
  have low : f b ≤ 0 := by
    linarith only [step _ start _ last le, top, show b = -G.gap (w.ec x) from rfl]
  obtain ⟨τ, hτ, eq⟩ := intermediate_value_Icc le diff.continuousOn
    (show 0 ∈ Icc (f b) (f 0) from ⟨low, top.symm ▸ hg⟩)

  have run t (ht : t ∈ Icc τ 0) : y t ∈ room w G s ∧
      (f t = 0 → y t ∈ (w.cylinder G s).good) := by
    have mem : t ∈ I := ⟨hτ.1.trans ht.1, ht.2⟩
    have whereAt := site t mem
    have caus := causal mem (U := w.P) fun _ hr => (site _ ⟨mem.1.trans hr.1, hr.2⟩).phys
    rw [sol.same.causal_rel] at caus
    have e := sol.past_E (caus.mono (sol.PD.trans sol.DW)) he whereAt.ring
    have coord : w.ec (y t) = p t := w.ec.right_inv whereAt.chart
    have nonpos : p t 0 ≤ 0 := coord ▸ sol.t_nonpos e
    obtain ⟨ne, sm⟩ := width t mem nonpos (eq ▸ mono hτ mem ht.1) (top ▸ mono mem last ht.2)
    have ok := fun hz => good sol e hz (coord.symm ▸ ne)
    exact ⟨⟨whereAt.phys, sol.e_smooth e (coord.symm ▸ sm),
      fun h => ok ((sol.sign.hz_e e).mp h)⟩, fun h => ok (coord.symm ▸ h)⟩
  exact ⟨_, (run τ (left_mem_Icc.mpr hτ.2)).2 eq, causal hτ fun t ht => (run t ht).1⟩

lemma fold_width (width : RadWidth G rp) :
    ∃ (k : ℕ) (b : ℝ), 0 < b ∧ ∀ x ∈ w.E ∩ w.Upper, 0 ≤ G.gap (w.ec x) →
      G.gap (w.ec x) < b * dist (G.mark (w.ec x)) G.star ^ k → x ∈ access w G s := by
  obtain ⟨m, c, hc, width⟩ := width
  let P (b : ℝ) (x : w.N) :=
    x ∈ w.E → 0 ≤ G.gap (w.ec x) →
      G.gap (w.ec x) < b * dist (G.mark (w.ec x)) G.star ^ (m+2) → x ∈ access w G s
  suffices ev : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ x ∈ {x ∈ w.E | w.t x ∈ ({0} : Set ℝ)}, P b x by
    obtain ⟨b, hb, hp⟩ := (eventually_mem_nhdsWithin.and
      (ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
    exact ⟨m+2, b, hb, fun x hx => hp x ⟨hx.1, (sol.upper_iff hx.1).mp hx.2⟩ hx.1⟩
  apply (sol.ebox.isCompact isCompact_singleton).eventually_forall_of_forall_eventually
  rintro x ⟨he, -⟩
  let a := w.ec x
  have ht : a 0 ≤ 0 := sol.t_nonpos he
  have hr : 0 < rad (sp a) :=
    rim_pos.trans_le (sol.ann_sub (sol.ebox.mapsTo he)).2.1
  have ns : sp a ≠ 0 := by rintro e; simp [e] at hr
  have ec : ContinuousAt (fun z : ℝ × w.N => w.ec z.2) (0, x) :=
    (w.ec.continuousAt (sol.ebox.source he)).comp continuousAt_snd
  have gap := (sol.basic.reg.cd_gap ht ns).continuousAt.comp_of_eq ec rfl
  have cd := (sol.basic.cd_mark ht ns).of_le le_add_self
  rcases lt_or_ge (G.gap a) 0 with hz | hz
  · filter_upwards [gap (Iio_mem_nhds hz)] with z neg _ span using (not_lt.mpr span neg).elim
  rcases hz.lt_or_eq with hz | hz
  · have ev := (continuousAt_fst.mul
      (((cd.continuousAt.comp_of_eq ec rfl).dist (continuousAt_const (y := G.star))).pow (m+2))).eventually_lt
      gap ((zero_mul _).trans_lt hz)
    filter_upwards [ev] with z no _ _ bound using (no.asymm bound).elim

  -- Work locally around this fold contact, then compactness as above.
  obtain ⟨v, site⟩ := course sol ht hz.symm
  obtain ⟨L, A, hA, lip⟩ := cd.exists_lipschitzOnWith
  have line : Tendsto (fun z : V 4 × ℝ => z.1 + z.2 • v) (𝓝 (a, 0)) (𝓝 a) := by
    have c : Continuous (fun z : V 4 × ℝ => z.1 + z.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    simpa using c.tendsto (a, 0)
  obtain ⟨U, hU, I, hI, box⟩ := mem_nhds_prod_iff.mp (line (inter_mem site hA))
  obtain ⟨l, u, hl, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  have hp : 0 < 2 * L * ‖v‖ + 1 := by positivity
  obtain ⟨b, hb, budget⟩ := pick m hc hp zero_lt_one (neg_pos.mpr hl.1)
  filter_upwards [ec hU, ec hA, continuousAt_fst (Iic_mem_nhds hb)] with z mem inA bb e span small
  have unit := sol.basic.rad_mark (sol.t_nonpos e)
  obtain ⟨short, pay⟩ := budget _ dist_nonneg (diameter unit sol.basic.rad_star)
  have size := small.trans_le (mul_le_mul_of_nonneg_right bb (by positivity))
  have path t (ht : t ∈ Icc (-G.gap (w.ec z.2)) 0) :=
    box (a := (w.ec z.2, t)) ⟨mem, sub
      ⟨by linarith only [size.trans_le short, ht.1], ht.2.trans_lt hl.2⟩⟩
  apply enter sol e span (fun t ht => (path t ht).1)
  intro t ht p pt p0 p1

  -- Mark changes at most linearly on this segment (feed the weaker
  -- square-cost form to the same budget as for the strip).
  have cost : dist (G.mark (w.ec z.2)) (G.mark p) ^ 2 ≤
      (2 * L * ‖v‖ + 1) * G.gap (w.ec z.2) := by
    rw [sq]
    refine (mul_le_mul (diameter unit (sol.basic.rad_mark pt))
      (lip.dist_le_mul _ inA _ (path t ht).2) dist_nonneg (by norm_num)).trans ?_
    have eq : dist (w.ec z.2) p = -t * ‖v‖ := by
      simp [p, norm_smul, abs_of_nonpos ht.2]
    rw [eq, ← mul_assoc, mul_comm (-t), ← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (by linarith only [ht.1])
      (neg_nonneg.mpr ht.2) hp.le
  obtain ⟨far, ok⟩ := pay _ _ _ _ size (dist_triangle _ _ _) cost (p1.trans_eq (one_mul _).symm)
  exact ⟨dist_pos.mp far, width _ pt p0 ok⟩

/-! ### The upper strip -/

lemma strip (rad : RadWidth G rp) :
    ∃ (b : ℝ) (n : ℕ), 0 < b ∧ 0 < n ∧
      (∀ θ : sph 2, b * dist θ.val (w.cylinder G s).star.val ^ n ≤ s.ε) ∧
      ∀ y ∈ w.P ∩ w.Upper,
        s.u y < b * dist (s.L y).val (w.cylinder G s).star.val ^ n →
        w.Smooth y ∧ (y ∈ w.E → 0 ≤ s.u y → y ∈ access w G s) := by
  obtain ⟨m, c, hc, enter⟩ := fold_width sol rad
  obtain ⟨C, hC, cost⟩ := sol.shape.cost_core
  obtain ⟨K, hK, cmp⟩ := sol.strip.comparable
  have eps := sol.strip.pos
  have half : s.ε / 2 < s.ε := half_lt_self eps
  have sphere (θ ψ : sph 2) := diameter (rad_eq_one.mpr θ.property) (rad_eq_one.mpr ψ.property)
  obtain ⟨b, hb, h⟩ := pick m hc hC hK (half_pos eps)
  refine ⟨b, m + 2, hb, by omega,
    fun θ => (h _ dist_nonneg (sphere θ _)).1.trans half.le, ?_⟩
  intro y hy yu
  -- A post foot in E: angular distance to exceptional point controlled relative to target and small gap
  have foot (x) (xe : x ∈ w.E) (hu : 0 ≤ s.u x) (causU : w.h.Causal w.Upper x y) :
      x ∈ access w G s := by
    have hx := causU.left_mem
    have mono := sol.sign.u_mono causU
    obtain ⟨bd, transfer⟩ :=
      h _ dist_nonneg (sphere (s.L y) (w.cylinder G s).star)
    have yu' := yu.trans_le bd
    have angleCost := cost causU ((neg_nonpos.mpr (half_pos eps).le).trans hu) yu'.le
    have xstrip : |s.u x| < s.ε := by
      rw [abs_of_nonneg hu]
      exact mono.trans_lt (yu'.trans half)
    have gp : 0 ≤ G.gap (w.ec x) :=
      le_of_not_gt (mt (sol.strip.u_neg ⟨xe, hx⟩).mpr hu.not_gt)
    apply enter _ ⟨xe, hx⟩ gp
    rw [mark sol xe hx xstrip]
    have star := w.cylinder_star G s sol.basic.rad_star
    rw [star] at yu transfer
    rw [dist_comm] at angleCost
    refine (transfer _ _ _ _ yu (dist_triangle _ _ _) ?_ ?_).2
    · exact angleCost.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hu) hC.le)
    · rw [← inv_mul_le_iff₀ hK]
      obtain ⟨r, hr, eq⟩ := cmp x ⟨xe, hx⟩
      exact (mul_le_mul_of_nonneg_right hr.1 gp).trans (eq.symm.trans_le mono)

  refine ⟨?_, fun xe hu => foot y xe hu (.refl hy.2)⟩
  refine sol.lift hy ?_
  intro x xf caus
  have causW := caus.mono (sol.PD.trans sol.DW)
  have hx : x ∈ w.Upper := ⟨causW.left_mem, xf.ge⟩
  rcases sol.mem_e_union.mpr ⟨hx.1, sol.ring_of_upper hx, xf.le⟩ with xe | xl
  swap
  · exact sol.past_smooth xl.1
  rcases lt_or_ge (s.u x) 0 with hu | hu
  · exact sol.sign.smooth_pre ⟨(sol.sign.pre_upper hx).mpr hu, caus.left_mem⟩
  obtain ⟨_, _, path⟩ := foot x xe hu (sol.convex_upper.causal causW hx hy.2)
  exact path.right_mem.2.1

variable [CylinderAPI] [PushAPI]

lemma retained
    (rad : RadWidth G rp) {S : Set w.N}
    (pass : w.g.Passage ∞ (w.preA G s ∩ w.P) w.σ S (w.cylinder G s).good)
    (wide : ∀ K, IsPreconnected K → (K ∩ (w.cylinder G s).good).Nonempty → K ⊆ w.P →
      K ∩ (w.cylinder G s).image ⊆ (w.cylinder G s).good →
      (∀ x ∈ K, w.Smooth x) → K ⊆ S) :
    s.Width (w.cylinder G s) w.P (w.g.chronFuture S (w.preA G s ∩ w.P)) := by
  let M := w.preA G s ∩ w.P
  let T := w.g.chronFuture S M
  have reg := pass.vacuum.toRegular.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)
  have past {x} (h : x ∈ S ∩ closure M) : x ∈ T := by
    obtain ⟨y, hy⟩ := (reg.frequent_chron (reg.isOpen.mem_nhds h.1)).2.exists
    obtain ⟨_, hm, hc⟩ := ((mem_closure_iff_frequently.mp h.2).and_eventually
      (hy.eventually_right reg.toGoodOn reg.isOpen)).exists
    exact ⟨_, pass.past (hc.causal reg.toGoodOn) hm, hy⟩

  -- The access paths in fact lie in S and are causal there; push up.
  have arrive : access w G s ⊆ T := by
    rintro x ⟨z, hz, path, caus, sub, rfl, rfl⟩
    have roomK : path '' Icc 0 1 ⊆ room w G s := image_subset_iff.mpr sub
    have pathS := wide _ (isPreconnected_Icc.image path caus.continuousOn)
      ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one), hz⟩
      (fun _ h => (roomK h).1)
      (fun _ h => (roomK h.1).2.2 (sol.cyl.image.subset h.2).2)
      (fun _ h => (roomK h).2.1)
    obtain ⟨hs, cl, -⟩ := pass.frontier_eq.symm.subset hz
    obtain ⟨_, hm, hc⟩ := past ⟨hs, cl⟩
    exact ⟨_, hm, reg.pushUp.left hc ⟨path, caus, image_subset_iff.mp pathS, rfl, rfl⟩⟩

  let c := w.cylinder G s
  obtain ⟨b, n, hb, hn, bound, smooth⟩ := strip sol rad
  let B (θ : sph 2) := b * dist θ.val c.star.val ^ n
  have retain : ∀ p ∈ s.dom, p.1 < B p.2.2 → s.F p ∈ w.P → s.F p ∈ T := by
    rintro ⟨u, t, θ⟩ hp hw hP
    change u < B θ at hw
    rcases lt_or_ge u 0 with hu | hu
    · have neg := (sol.strip.u_F hp).trans_lt hu
      have hm : s.F (u, t, θ) ∈ M := ⟨(sol.sign.pre_upper (sol.strip.F_mem hp)).mpr neg, hP⟩
      exact past ⟨pass.subset hm, subset_closure hm⟩
    have ne : θ ≠ c.star := by
      intro e
      rw [e] at hw
      simp only [B, dist_self, zero_pow hn.ne', mul_zero] at hw
      exact hu.not_gt hw
    have phys := (sol.strip.phys _ hp).mp hP

    -- Follow the ruling from the fold.
    have dom {v} (hv : v ∈ Icc 0 t) : (u, v, θ) ∈ s.dom := ⟨hp.1, hv.1, hv.2.trans hp.2.2⟩
    have clear {v} (hv : v ∈ Icc 0 t) :
        s.F (u, v, θ) ∈ room w G s ∧ (v = 0 → s.F (u, v, θ) ∈ access w G s) := by
      have lt := hv.2.trans_lt phys
      have d := dom hv
      have p := (sol.strip.phys _ d).mpr lt
      have up := sol.strip.F_mem d
      have eq : s.u (s.F (u, v, θ)) = u := sol.strip.u_F d
      obtain ⟨sm, a⟩ := smooth _ ⟨p, up⟩ (by rw [eq, sol.strip.L_F d]; exact hw)
      refine ⟨⟨p, sm, fun hz => ?_⟩, fun h => a ((sol.strip.bottom _ d).mpr h) (eq.symm ▸ hu)⟩
      refine ⟨(v, θ), ⟨lt, ne⟩, ?_⟩
      rw [cylinder_e_upper _ _ _ hv.1, eq.symm.trans ((sol.sign.hz_upper up).mp hz)]
    obtain ⟨_, good, caus⟩ := (clear (left_mem_Icc.mpr hp.2.1)).2 rfl
    apply arrive
    refine ⟨_, good, caus.trans ?_⟩
    rw [sol.same.causal_rel]
    refine Causal.of_vel (p := fun v => s.F (u, v, θ)) hp.2.1 ?_ (fun _ hv => (clear hv).1)
      (fun _ hv => sol.strip.causal _ (dom hv))
    intro v hv
    have cd : CdAt line Strip.model 1 (fun t => (u, t, θ)) v :=
      cdAt_const.prodMk (reg_line.id.cdAt.prodMk cdAt_const)
    exact (sol.strip.cd _ (dom hv)).comp _ cd

  -- Through the last cut
  refine ⟨b, n, hb, hn, bound, fun p hp hw => ?_⟩
  by_cases inP : s.F p ∈ w.P
  · filter_upwards [(reg.isOpen_chronFuture reg.isOpen).mem_nhds (retain p hp hw inP)] with y hy _ using hy
  have up := sol.strip.F_mem hp
  have plus : 0 < w.fold (s.F p) := by
    by_contra! nonpos
    apply inP
    rcases sol.mem_e_union.mpr ⟨up.1, sol.ring_of_upper up, nonpos⟩ with he | hl
    · exact sol.e_phys ⟨he, sol.strip.mem_D_F hp⟩
    · exact sol.past_subset hl.1
  have later := eventually_nhdsWithin_iff.mp
    (sol.fold_cut.continuousOn _ up.1 (Ioi_mem_nhds plus))
  have tend := (sol.strip.cd_coord _ hp).continuousAt.tendsto
  rw [sol.strip.coord_F hp] at tend
  have hB : Continuous B :=
    continuous_const.mul ((continuous_subtype_val.dist continuous_const).pow n)
  have near : ∀ᶠ q in 𝓝 p, |q.1| < s.ε ∧ q.1 < B q.2.2 :=
    Eventually.and (continuousAt_fst.abs (Iio_mem_nhds hp.1))
      ((isOpen_lt continuous_fst (hB.comp continuous_snd.snd)).mem_nhds hw)
  filter_upwards [later, tend.eventually near] with y hy co yP
  have yW := sol.DW (sol.PD yP)
  have yu : y ∈ w.Upper := ⟨yW, le_of_lt (hy yW)⟩
  exact (sol.strip.F_coord yu co.1) ▸
    retain _ (sol.strip.coord_mem yu co.1) co.2 ((sol.strip.F_coord yu co.1).symm ▸ yP)

variable [LimitAPI] [ObserverAPI]

lemma clause {a γ} (rad : RadWidth G rp)
    (mg : w.g.MG (w.preA G s ∩ w.P) w.σ)
    (facts : CausalConclusionA r w.g (w.preA G s ∩ w.P) w.σ w.P w.h
      (w.preA G s) w.D F (w.cylinder G s) a γ) :
    WidthClause r w.g (w.preA G s ∩ w.P) w.σ w.P w.h
      (w.preA G s) w.D F (w.cylinder G s) a γ := by
  obtain ⟨_, cf, -⟩ := facts
  have ctx : w.g.ObserverCtx w.P (w.preA G s ∩ w.P) w.σ :=
    ⟨⟨fun x => mg.cd.of_le (by decide) x (mem_univ x), mg.spacelike⟩,
     sol.regular, mg.isOpen, mg.cauchy.subset, inter_subset_right⟩
  have sub : (w.cylinder G s).good ⊆ (w.cylinder G s).image := by
    rw [sol.cyl.image]
    exact sol.cyl.good
  obtain ⟨S, sp, pass, intersection, wide⟩ :=
    cf.full.smooth_wide mg.toVacuum mg.cauchy ctx sub
      cf.panels sol.cyl.smooth (sol.cyl.image.symm ▸ sol.cyl.almost)
  exact ⟨S, s, { cf with
    smooth := pass
    smaller := sp
    retained := intersection
    cross := fun _ _ h => h.mono pass.vacuum.isOpen sol.regular sp sub
  }, .intro sol, retained sol rad pass wide⟩

end SmoothWidth

public theorem makeWidthA
    [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart]
    [SignAPI] [CylinderAPI] [PathTheory] [PushAPI] [LimitAPI] [ObserverAPI]
    [RadWidthA] [WinA] : WidthA where
  success := by
    filter_upwards [RadWidthA.success, WinA.success] with n rad win
    exact fun a γ chip => SmoothWidth.clause win.sol rad win.mg (win.conclusion a γ chip)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.World.makeWidthA

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
