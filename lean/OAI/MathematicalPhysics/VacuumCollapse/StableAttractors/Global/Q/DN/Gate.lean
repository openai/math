module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarModel

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Twin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.TwinCauchy -- internal
import Mathlib.Analysis.Calculus.Deriv.Shift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Scale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ZoomFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.MidInverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- internal

/-!
# Gate data transfer

Extraction for perturbed metrics near an exterior gate.

* Local patch of solutions at positive y with frames synchronized
  (along the gate). Synchronization commutes with zoom.
* Quantitative control on full jets through order 570 **at** the gate in
  dyadic coordinates. Reference metric bounds follow directly
  from reference state bounds via local section. Horizontal
  frames: compare normal jets by parallel transport. Then all
  state slots via reconstruction in terms of frame and metric.
  Everywhere we compare *ambient* derivatives (radial extension
  in quaternions).

Public interface: `exists_gateLift` at end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

noncomputable section

-- begin internal

namespace Geom

open scoped Accelerate FastAdditive

open Set Filter Topology

/-! ## Solutions on an open patch and change of scale -/

/-- Height y of the gate level at u. -/
def height (g u : ℝ) := g / (-u)
/-- That level within an arbitrary plane patch. -/
def slice (g : ℝ) (s : Set Plane) := edge s (height g)

/-- A radial solution on an open plane patch at positive y. -/
structure Patch (s : Set Plane) (m : Space) (v : Field) : Prop where
  opn : IsOpen s
  pos : ∀ z ∈ s, 0 < z.2
  chart : Chart 580 m v s
  full : Full v s
  radial : Radial v

/-- Perturbed (left) and reference (right), synchronized horizontal gauge
on the section. -/
structure Sync (g : ℝ) (s : Set Plane) (m : Space) (v : Field)
    (m' : Space) (v' : Field) : Prop where
  left : Patch s m v
  right : Patch s m' v'
  eye : EqOn (horizontal v) (initial m (horizontal v')) (tube (slice g s))

section Patches

variable {s : Set Plane} {m m' : Space} {v v' : Field} {x : Shell} {g d D : ℝ}

theorem Patch.sol (h : Patch s m v) (k : ℕ) (hk : k ≤ 580) : Sol k v s :=
  ⟨(h.chart.lower (by exact_mod_cast hk)).reg, h.full⟩

theorem mkChart {k : ℕ} (hs : Region s) (hv : Sol k v s) (hm : Matches v m s)
    (hr : ∀ z ∈ base s, MetricAt k m z) : Chart k m v s :=
  ⟨hs, hv.smooth, point_sol hs hv hm, hr⟩

theorem chart_radial (c : Chart 580 m v s) : Chart 580 m (radial v) s :=
  ⟨c.region, c.reg.radial, fun x hx => by rw [radial_eq hx.2]; exact c.point x hx, c.metric⟩

theorem full_radial (c : Chart 580 m v s) (hf : Full v s) : Full (radial v) s :=
  fun x hx =>
    let b := c.lower (show (1 : ℕ∞) ≤ 580 by decide)
    (perfect_tangent (tangent_all c.region.1) (b.reg.radial _ hx) (b.reg _ hx)
      (fun _ hz => radial_eq hz.2) hx).mpr (hf _ hx)

abbrev zoomArea (D : ℝ) (s : Set Plane) := zoomPlane D ⁻¹' s
abbrev zoomM (D : ℝ) (m : Space) := pullMetric (zoom D) m

theorem base_zoom (hd : 0 < D) {z} (hz : z ∈ base (zoomArea D s)) :
    zoom D z ∈ base s := by
  change (ret _, uncY _) ∈ s
  rw [ret_zoom hd, uncY_zoom hd]
  exact hz

theorem Patch.scale (h : Patch s m v) (hd : 0 < D) :
    Patch (zoomArea D s) (zoomM D m) (rescale D v) := by
  have ho := h.opn.preimage (show Continuous (zoomPlane D) by unfold zoomPlane; fun_prop)
  have hu z (hz : z ∈ zoomArea D s) := neg_of_mul_neg_right
    (h.chart.region.2 (zoomPlane D z) hz).1 hd.le
  have hp z (hz : z ∈ zoomArea D s) : 0 < z.2 :=
    (div_pos_iff_of_pos_right hd).mp (h.pos _ hz)
  have hs : Region (zoomArea D s) :=
    ⟨by rw [ho.interior_eq]; exact subset_closure, fun z hz => ⟨hu z hz, (hp z hz).le⟩⟩
  have hv := h.sol 580 le_rfl
  have a : MapsTo (zoomPlane D) (zoomArea D s) s := fun _ hz => hz
  have v₁ := hv.rescale hd (by decide) a
  refine ⟨ho, hp, mkChart hs v₁ (h.chart.matchesRel.rescale hd hv a hu) ?_, v₁.2,
    rescale_radial D h.radial⟩
  exact fun z hz => (h.chart.metric _ (base_zoom hd hz)).pull
    ((zoom_slice_reg D z).lower le_top) (det_zoom_ne hd.ne' z)

theorem Here.celestial_zoom (p : Here x) (hd : 0 < D) (m) :
    celestial (zoomM D m) x = celestial m (zoomShell D x) := by
  rw [celestial, skyMetric, zoomM, pullMetric, ← Mat.pull_mm, p.rays_scale hd, ← proj_zoom hd]
  rfl

theorem eye_zoom (D v x) :
    horizontal (rescale D v) x = horizontal v (zoomShell D x) :=
  horiz_scale ..

theorem slice_zoom (hd : 0 < D) :
    x ∈ tube (slice g (zoomArea D s)) ↔ zoomShell D x ∈ tube (slice g s) := by
  have he : height g (D * x.1.1) = height g x.1.1 / D := by
    rw [height, height, neg_mul_eq_mul_neg, mul_comm D, div_mul_eq_div_div]
  have h : (zoomShell D x).1.2 = height g (zoomShell D x).1.1 ↔ x.1.2 = height g x.1.1 := by
    change x.1.2 / D = height g (D * x.1.1) ↔ _
    rw [he, div_left_inj' hd.ne']
  exact ⟨fun a => ⟨⟨a.1.1, h.mpr a.1.2⟩, a.2⟩, fun a => ⟨⟨a.1.1, h.mp a.1.2⟩, a.2⟩⟩

theorem Sync.scale (h : Sync g s m v m' v') (hd : 0 < D) :
    Sync g (zoomArea D s) (zoomM D m) (rescale D v) (zoomM D m') (rescale D v') where
  left := h.left.scale hd
  right := h.right.scale hd
  eye := by
    intro x hx
    have p := here (h.left.scale hd).chart.region (edge_sub hx)
    rw [eye_zoom, h.eye ((slice_zoom hd).mp hx), initial, initial, eye_zoom, p.celestial_zoom hd]

/-! ## Finding an open region around the gate -/

open Exterior

theorem at_gate (p : Here x) (hg : x.1 ∈ gateCurve g d) :
    project x ∈ gate g d :=
  ⟨by
     change x.1.1 * x.1.2 = -g
     rw [← hg.2, neg_mul, neg_neg],
    p.u.trans_le hg.1⟩

theorem at_height {z : Plane} (hn : z.1 < 0) (hg : z ∈ gateCurve g d) :
    z.2 = height g z.1 :=
  (eq_div_iff (neg_ne_zero.mpr hn.ne)).mpr ((mul_comm ..).trans hg.2)

theorem height_smooth (g : ℝ) {u : ℝ} (hu : u < 0) {n} : CAt n (height g) u :=
  contDiffAt_const.div contDiffAt_id.neg (neg_ne_zero.mpr hu.ne)

/-- Shrink s so its vertical fibers contain the gate level and are segments
(if nonempty). -/
theorem shrink (ho : IsOpen s) (hn : ∀ z ∈ s, z.1 < 0) (h : gateCurve g d ⊆ s) :
    ∃ a, IsOpen a ∧ gateCurve g d ⊆ a ∧ a ⊆ s ∧ Ruled a (height g) := by
  let a := {z : Plane | ∀ t ∈ uIcc (height g z.1) z.2, (z.1, t) ∈ s}
  have hs : a ⊆ s := fun z hz => hz z.2 right_mem_uIcc
  have neg z (hz : z ∈ a) := hn z (hs hz)
  refine ⟨a, ?_, ?_, hs, ⟨?_, ?_⟩⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let φ (p : Plane × ℝ) : Plane :=
      (p.1.1, AffineMap.lineMap (height g p.1.1) p.1.2 p.2)
    have iff (w) : w ∈ a ↔ ∀ t ∈ Icc 0 1, (w, t) ∈ φ ⁻¹' s := by
      simp only [a, mem_ofPred, ← segment_eq_uIcc, segment_eq_image_lineMap, forall_mem_image]
      rfl
    apply (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun v t => (v, t) ∈ φ ⁻¹' s) ?_).mono (fun w => (iff w).mpr)
    intro t ht
    have hc : ContinuousAt φ (z, t) := by
      have hgt : ContinuousAt (fun p : Plane × ℝ => height g p.1.1) (z, t) :=
        (height_smooth (n := 0) g (neg z hz)).continuousAt.comp
          (x := (z, t)) (f := fun p : Plane × ℝ => p.1.1) continuousAt_fst.fst
      unfold φ
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    exact hc (ho.mem_nhds ((iff z).mp hz t ht))
  · intro z hz t ht
    rw [← at_height (hn z (h hz)) hz, uIcc_self, mem_singleton_iff] at ht
    rw [ht]
    exact h hz
  · exact fun x hx => (height_smooth g (neg _ hx.1)).comp x contDiffAt_fst.fst
  · exact fun _ hx _ ht => ⟨fun r hr => hx.1 r (uIcc_subset_uIcc_left ht hr), hx.2⟩

variable {e : Exterior}

open scoped Quaternion

/-- Open neighborhood of the gate, on which we can extract a solution. -/
theorem find_patch (he : e.Model v) (hg : 0 < g) (hg' : g < e.width) (hd : d < e.width)
    (hm : ∀ z ∈ gate g d, ∀ᶠ y in 𝓝 z, Opt.DNAt 600 m y) :
    ∃ s, IsOpen s ∧ gateCurve g d ⊆ s ∧ s ⊆ e.shape ∧ Region s ∧
      (∀ z ∈ s, 0 < z.2) ∧ Ruled s (height g) ∧ Opt.DNOn 600 m s := by
  let a := {z : Plane | z.1 < -1 + e.width ∧ -z.1 * z.2 ∈ Ioo 0 e.width}
  have ao : IsOpen a :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_Ioo.preimage (continuous_fst.neg.mul continuous_snd))
  have gate_ok : gateCurve g d ⊆ a :=
    fun _ hz => ⟨hz.1.trans_lt (by linarith only [hd]), hz.2.symm ▸ ⟨hg, hg'⟩⟩
  have neg z (hz : z ∈ a) : z.1 < 0 := hz.1.trans (by linarith only [he.width_lt])

  let k := {q : ℍ[ℝ] | ‖q‖ = 1}
  have hk : IsCompact k := by
    simpa [Metric.sphere] using isCompact_sphere (0 : ℍ[ℝ]) 1
  let valid := {z : Plane | ∀ q ∈ k, Opt.DNAt 600 m (project (z, q))}
  have vgood : gateCurve g d ⊆ interior valid := by
    intro z hz
    refine mem_interior_iff_mem_nhds.mpr
      (hk.eventually_forall_of_forall_eventually
        (P := fun v q => Opt.DNAt 600 m (project (v, q))) ?_)
    intro q hq
    exact (project_reg (n := 1) _).continuousAt.eventually
      (hm _ (at_gate ⟨neg z (gate_ok hz), hq⟩ hz))
  obtain ⟨s, ho, hg, hs, hr⟩ := shrink (ao.inter isOpen_interior)
    (fun z hz => neg z hz.1) (subset_inter gate_ok vgood)
  have hn z (hz : z ∈ s) := neg z (hs hz).1
  have hp z (hz : z ∈ s) : 0 < z.2 :=
    pos_of_mul_pos_right (hs hz).1.2.1 (neg_nonneg.mpr (hn z hz).le)
  refine ⟨s, ho, hg, ?_, ⟨by rw [ho.interior_eq]; exact subset_closure,
    fun z hz => ⟨hn z hz, (hp z hz).le⟩⟩, hp, hr, ?_⟩
  · intro z hz
    have h := (hs hz).1
    exact .inl (.inr ⟨h.1.le, Ioo_subset_Icc_self h.2⟩)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := surjOn_project hn hz
    exact (show x.1 ∈ valid from interior_subset (hs hx.1).2) _ hx.2

/-- Extract, using model horizontal frame as preliminary frame on the slice. -/
theorem make_sync (he : e.Model v) (hg : 0 < g) (hg' : g < e.width) (hd : d < e.width)
    (hm : ∀ z ∈ gate g d, ∀ᶠ y in 𝓝 z, Opt.DNAt 600 m y) :
    ∃ w s, gateCurve g d ⊆ s ∧ s ⊆ e.shape ∧ Sync g s m w e.h v := by
  obtain ⟨s, ho, hg, hs, hr, hp, hu, hm⟩ := find_patch he hg hg' hd hm
  have hx : tube s ⊆ tube e.shape := fun _ hz => ⟨hs hz.1, hz.2⟩
  have hf : Full v s := fun _ hz => he.sol.perfect _ (hx hz)
  have c : Chart 4000 e.h v s :=
    mkChart (k := 4000) hr ⟨fun _ hz => he.sol.smooth _ (hx hz), hf⟩
      (fun _ hz => he.match_metric _ (hx hz))
      (fun _ hz => (he.dn _ (hs hz)).metric)
  have right : Patch s e.h v :=
    ⟨ho, hp, c.lower (by decide), hf, he.rad⟩
  have st : Setup 580 m s (height g) (horizontal v) := by
    refine ⟨⟨by decide, hr, dn_lower hm (by decide)⟩, hu, ?_, ?_, ?_⟩
    · exact fun _ hz => horiz_reg ((c.reg _ (edge_sub hz)).lower (by decide))
    · intro z hz; rw [horizontal, det_horiz]; exact (c.point _ (edge_sub hz)).pos
    · intro z hz
      have i := edge_sub hz
      have h := (face_axial ((c.reg z i).lower (by decide))
        (hf z i).out.toFaceAt).screen
      exact ⟨h.reg, h.eq⟩
  obtain ⟨w, wsol, cw, eye⟩ := st.extract ⟨_, pays hr st.dn (fun _ hz => hp _ hz.1)⟩
  have left : Patch s m (radial w) :=
    ⟨ho, hp, chart_radial cw, full_radial cw wsol.2, radial_radial _⟩
  refine ⟨_, s, hg, hs, left, right, fun z hz => ?_⟩
  rw [horizontal, radial_eq hz.2]
  exact eye hz

/-! ## Starting the comparison: exact germ relations -/

/-- Offset y from gate height by time t; independent of input y. Use
radial normalization to control full ambient jets. -/
def through (g : ℝ) (p : ℝ × Shell) : Shell :=
  rad ((p.2.1.1, p.1 + height g p.2.1.1), p.2.2)

def recoverTime (g : ℝ) (x : Shell) :=
  (x.1.2 - height g x.1.1, x)

variable {n : ℕ∞}

theorem through_zero (hx : x ∈ tube (slice g s)) : through g (0, x) = x := by
  dsimp only [through]
  rw [zero_add, ← hx.1.2, rad_eq hx.2]

theorem recover_zero (hx : x ∈ tube (slice g s)) : recoverTime g x = (0, x) := by
  rw [recoverTime, hx.1.2, sub_self]

theorem through_recover (g x) : through g (recoverTime g x) = rad x := by
  simp [through, recoverTime]

theorem Here.nonzero (p : Here x) : x.2 ≠ 0 := norm_ne_zero_iff.mp (p.unit.symm ▸ one_ne_zero)

theorem Here.through_reg (p : Here x) (g) : CAt n (through g) (0, x) :=
  (contDiffAt_rad (x := ((x.1.1, 0 + height g x.1.1), x.2)) p.nonzero).comp (0, x)
    (f := fun z => ((z.2.1.1, z.1 + height g z.2.1.1), z.2.2))
    ((contDiffAt_snd.fst.fst.prodMk (contDiffAt_fst.add
      ((height_smooth g p.neg).comp (0, x) contDiffAt_snd.fst.fst))).prodMk contDiffAt_snd.snd)

theorem Here.recover_reg (p : Here x) (g) : CAt n (recoverTime g) x :=
  (contDiffAt_fst.snd.sub
    ((height_smooth g p.neg).comp x contDiffAt_fst.fst)).prodMk contDiffAt_id

theorem pd_through {e : Eye} {p} (he : CAt 1 e (through g p))
    (hr : CAt 1 (through g) p) :
    pd (.inl ()) (e ∘ through g) p = dy e (through g p) := by
  have h := (Travel.kY.hasDeriv he).comp_add_const p.1 (height g p.2.1.1)
  have i := pd_inl () ((he.comp (p.1, p.2) hr).differentiableAt (by decide))
  exact i.trans h.deriv

namespace Patch

theorem hereAt (h : Patch s m v) (hx : x ∈ tube (slice g s)) : Here x :=
  here h.chart.region (edge_sub hx)

theorem near (h : Patch s m v) (hx : x ∈ tube (slice g s)) :
    ∀ᶠ z in 𝓝 ((0:ℝ), x), through g z ∈ tube s := by
  have p := h.hereAt hx
  have a : (through g (0, x)).1 ∈ s := by rw [through_zero hx]; exact hx.1.1
  filter_upwards [((p.through_reg (n := 0) g).continuousAt.fst (h.opn.mem_nhds a)),
    continuousAt_snd.snd.eventually_ne p.nonzero] with z hz hn using rad_mem hz hn

theorem one (h : Patch s m v) : Chart 1 m v s := h.chart.lower (by decide)

theorem eqn_germ (h : Patch s m v) (hx : x ∈ tube (slice g s)) :
    pd (.inl ()) (horizontal v ∘ through g) =ᶠ[𝓝 (0, x)]
      fun z => (horizontal v (through g z)).mm (logarithmic m (through g z)) := by
  filter_upwards [h.near hx, ((h.hereAt hx).through_reg (n := 1) g).eventually (by decide)]
    with z hz hr
  exact (pd_through (horiz_reg (h.one.reg _ hz)) hr).trans (h.one.parallel hz (h.full _ hz))

theorem eye_reg (h : Patch s m v) (hx : x ∈ tube (slice g s)) (hn : n ≤ 580) :
    CAt n (horizontal v ∘ through g) (0, x) :=
  (horiz_reg ((h.chart.reg _ ((h.near hx).self_of_nhds)).lower hn)).comp _
    ((h.hereAt hx).through_reg g)

theorem init_germ (h : Patch s m v) (hx : x ∈ tube (slice g s))
    (hi : EqOn (horizontal v) (initial m (horizontal v')) (tube (slice g s))) :
    (fun z => horizontal v (through g (0, z))) =ᶠ[𝓝 x]
      fun z => initial m (horizontal v') (through g (0, z)) := by
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually (h.near hx)]
    with z hz
  exact hi ⟨⟨hz.1, zero_add _⟩, hz.2⟩

theorem init_self (h : Patch s m v) :
    EqOn (horizontal v) (initial m (horizontal v)) (tube (slice g s)) :=
  fun _ hz => (normalize_eq (h.chart.point _ (edge_sub hz)).section_ortho).symm

theorem eye_recover (h : Patch s m v) :
    horizontal v = (horizontal v ∘ through g) ∘ recoverTime g := by
  funext z
  rw [Function.comp_apply, Function.comp_apply, through_recover, horizontal, horizontal,
    h.radial.rad]

theorem read_germ (h : Patch s m v) (hx : x ∈ tube s) :
    v =ᶠ[𝓝 x] instantiate m (horizontal v) (paid m) ∘ rad := by
  filter_upwards [continuousAt_fst (h.opn.mem_nhds hx.1),
    continuousAt_snd.eventually_ne (here h.chart.region hx).nonzero] with z hz hn
  exact (h.radial.rad z).symm.trans (reconstruct (h.chart.lower (by decide)) h.full
    (rad_mem hz hn) (h.pos _ hz))

end Patch

end Patches

/-! ## Reference bounds imply metric bounds on an open patch

The metric is obtained from state by a smooth formula and local
sections. The reference determinant lower bound keeps this formula in
its regular domain. -/

variable {s : ℋ (Set Plane)} {m m' : ℋ Space} {v v' : ℋ Field}
variable {x : ℋ Shell} {p : Shell} {z : State} {ε : ℋ ℝ} {g : ℝ} {k : ℕ}

def Anchor (v : ℋ Field) (x : ℋ Shell) :=
  OB 580 v x 1 ∧ ∃ z, Cv (v x) z ∧ 0 < det z

theorem metric_bound (h : Ev (Patch s m v ∧ x ∈ tube s))
    (ha : ∀ y : ℋ Shell, Ev (y.1 = x.1 ∧ ‖y.2‖ = 1) → Anchor v y)
    (hc : Cv x p) (hp : Here p) :
    OB 580 m (project x) 1 := by
  have c := hc.post ((project_reg (n := 0) p).continuousAt)
  obtain ⟨σ, r, hi⟩ := project_local hp.ret_neg
  have sp : Here (σ (project p)) := by
    have a := hi.self_of_nhds
    exact ⟨by rw [a.1]; exact hp.ret_neg, a.2.1⟩
  have good : Ev ((σ (project x)).1 = x.1 ∧ ‖(σ (project x)).2‖ = 1) := by
    evt [h, c.ev hi] with hh hi
    have a := here hh.1.chart.region hh.2
    exact ⟨by rw [hi.1, a.u, a.y], hi.2.1⟩
  obtain ⟨bd, z, cv, hd⟩ := ha (σ (project x)) good
  have t : Twin 580 1 σ σ (project x) (project x) :=
    Twin.fixed σ (Close.refl c) c (r.lower le_top)
  have a := (t.prod ((OB.refl bd).comp t)).smooth (Function.uncurry metric)
    ((c.post r.continuousAt).prodMk_nhds cv) (Here.metric_reg sp hd)
  have eq : Ev (m =ᶠ[𝓝 (project x)] fun y => metric (σ y) (v (σ y))) := by
    evt [h, good, c.ev (hi.eventually_nhds), t.reg] with hh w j r
    have o := hh.1.opn.mem_nhds (w.1.symm ▸ hh.2.1 : (σ (project x)).1 ∈ s)
    filter_upwards [j, r.continuousAt.fst o] with y hy how
    have e := (hh.1.chart.point (σ y) ⟨how, hy.2.1⟩).eq.symm
    rwa [hy.2.2, eq_comm] at e
  exact (a.congr eq eq).ob

/-! ## Jet comparison -/

/-- Setting after zoom. At a point sequence on the slice. ε here will be
`ε D^(-3/2)` in the application. `metricTwin` carries the comparison
strength to transport through the formulas. Below …T for Twin estimates;
we also keep track of limits for staying in the domains of regularity. -/
structure Test (g : ℝ) (s : ℋ (Set Plane)) (m : ℋ Space) (v : ℋ Field)
    (m' : ℋ Space) (v' : ℋ Field) (x : ℋ Shell) (p : Shell) (z : State)
    (ε : ℋ ℝ) : Prop where
  sync : Ev (Sync g s m v m' v' ∧ x ∈ tube (slice g s))
  xc : Cv x p
  vc : Cv (v' x) z
  atP : Here p
  ys : 0 < p.1.2
  det : 0 < det z
  refTwin : Twin 580 ε v' v' x x
  metricTwin : Twin 580 ε m m' (project x) (project x)

namespace Test
variable (h : Test g s m v m' v' x p z ε)
include h

theorem point : Point p (metric p z) z := h.atP.point h.det

theorem mc : Cv (m' (project x)) (metric p z) :=
  ((show Cv (x, v' x) (p, z) from h.xc.prodMk_nhds h.vc).post
    (Here.metric_reg (n := 0) h.atP h.det).continuousAt).congr_ev
      (h.sync.mono fun q => (q.1.right.chart.point _ (edge_sub q.2)).eq.symm)

theorem idT : Twin k ε id id x x := Twin.id (Close.refl h.xc)

theorem fixed {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : Shell → T} (hr : CAt (k+1 : ℕ) f p) :
    Twin k ε f f x x := Twin.fixed f (Close.refl h.xc) h.xc hr

theorem fixed_base {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f : X 4 → T} (hr : CAt (k+1 : ℕ) f (project p)) :
    Twin k ε (f ∘ project) (f ∘ project) x x :=
  h.fixed (hr.comp _ (project_reg _))

theorem projT : Twin k ε project project x x := h.fixed (project_reg _)

theorem raysT : Twin k ε rays rays x x := h.fixed h.atP.rays_reg

theorem mT : Twin 580 ε (m ∘ project) (m' ∘ project) x x :=
  h.metricTwin.comp h.projT

theorem celestialT : Twin 580 ε (celestial m) (celestial m') x x :=
  h.mT.pull h.raysT

theorem rateT : Twin 579 ε (rate m) (rate m') x x :=
  ((h.metricTwin.deriv.comp h.projT).eval
    (h.fixed_base (Opt.contDiffAt_L h.atP.ret_neg))).pull h.raysT

theorem gram : (skyMetric p (metric p z)).PosDef :=
  h.atP.sky_pos h.point.form

theorem gc : Cv (celestial m' x) (skyMetric p (metric p z)) := by
  have a : Cv (m' (project x), rays x) (metric p z, rays p) :=
    h.mc.prodMk_nhds (h.xc.post (h.atP.rays_reg (n := 0)).continuousAt)
  exact a.post Mat.smooth_pull.continuous.continuousAt

theorem frame_det : 0 < (horiz z).det := by rw [det_horiz]; exact h.det

theorem ec : Cv (horizontal v' x) (horiz z) :=
  h.vc.post (screen_joint (n := 0) contDiffAt_id).continuousAt

theorem adjustT :
    Twin 580 ε (initial m (horizontal v')) (initial m' (horizontal v')) x x :=
  (h.celestialT.prod (h.refTwin.smooth_all horiz
    (fun _ => screen_joint contDiffAt_id))).smooth _
      (h.gc.prodMk_nhds h.ec) (normalize_reg h.gram h.frame_det.ne')

theorem logT : Twin 579 ε (logarithmic m) (logarithmic m') x x :=
  (Twin.fixed_const (2:ℝ)⁻¹).smul ((h.rateT.prod
    (h.celestialT.down.matInv h.gc h.gram.det)).post _ Mat.smooth_mm)

/-- Full horizontal frame jets by ODE and synchronization. -/
theorem through_eyeT :
    Twin 579 ε (horizontal v ∘ through g) (horizontal v' ∘ through g) (0, x) (0, x) := by
  have c : Cv ((0:ℝ), x) (0, p) := tendsto_const_nhds.prodMk_nhds h.xc
  have t : Twin 579 ε (through g) (through g) (0, x) (0, x) :=
    Twin.fixed _ (Close.refl c) c (h.atP.through_reg g)
  have e : Ev (x = through g (0, x)) := h.sync.mono fun q => (through_zero q.2).symm
  have init := ((h.adjustT.down.congr_pt e e).comp t).comp
    ((Twin.fixed_const (0 : ℝ)).prod h.idT)
  refine Twin.transport (fun p => p.2.mm p.1)
    ((h.logT.congr_pt e e).comp t) ?_ ?_ ?_ ?_
    (fun _ _ => CAt.mm contDiffAt_snd contDiffAt_fst) (init.congr ?_ ?_)
  · exact h.sync.mono fun q => q.1.left.eye_reg q.2 (by decide)
  · exact h.sync.mono fun q => q.1.right.eye_reg q.2 (by decide)
  · exact h.sync.mono fun q => q.1.left.eqn_germ q.2
  · exact h.sync.mono fun q => q.1.right.eqn_germ q.2
  · exact h.sync.mono fun q => q.1.left.init_germ q.2 q.1.eye
  · exact h.sync.mono fun q => q.1.right.init_germ q.2 q.1.right.init_self

theorem eyeT : Twin 579 ε (horizontal v) (horizontal v') x x := by
  have e : Ev ((0, x) = recoverTime g x) := h.sync.mono fun q => (recover_zero q.2).symm
  have a := (h.through_eyeT.congr_pt e e).comp (h.fixed (h.atP.recover_reg g))
  exact a.congr (h.sync.mono fun q => Eventually.of_forall (congrFun q.1.left.eye_recover))
    (h.sync.mono fun q => Eventually.of_forall (congrFun q.1.right.eye_recover))

/-! ## Comparing the reconstruction formulas -/

theorem mdet : (metric p z).det ≠ 0 := h.point.lorentz.det

def speed (m : Space) (z : Shell) := Opt.f (project z) (m (project z))

theorem speedT : Twin 580 ε (speed m) (speed m') x x :=
  (h.mT.bil (h.fixed_base (Opt.contDiffAt_L h.atP.ret_neg))
    (h.fixed_base (Opt.contDiffAt_U h.atP.ret_neg))).neg

theorem speedLimit : Cv (speed m' x) (f z) :=
  (h.vc.post (f_reg (n := 0) contDiffAt_id).continuousAt).congr_ev
    (h.sync.mono fun q => (q.1.right.chart.point _ (edge_sub q.2)).opt_f.symm)

theorem driftT :
    Twin 580 ε (fun z => drift z (m (project z))) (fun z => drift z (m' (project z))) x x :=
  (Twin.fixed_const iota.tp).mv ((h.fixed (h.atP.bg_reg.matInv h.atP.bg_det)).mv
    (h.speedT.smul ((h.mT.matInv h.mc h.mdet).mv
      (h.fixed_base (Opt.contDiffAt_dy h.atP.ret_neg)))))

theorem assembleT {r r' : ℋ (Shell → Extras)} (hk : k ≤ 579)
    (hr : Twin k ε r r' x x) :
    Twin k ε (assemble m (horizontal v) r) (assemble m' (horizontal v') r') x x := by
  have l := h.speedT.down.smooth Real.log h.speedLimit (contDiffAt_id.log (fpos z).ne')
  have u := (Twin.fixed_const (2:ℝ)⁻¹).smul (h.rateT.pull (h.eyeT.post _ Mat.smooth_tp))
  have t := (l.prod (h.driftT.down.prod (h.eyeT.prod u))).lower hk
  exact (t.prod hr).smooth_all (fun p => formState p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (fun _ => form_reg contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd.fst
      contDiffAt_fst.snd.snd.snd contDiffAt_snd)

/-- The preliminary state from which we recover e.g. connection data. -/
def dummy (m : Space) (v : Field) := seed m (horizontal v)

theorem seedT : Twin 579 ε (dummy m v) (dummy m' v') x x :=
  h.assembleT le_rfl (Twin.fixed_const _)

theorem tetT :
    Twin 579 ε (tetrad (dummy m v)) (tetrad (dummy m' v')) x x := by
  simp only [tetrad_eq]
  exact ((h.fixed h.atP.bg_reg).prod (h.seedT.smooth_all changeMat
    (fun _ => change_reg contDiffAt_id))).post _ Mat.smooth_mm

omit h in
private theorem same_seed {s : Set Plane} {x} {v : Field} {m} (a : Patch s m v)
    (hx : x ∈ tube s) :
    basis x (v x) = tetrad (dummy m v) x := by
  have d := (a.chart.lower (by decide)).seedChart
  exact a.one.same_tet d (horizontal_seed ..).symm hx

/-- Limit base matrix for the reference preliminary state. -/
theorem tete : Cv (tetrad (dummy m' v') x) (basis p z) :=
  ((show Cv (x, v' x) (p, z) from h.xc.prodMk_nhds h.vc).post
    (h.atP.basis_reg (n := 0) _).continuousAt).congr_ev
      (h.sync.mono fun q => same_seed q.1.right (edge_sub q.2))

open Formal (op)

theorem christT :
    Twin 579 ε (christ m ∘ project) (christ m' ∘ project) x x :=
  (h.metricTwin.christoffel h.mc h.mdet).comp h.projT

theorem spaceT (r) :
    Twin 579 ε (spaceC m (dummy m v) r) (spaceC m' (dummy m' v') r) x x :=
  let a := h.tetT.mv (Twin.fixed_const (leg r))
  Twin.pi fun i => Twin.pi fun j => Twin.sum Finset.univ fun k _ =>
    ((h.christT.apply i).entry k j).mul (a.apply k)

theorem vecT (r) : Twin 579 ε (vec (dummy m v) r) (vec (dummy m' v') r) x x :=
  (h.idT.prod h.seedT).smooth_all (fun p => vec (fun _ => p.2) r p.1)
    (fun _ => vec_joint contDiffAt_fst contDiffAt_snd r)

theorem tetDerT (r) :
    Twin 578 ε (op (dummy m v) r (tetrad (dummy m v)))
      (op (dummy m' v') r (tetrad (dummy m' v'))) x x :=
  (h.tetT.deriv.eval (h.vecT r).down).congr
    (Ev.all (Eventually.of_forall (op_eq _ _ _))) (Ev.all (Eventually.of_forall (op_eq _ _ _)))

theorem coreT :
    Twin 578 ε (core m (dummy m v)) (core m' (dummy m' v')) x x := by
  have ai := h.tetT.down.matInv h.tete h.point.basis_det
  refine Twin.pi fun r => ?_
  have c := ((h.spaceT r).prod h.tetT).post _ Mat.smooth_mm
  exact (ai.prod ((h.tetDerT r).add c.down)).post _ Mat.smooth_mm

theorem schoutenT :
    Twin 578 ε (schouten m) (schouten m') (project x) (project x) := by
  have u := h.metricTwin.down.down
  have r := h.metricTwin.ricci h.mc h.mdet
  have b := u.matInv h.mc h.mdet
  have scalT : Twin 578 ε (scal m) (scal m') (project x) (project x) :=
    Twin.sum Finset.univ fun i _ => Twin.sum Finset.univ fun j _ =>
      (b.entry i j).mul (r.entry i j)
  let d := ((4:ℕ) : ℝ)
  exact (Twin.fixed_const (d-2)⁻¹).smul
    (r.sub ((scalT.div_const (2*(d-1))).smul u))

theorem weylT :
    Twin 578 ε (StableAttractors.weyl m) (StableAttractors.weyl m') (project x) (project x) := by
  have u := h.metricTwin.down.down
  have c := (h.metricTwin.christoffel h.mc h.mdet).curv
  have r : Twin 578 ε (riem m) (riem m') (project x) (project x) :=
    Twin.pi fun a => Twin.pi fun b => Twin.pi fun i => Twin.pi fun j =>
      Twin.sum Finset.univ fun l _ =>
        (u.entry a l).mul (((c.apply l).apply b).entry i j)
  have s := h.schoutenT
  have K : Twin 578 ε (fun y => kulkarni (m y) (schouten m y))
      (fun y => kulkarni (m' y) (schouten m' y)) (project x) (project x) :=
    Twin.pi fun a => Twin.pi fun b => Twin.pi fun i => Twin.pi fun j =>
      ((((u.entry a i).mul (s.entry b j)).sub
        ((u.entry a j).mul (s.entry b i))).sub
          ((u.entry b i).mul (s.entry a j))).add
            ((u.entry b j).mul (s.entry a i))
  exact r.sub K

theorem paidT : Twin 578 ε (paid m) (paid m') x x :=
  (h.fixed (contDiffAt_fst.snd.inv h.ys.ne')).smul (h.weylT.comp h.projT)

theorem auxT :
    Twin 578 ε (aux m (horizontal v) (paid m)) (aux m' (horizontal v') (paid m')) x x := by
  have u := h.tetT.down
  have s := (h.schoutenT.comp h.projT).pull u
  have t := (h.paidT.prod u).smooth_all (fun p => p.1.pull p.2)
    (fun _ => CAt.pull4 contDiffAt_fst contDiffAt_snd)
  have ft := h.seedT.down.smooth_all f (fun _ => f_reg contDiffAt_id)
  have ot := (ft.prod h.coreT).smooth_all (Function.uncurry offset)
    (fun _ => offset_reg contDiffAt_fst (contDiffAt_pi.mp contDiffAt_snd))
  have dt := h.coreT.smooth_all driftP (fun _ => driftP_reg (contDiffAt_pi.mp contDiffAt_id))
  exact ot.prod (dt.prod (s.prod t))

theorem reconstructionT :
    Twin 578 ε (instantiate m (horizontal v) (paid m))
      (instantiate m' (horizontal v') (paid m')) x x :=
  h.assembleT (by decide) h.auxT

/-- Hence the full solution comparison, using the reconstruction formula
near sample points (as ambient functions, after radial projection). -/
theorem compare : Twin 578 ε v v' x x := by
  have e : Ev (x = rad x) := h.sync.mono fun q => (rad_eq q.2.2).symm
  exact ((h.reconstructionT.congr_pt e e).comp (h.fixed (contDiffAt_rad h.atP.nonzero))).congr
    (h.sync.mono fun q => q.1.left.read_germ (edge_sub q.2))
    (h.sync.mono fun q => q.1.right.read_germ (edge_sub q.2))

end Test

theorem estimate (hx : Ev (Sync g s m v m' v' ∧ x ∈ tube (slice g s)))
    (ha : ∀ y : ℋ Shell, Ev (y.1 = x.1 ∧ ‖y.2‖ = 1) → Anchor v' y)
    (hc : Cv x p) (hp : Here p) (hy : 0 < p.1.2)
    (hm : OB 580 (m - m') (project x) ε) (he : Cv ε 0) :
    OB 570 (v - v') x ε := by
  obtain ⟨bd, z, cv, hd⟩ := ha x (hx.mono fun q => ⟨rfl, q.2.2⟩)
  have b := metric_bound (hx.mono fun q => ⟨q.1.right, edge_sub q.2⟩) ha hc hp
  have h : Test g s m v m' v' x p z ε :=
    ⟨hx, hc, cv, hp, hy, hd, OB.refl bd, Twin.of_error he b hm⟩
  exact (h.compare.lower (show 570 ≤ _ by decide)).error

/-! ## Return to dyadic coordinates -/

open Exterior

/-- Point in zoomed gate at unit scale. -/
structure Sample (g d D : ℝ) (x : Shell) : Prop where
  big : 1/2 ≤ D
  horiz : -x.1.1 ∈ Icc (1/2) 2
  gate : zoomShell D x ∈ tube (gateCurve g d)

namespace Sample

section
variable {g d D : ℝ} {x : Shell}

theorem large (h : Sample g d D x) : 0 < D :=
  (by norm_num : (0:ℝ) < 1/2).trans_le h.big

theorem here (h : Sample g d D x) : Here x :=
  ⟨by linarith only [h.horiz.1], h.gate.2⟩

theorem slice (h : Sample g d D x) {s} (hs : gateCurve g d ⊆ s) :
    x ∈ tube (Geom.slice g (zoomArea D s)) :=
  (slice_zoom h.large).mpr ⟨⟨hs h.gate.1,
    at_height (h.here.zoomHere h.large).neg h.gate.1⟩, h.gate.2⟩

theorem proj (h : Sample g d D x) :
    -ret (project x) ∈ Icc (1/2) 2 ∧ zoom D (project x) ∈ Exterior.gate g d := by
  rw [h.here.u, ← proj_zoom h.large]
  exact ⟨h.horiz, at_gate (h.here.zoomHere h.large) h.gate.1⟩

theorem replace (h : Sample g d D x) {y : Shell} (hy : y.1 = x.1 ∧ ‖y.2‖ = 1) :
    Sample g d D y :=
  ⟨h.big, by rw [hy.1]; exact h.horiz, ⟨by
    change zoomPlane D y.1 ∈ _
    rw [hy.1]
    exact h.gate.1, hy.2⟩⟩

end

end Sample

variable {d D : ℋ ℝ} {e : Exterior} {V : Field}

theorem sample_limit (hg : 0 < g) (h : Ev (Sample g d D x)) :
    ∃ p, Cv x p ∧ Here p ∧ 0 < p.1.2 := by
  obtain ⟨u, hu, c⟩ := exists_cv_mem isCompact_Icc (h.mono fun q => q.horiz)
  have hn : -u < 0 := by linarith only [hu.1]
  have a : Cv x.1.1 (-u) := by simpa only [neg_neg] using c.neg
  have b : Cv x.1.2 (height g (-u)) :=
    (a.post (height_smooth (n := 0) g hn).continuousAt).congr_ev
      (h.mono fun q => ((q.slice (Subset.refl _)).1.2).symm)
  have r : Ev (x.2 ∈ Metric.sphere 0 1) := h.mono fun q => by simpa using q.here.unit
  obtain ⟨w, hw, t⟩ := exists_cv_mem (isCompact_sphere ..) r
  exact ⟨((-u, height g (-u)), w),
    (a.prodMk_nhds b).prodMk_nhds t, ⟨hn, by simpa using hw⟩, div_pos hg (neg_pos.mpr hn)⟩

/-- Repackage model bounds for any sample, in the given zoom. -/
theorem model_anchor (he : e.Model V) (h : Ev (Sample g d D x))
    (hs : Ev (gateCurve g d ⊆ e.shape)) : Anchor (rescale D V) x := by
  have ok : Ev (1/2 ≤ D ∧ -x.1.1 ∈ Icc (1/2) 2 ∧ zoomShell D x ∈ tube e.shape) := by
    evt [h, hs]
    exact ⟨h.big, h.horiz, tube_mono hs h.gate⟩
  obtain ⟨bd, a, ha, hd⟩ := he.bounds ok
  obtain ⟨z, c⟩ := (OB.jet bd [] (by decide)).exists_cv
  have r : Cv (det (rescale D V x)) (det z) := by
    simp_rw [← det_horiz]
    exact (c.post ((screen_joint (n := 0) contDiffAt_id).det.continuousAt) :)
  exact ⟨bd.lower (by decide), z, c, ha.trans_le (Mid.cv_le cv_const r hd)⟩

theorem zoom_sub (D m m') : zoomM D (m - m') = zoomM D m - zoomM D m' :=
  funext fun _ => Mat.sub_pull ..

/-- Applying estimate at dyadic scale D. -/
theorem gate_estimate (he : e.Model V) (hc : e.GateClose g d ε m)
    (hs : Ev (gateCurve g d ⊆ s ∧ s ⊆ e.shape ∧ Sync g s m v e.h V))
    (h : Ev (Sample g d D x)) :
    OB 570 (rescale D v - rescale D V) x (ε * D ^ (-3/2 : ℝ)) := by
  obtain ⟨p, c, hp, hy⟩ := sample_limit hc.gate_pos h
  have both : Ev (Sync g (zoomArea D s) (zoomM D m) (rescale D v)
      (zoomM D e.h) (rescale D V) ∧ x ∈ tube (slice g (zoomArea D s))) := by
    evt [h, hs]
    exact ⟨hs.2.2.scale h.large, h.slice hs.1⟩
  refine estimate both ?_ c hp hy ?_ ?_
  · intro y hz
    exact model_anchor he (by evt [h, hz]; exact h.replace hz)
      (hs.mono fun t => t.1.trans t.2.1)
  · have q := hc.close (x := project x) (D := D) (h.mono fun t => ⟨t.big, t.proj⟩)
    simp_rw [← zoom_sub]
    exact q.lower (by decide)
  · have w := Mid.Wide.of_lower (r := 1) one_pos (by norm_num : (0:ℝ) < 1/2)
      (h.mono fun q => q.big)
    exact w.err_dom.cv_zero hc.tol_small

end Geom

-- end internal

open Exterior

/-- Extract the frame variables and their comparison bounds from
a metric perturbation at the gate. -/
public theorem exists_gateLift {e : Exterior} {v : Field} (he : e.Model v)
    {g : ℝ} {d ε : ℋ ℝ} {h : ℋ (X 4 → Mat 4)}
    (hc : e.GateClose g d ε h) :
    ∃ w : ℋ Field, GateLift v g d ε h w := /-impl-/ by
  have hs : Ev (∃ w s, gateCurve g d ⊆ s ∧ s ⊆ e.shape ∧ Geom.Sync g s h w e.h v) := by
    evt [hc.margin, hc.dn] with hd hm
    exact Geom.make_sync he hc.gate_pos hc.gate_lt hd.2 hm
  obtain ⟨w, hs⟩ := Ev.exists_iff.mp hs
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp hs
  refine ⟨w, ?_, fun hx => Geom.gate_estimate he hc hs (hx.mono fun q => ⟨q.1, q.2.1, q.2.2⟩)⟩
  evt [hs]
  have a := hs.2.2.left
  exact ⟨s, a.opn, hs.1, a.sol 4 (by decide), a.chart.matchesRel⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
