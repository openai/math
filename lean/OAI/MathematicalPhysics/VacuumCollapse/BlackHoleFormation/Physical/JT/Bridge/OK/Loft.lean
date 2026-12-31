module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Ride
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.CutBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Clocks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# The old upstairs slab

Here the geometry in our charts is independent of pulse variation;
the charts themselves aren't. We use the generator address readout.
For the seam, it's important that the joint germs at the cut can be
chosen fixed in coordinates. Here we handle both bookends:
the AP seam (to the ferry) and the fold (to the shaft).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Bridge.OK

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

open SmoothBranching
open Setup.Input (zero01 one01 Belt folded)

section
open Pulse Pulse.Old

attribute [local irreducible] CdWithinAt Slab.line

variable {z : Bridge} (h : z.OK) {p : V 4} {i : ℕ} {m : V 3} {t : ℝ}
include h

lemma slab : z.a.b.Later 42 := (h.each 0).hearth.shape.late

lemma cuts : z.a.b.toCut.Regular 42 := (h.each 0).hearth.shape.cut

lemma metric (i) (hp : p ∈ z.a.b.late.K) :
    (z.loft.o.met i).cone =ᶠ[𝓝 p] z.a.futureG.cone :=
  mem_of_superset ((z.u i).seat.future.open_source.mem_nhds ((h.each i).seat.source_future hp))
    (fun q k => (h.each i).seat.iso_future.cone q k)

lemma cell (hp : p ∈ z.a.b.late.K) :
    ∀ᶠ q in 𝓝 p, q ∈ z.a.b.late.K ↔ q ∈ z.loft.side ∧ z.a.b.h q ≤ 0 :=
  (h.slab.local_iff hp).mono fun _ e => e.trans
    ⟨fun w => ⟨⟨w.1, w.2.2⟩, w.2.1⟩, fun w => ⟨w.1.1, w.2, w.1.2⟩⟩

lemma retained_iff (i) (hp : p ∈ z.a.b.late.K) :
    z.loft.o.e i p ∈ (z.film.S i).R ↔ z.a.b.h p < 0 :=
  let ⟨⟨e, _⟩, w⟩ := (h.each i).incidence.futureE hp
  (retained ⟨e, w⟩).trans ((h.each i).incidence.future hp)

lemma mark (i) : z.loft.o.mark i = z.a.b.ch := by
  ext p
  constructor
  · rintro ⟨hp, no⟩
    exact ⟨hp, (h.slab.label_h hp).1.eq_or_lt.resolve_right
      (mt (h.retained_iff i hp).mpr no)⟩
  · intro ch
    exact ⟨ch.1, mt (h.retained_iff i ch.1).mp ch.2.ge.not_gt⟩

lemma inside (i) (hp : p ∈ z.a.b.ch) (s : z.loft.side ∈ 𝓝 p) :
    p ∈ closure (z.loft.o.pre i) := by
  have freq : ∃ᶠ q in 𝓝 p, z.a.b.h q < 0 := by
    rw [← hp.2]
    by_contra! min
    have neg := ((h.each 0).hearth.matchAP.future.optical hp.1 hp.2).self_of_nhds.2
    have eq : grad z.a.b.h p = 0 := by
      ext; simp [grad, pd, IsLocalMin.fderiv_eq_zero min]
    simp [eq] at neg
  apply mem_closure_iff_frequently.mpr
  refine (freq.and_eventually ((h.cell hp.1).and s)).mono ?_
  rintro q ⟨neg, c, side⟩
  have m := c.mpr ⟨side, neg.le⟩
  exact ⟨m, (h.retained_iff i m).mpr neg⟩

/-! ## Riding the slab -/

lemma loft_unit : rad z.loft.bad = 1 := (h.each 0).ap_unit h.angle

section
variable [AddressAPI]

lemma path (hm : rad m = 1) (ht : t ∈ Icc 0 1) :
    z.a.b.line z.a.f.G m t ∈ z.a.b.ch :=
  (h.each 0).lines.bij.mapsTo (mk_mem_prod hm ht)

lemma ends (hm : rad m = 1) (ht : t ∈ Icc 0 1) :
    Ends 0 z.a.b.late.f t (z.a.b.line z.a.f.G m t) :=
  let m := (h.path hm ht).1
  ⟨((h.cell m).self_of_nhds.mp m).1, (h.each 0).lines.bot hm ht, (h.each 0).lines.top hm ht,
    (h.slab.label m).2.1⟩

lemma good (hp : p ∈ z.loft.o.cell i) :
    z.loft.o.Good z.loft.side i p where
  here := hp
  side_mem := ((h.cell hp).self_of_nhds.mp hp).1
  maps :=
    let ⟨⟨e, _⟩, w⟩ := (h.each i).incidence.futureE hp
    ⟨.inl e, w⟩
  cd := ((h.each i).seat.iso_future.cdAt ((h.each i).seat.source_future hp)).of_le (by decide)
  det := (h.each i).seat.iso_future.det p ((h.each i).seat.source_future hp)
  nbd r := eventually_nhdsWithin_iff.mpr
    (((h.cell hp).and ((h.slab.label_h hp).2.1 ((h.retained_iff i hp).mp r))).mono
      fun _ w s => w.1.mpr ⟨s, w.2.le⟩)
  dense := by
    by_cases r : z.loft.o.e i p ∈ (z.film.S i).R
    · exact subset_closure ⟨hp, r⟩
    obtain ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩ := (h.each 0).lines.bij.surjOn ((h.mark i).subset ⟨hp, r⟩)
    refine Objective.dense_ends dense01 ((h.each 0).lines.causal hm).continuousOn ?_ t ht
    intro u mid
    have mem := interior_subset mid
    exact h.inside i (h.path hm mem) ((h.ends hm mem).midst mid)

public lemma loft_sound : z.loft.Sound where
  interval := ordConnected_Icc
  last := ⟨one01, fun _ m => m.2⟩
  unit := h.loft_unit
  bij i := by rw [h.mark i]; exact (h.each 0).lines.bij
  cont := (h.each 0).lines.cont
  causal {m} hm := by
    refine ((h.each 0).lines.causal hm).change ?_
    intro t ht v w
    have c := sq_pos_of_pos (h.each 0).hearth.mass
    rw [Lor.causal, (h.metric 0 (h.path hm ht).1).self_of_nhds]
    change (Cone.ofSlice (z.a.M ^ 2 • z.a.f.G (z.a.b.line z.a.f.G m t))).causal v
    rw [Cone.ofSlice_smul c]
    exact (Cone.scale_causal _ c).mpr w
  along a u hm ht m :=
    ((h.each 0).lines.cont _ (mk_mem_prod hm ht)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨a.prodMk_nhds u, m⟩)
  proper m _ := beam_limit isCompact_Icc (m.mono fun _ => And.right)
  end_val hm := (h.ends hm one01).top.mpr rfl
  end_neg hm ht := (h.ends hm ht).neg
  cap hm := (h.ends hm one01).cap
  midst hm mid := (h.ends hm (interior_subset mid)).midst mid
  good hp := h.good hp.1
  fits _ _ _ m := m.mono fun _ u => h.good (h.slab.compact.isClosed.closure_subset u)
  look hp := Objective.converges_of_fixed h.valid (h.good hp.1)
    (fun i _ p => (h.metric 0 p).trans (h.metric i p).symm)

public lemma loft_launch : z.loft.Launch 0 0 where
  first := ⟨zero01, fun _ m => m.1⟩
  lt := zero_lt_one
  val := (h.ends h.loft_unit zero01).bot.mpr rfl
  base := (h.ends h.loft_unit zero01).base

end

/-! ## The AP seam -/

lemma right (s : p ∈ Ferry.strip) (out : p ∉ z.a.b.lo) (eq : p 0 = z.a.b.v) (i) :
    p ∈ z.ferry.o.cell i ↔ p ∈ z.a.b.hi := by
  let r := h.each i
  constructor
  · intro m
    have cut : p ∈ z.a.b.cut := by
      rw [r.cut_eq_bottom]
      exact (r.foot.shape.bottom_iff m.1).mpr (eq.trans r.seam.symm)
    exact ⟨cut, le_of_not_gt (fun lt => out ⟨cut, lt.le⟩)⟩
  · exact fun hi => ⟨r.cut_sub hi.1, s⟩

lemma left (hp : p ∈ z.a.b.hi) :
    ∀ᶠ q in 𝓝 p, z.a.b.late.f (z.a.b.late.χ q) = 0 →
      (z.a.b.late.χ q ∈ z.a.b.late.K ↔ q ∈ z.a.b.hi) := by
  let r := h.each 0
  filter_upwards [r.meets.hi p hp,
    (z.u 0).foot.pp.open_source.mem_nhds (r.pp_src (r.cut_sub hp.1))] with q eq src
  intro zero
  refine ⟨fun m => ?_, fun v => (h.slab.cut.mapsTo v).1⟩
  obtain ⟨w, v, e⟩ := h.slab.cut.surjOn (show _ ∈ _ from ⟨m, zero⟩)
  have qw : q = w :=
    (z.u 0).foot.pp.injOn src (r.pp_src (r.cut_sub v.1))
      (eq.symm.trans ((congrArg (z.u 0).seat.future e.symm).trans (r.cut_hi v)))
  rwa [qw]

variable [AddressAPI]

public lemma loft_link :
    z.loft.o.Link z.ferry.o z.loft.gate z.a.b.v (z.loft.ray 0 z.loft.bad z.loft.top)
      (z.ferry.ray 0 z.ferry.bad 0) := by
  have b := (h.each 0).crossing h.angle
  obtain ⟨cd, det⟩ := h.slab.chart b.hi
  refine ⟨z.a.b.late.χ, ⟨cdAt_flat_iff.mpr (cd.of_le (by decide)), det⟩, b.gate, ?_⟩
  filter_upwards [h.slab.calibration b.hi, h.left b.hi,
    continuous_W.continuousAt (isOpen_Ioo.mem_nhds b.strip),
    h.cuts.compact_lo.isClosed.isOpen_compl.mem_nhds b.out] with q cal left s out
  have cq : z.loft.gate (z.a.b.late.χ q) = q 0 - z.a.b.v := cal
  rw [cq]
  refine ⟨sub_nonpos, sub_nonneg, fun eq i => ?_⟩
  have right := h.right s out eq i
  exact ⟨(left (cal.trans (sub_eq_zero.mpr eq))).trans right.symm,
    fun m => (h.each i).meets.hi q (right.mp m)⟩

end

/-!
## Crossing the fold

The joint at the fold is crucial. The seam is fixed in coordinates,
and we have *fixed transition germs* along it. For the use here, no
uniform lower bound is needed on the size of their representatives.

Near its intersection with the horizon the fold is particularly
simple: time is zero on both sides, and spatial points correspond by
radial inversion. We'll verify a link anywhere in that part of the
seam and in particular at the horizon.
-/

open SmoothBranching.Extensions
open Pulse.Old SmoothBranching.World SmoothBranching.World.Panel SmoothBranching.Glue

attribute [local irreducible] CdWithinAt Slab.line

/-! ### Chart facts -/

lemma turn {M : Mfd 4} {e f : OpenPartialHomeomorph (V 4) M}
    (he : IsChart M 41 e.symm) (hf : IsChart M 41 f.symm)
    {p} (m : p ∈ f.source) (u : f p ∈ e.target) :
    Turn (e.symm ∘ f) p := by
  refine ⟨(((he.cdAt u).comp (M := flat 4) (N := M) (P := flat 4)
    p (hf.symm_cdAt m)).of_le (by decide)), ?_⟩
  have a := he.of_le (show 1 ≤ _ by decide)
  have b := hf.of_le (show 1 ≤ _ by decide)
  rw [jac_comp (f := f) (M := flat 4) (N := M) p (a.cdAt u) (b.symm_cdAt m), Matrix.det_mul]
  exact mul_ne_zero (a.det_jac_ne u) (b.det_jac_symm_ne m)

/-- Compare time with a second clock in a flat chart with monotone time. -/
lemma clock {g : Lor (flat 4)} {t : V 4 → ℝ} {y : V 3}
    (good : (g.cone (tx 0 y)).Good)
    (base : g.TemporalAt (fun p => p 0) (tx 0 y))
    (other : g.TemporalAt t (tx 0 y)) (eq : ∀ᶠ w in 𝓝 y, t (tx 0 w) = 0) :
    ∀ᶠ p in 𝓝 (tx 0 y), (t p ≤ 0 ↔ p 0 ≤ 0) ∧ (0 ≤ t p ↔ 0 ≤ p 0) := by
  let X : Tab := ⟨flat 4, g, 0⟩
  have c : X.Clock (tx 0) y t := ⟨other, eq⟩
  refine c.agree (t' := fun p : V 4 => p 0) ⟨base, .of_forall fun _ => rfl⟩
    (cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)) ?_ good
  have s := good.sliced (Lor.temporalAt_proj_iff.mp base)
  change (pull (g.mat (tx 0 y)) (jacmat (tx 0) y)).PosDef
  rw [jacmat_tx_eq_sliceIncl]
  exact s.sliceIncl_posDef

/-! ### The simple part of the seam -/

-- Right→left change of chart of scene 0.

def inwards (z : Bridge) := (z.u 0).rearChart.symm ∘ (z.u 0).seat.future

-- Common left→right germ.

def across (z : Bridge) := z.a.joint ∘ switch

variable {z : Bridge} (h : z.OK) {w : V 3}
include h

lemma overlap (s : Belt w) : folded w ∈ z.a.trim.ann ↔ w ∈ z.a.fold := by
  rw [(h.each 0).hearth.fold_iff, and_iff_left ((h.each 0).hearth.disk_launch s.disk)]
  exact ⟨fun m => mem_exterior_of_invert ⟨s.1.le, s.2.le.trans (by norm_num)⟩ m,
    fun m => invert_of_mem_labels z.a.trim.ann_subset m (s.2.trans (by norm_num))⟩

section
variable (s : Belt w) (m : w ∈ z.a.fold)
include s m

lemma left_src (i) : folded w ∈ (z.u i).rearChart.source :=
  (h.each i).src_e ((h.overlap s).mpr m)

lemma left_image (i) :
    (z.u i).seat.future (tx 0 w) ∈ (z.u i).rearChart.target := by
  rw [← ((h.each i).surface s m).self_of_nhds]
  exact (z.u i).rearChart.mapsTo (h.left_src s m i)

lemma twist : Turn (inwards z) (tx 0 w) :=
  let r := h.each 0
  turn r.rear_chart r.seat.chart_future (r.seat.source_future m) (h.left_image s m 0)

lemma trace_inwards : ∀ᶠ y in 𝓝 w, inwards z (tx 0 y) = folded y := by
  have c : ContinuousAt folded w :=
    continuousAt_const.tx contDiff_invert.continuous.continuousAt
  filter_upwards [(h.each 0).surface s m,
    c ((z.u 0).rearChart.open_source.mem_nhds (h.left_src s m 0))] with y eq u
  rw [inwards, Function.comp_apply, ← eq, (z.u 0).rearChart.left_inv u]

lemma unwarp (i) :
    (z.u i).seat.future.symm ∘ (z.u i).rearChart ∘ inwards z
      =ᶠ[𝓝 (tx 0 w)] across z ∘ inwards z := by
  have tend := (h.twist s m).cd.continuousAt.tendsto
  rw [(h.trace_inwards s m).self_of_nhds] at tend
  have joint := (h.each i).joint w m s.disk
  rw [Panel.mark_top s.1.le s.2.le] at joint
  exact tend.eventually (continuous_switch.continuousAt.eventually joint)

lemma across_inwards : across z ∘ inwards z =ᶠ[𝓝 (tx 0 w)] id := by
  have src : tx 0 w ∈ (z.u 0).seat.future.source := (h.each 0).seat.source_future m
  refine (h.unwarp s m 0).symm.trans ?_
  filter_upwards [(z.u 0).seat.future.open_source.mem_nhds src,
    ((z.u 0).seat.future.continuousAt src)
      ((z.u 0).rearChart.open_target.mem_nhds (h.left_image s m 0))] with q a b
  simp only [Function.comp_apply, inwards, (z.u 0).rearChart.right_inv b]
  exact (z.u 0).seat.future.left_inv a

lemma germ (i) :
    (z.u i).rearChart ∘ inwards z =ᶠ[𝓝 (tx 0 w)] (z.u i).seat.future := by
  have tend := (h.twist s m).cd.continuousAt.tendsto
  rw [(h.trace_inwards s m).self_of_nhds] at tend
  have t := ((z.u i).rearChart.continuousAt (h.left_src s m i)).tendsto.comp tend
  rw [((h.each i).surface s m).self_of_nhds] at t
  have src : tx 0 w ∈ (z.u i).seat.future.source := (h.each i).seat.source_future m
  filter_upwards [t.eventually ((z.u i).seat.future.open_target.mem_nhds
    ((z.u i).seat.future.mapsTo src)), (h.unwarp s m i).trans (h.across_inwards s m)]
    with p u e
  exact ((z.u i).seat.future.right_inv u).symm.trans (congrArg (z.u i).seat.future e)

variable [Lor.PathTheory]

lemma sides :
    ∀ᶠ p in 𝓝 (tx 0 w),
      (inwards z p 0 ≤ 0 ↔ p 0 ≤ 0) ∧ (0 ≤ inwards z p 0 ↔ 0 ≤ p 0) := by
  let r := h.each 0
  let g := (z.u 0).X.h.inChart (z.u 0).seat.future.symm
  -- Left time on deck.
  have ltime := r.e_portal.temporal
    (Lor.temporalOn_ofSlice fun p m =>
      let ⟨_, _, c⟩ := r.cert
      (c.reg_ge p m.1.1).2.self_of_nhds)
  have rchart := r.stairs_portal
  have slice := ((h.each 0).hearth.matchAP.future.vacuum m).self_of_nhds.2.1
  have rsrc : tx 0 w ∈ (z.u 0).seat.future.source := rchart.source m
  obtain ⟨a, apos, scale⟩ := rchart.scale _ m
  refine clock (g := g) ?_ ?_ ?_ ?_
  · rw [show g.cone (tx 0 w) = _ from scale]
    exact slice.good.scale apos
  · refine Lor.temporalAt_proj_iff.mpr ?_
    rw [show g.cone (tx 0 w) = _ from scale, Cone.scale_temporal _ apos]
    exact slice.temporal
  · exact ((z.u 0).X.h.isoEmb_chart_symm₁ rchart.chart).pull_temporalAt rsrc
      (ltime _ ⟨_, (h.overlap s).mpr m, ((h.each 0).surface s m).self_of_nhds⟩)
  · exact (h.trace_inwards s m).mono fun _ e => congrFun e 0

lemma crossing : z.shaft.o.Link z.loft.o z.shaft.gate 0 (folded w) (tx 0 w) := by
  refine ⟨inwards z, h.twist s m, (h.trace_inwards s m).self_of_nhds, ?_⟩
  have t : Tendsto sp (𝓝 (tx 0 w)) (𝓝 w) := by simpa using continuous_sp.tendsto (tx 0 w)
  filter_upwards [h.sides s m, t.eventually (s.near.and (h.trace_inwards s m))]
    with p sides u
  refine ⟨sides.1, sides.2, fun eq i => ?_⟩
  have e : tx 0 (sp p) = p := by rw [← eq, tx_sp]
  rw [← e, u.2]
  exact ⟨h.overlap u.1, fun k => h.germ u.1 k i⟩

end

variable [AddressAPI]

public lemma shaft_link [Lor.PathTheory] :
    z.shaft.o.Link z.loft.o z.shaft.gate 0 (z.shaft.ray 0 z.shaft.bad z.shaft.top)
      (z.loft.ray 0 z.loft.bad 0) := by
  obtain ⟨y, s, m, e, r⟩ := (h.each 0).meeting h.loft_unit
  have u := h.crossing s m
  rw [← e, ← r] at u
  exact u

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Bridge.OK
