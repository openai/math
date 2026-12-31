module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Hess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Gold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.SolverBelt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Sending the metrics to the glider finder

ADS `tglide`. Main metric family over the knobs, and, once a particular
knob position has been chosen, disk metrics (with computational physics in
slightly different screw-time frames).

We check:

* twist and vacuum geometry, Hessian control;
* ore estimates from soft asymptotics;
* joint regularity on belts and knob family.

Thus we provide `Gold` and `DiskBase` among others.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open ZoomCalc Glide Ell EE.Spot
open scoped Matrix

lemma t_lifts [Zoom] {A R : Type} [Reps A R] {U : Set A} {f : A → KMat 4 4}
    (h : LiftsOn f U) : LiftsOn (fun x => (f x)ᵀ) U := by
  change LiftsOn (B := Fin 4 → Fin 4 → K) f U at h
  exact LiftsOn.pi fun i => .pi fun j => (h.apply j).apply i

variable [Request] [Design] [Block] [Ridge]

variable {θ : KV 2} {g : KFieldM} {X : KV 4}

section
variable [AxK.Theory]

/-! ## Vacuum on the mantle -/

structure Good (g : KFieldM) : Prop extends Shines g DVal mantle where
  rev {X : KV 4} : X ∈ mantle → AxK.ReversibleAt g X

lemma Ingot.good (h : Ingot θ g) : Good g where
  open_disc hx := mantle_open hx
  metric hx := h.metric (mantle_belt hx)
  toric hx := h.toric (mantle_belt hx)
  rev hx := h.rev (mantle_belt hx)
  hol hx := h.far (mantle_belt hx) (by price []) (by price []) hx.2
  vacuum hx := h.vac (mantle_belt hx) (by price []) (by price []) hx.2
  lifts := h.lifts.mono fun _ => mantle_belt

lemma shift_mantle (hx : X ∈ mantle) (t) : AxK.shiftT t X ∈ mantle :=
  mantle_crown hx ⟨AxK.srad_shiftT .., le_rfl⟩

variable [Screw.Theory]

omit [Ridge] [Screw.Theory] in
lemma spatial (hx : X ∈ kBelt) : Price 0 (ksp X) := AxK.price_srad_iff.mp (kBelt_price hx)

omit [AxK.Theory] in
lemma map_mantle (c : Screw K) (hx : X ∈ mantle) : c.map X ∈ mantle :=
  mantle_crown hx ⟨Screw.Theory.zoom.radius .., by rw [Screw.Theory.zoom.height]⟩

variable {c : Screw K}

lemma Good.pull [Cal.ZoomTheory] (h : Good g) (hc : c.Mild) : Good (c.pull g) := by
  have hp : 0 ≤ DVal := by price []
  have hol {Y} (hy : Y ∈ mantle) : Hol (c.pull g) (disc DVal Y) :=
    let j := (Screw.Theory.hol_jet hc.b Y).mono (disc_anti hp)
    (j.transposeZ.mul ((h.hol (map_mantle c hy)).comp
      ((Screw.Theory.hol_map hc.b Y).mono (disc_anti hp))
      (Screw.Theory.map_disc hp hc (spatial (mantle_belt hy))))).mul j
  have toric {Y} (hy : Y ∈ mantle) : AxK.ToricAt (c.pull g) Y :=
    c.pull_toric (h.toric (map_mantle c hy))
      fun t => h.toric (shift_mantle (map_mantle c hy) t)
  refine ⟨⟨mantle_open, ?_, toric, ?_, hol, ?_⟩, fun hy => c.pull_rev (h.rev (map_mantle c hy))⟩
  · intro Y hy
    refine ⟨Cal.niceM_zoom.mpr ⟨_, hol hy⟩, ?_, ?_⟩
    · exact mem_nhdsZ.mpr ⟨_, fun _ hd =>
        c.pull_symm (h.metric (map_mantle c (mantle_open hy hd))).isSymm⟩
    · rw [Screw.pull, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Screw.Theory.zoom.det]
      exact mul_ne_zero (mul_ne_zero hc.ne_zero (h.metric (map_mantle c hy)).det_ne) hc.ne_zero
  · intro Y hy
    rw [Screw.Theory.ricci c hc.ne_zero (h.metric (map_mantle c hy)),
      Screw.pull, h.vacuum (map_mantle c hy), mul_zero, zero_mul]
  · obtain ⟨r, hr⟩ := Reps.exists_reads c
    have m : LiftsOn c.map mantle :=
      ⟨_, fun _ _ => Screw.Theory.models_map hr (Set.mem_univ _)⟩
    have j : LiftsOn c.jet mantle :=
      ⟨_, fun _ _ => Screw.Theory.models_jet hr (Set.mem_univ _)⟩
    exact ((t_lifts j).mul (h.lifts.comp m (fun _ => map_mantle c))).mul j

omit [Ridge] in
lemma roll_one (Y : KV 4) : (1 : Screw K).roll Y = 1 := by
  have h := Screw.Theory.zoom.jet_one Y
  rw [Screw.Theory.zoom.jet_roll, Screw.one_b, zero_mul] at h
  rwa [AxK.rotM_zero, one_mul] at h

omit [Ridge] in
lemma effect {p} {A : KMat 4 4} (hc : Screw.Close (2 * hVal) c 1) (hx : X ∈ kBelt)
    (ha : Price p A) : Price (p + 2 * hVal) (drag (c.roll X) A - A) := by
  have s := spatial hx
  have r := Screw.Theory.roll_price (Screw.Theory.mild (by price []) hc) s
  have e := Screw.Theory.roll_close hc s
  rw [roll_one] at e
  have eq : drag (c.roll X) A - A =
      (c.roll X)ᵀ * A * (c.roll X - 1) + (c.roll X - 1)ᵀ * A := by
    rw [drag_apply, mul_sub, mul_one, Matrix.transpose_sub, Matrix.transpose_one,
      sub_mul, one_mul, sub_add_sub_cancel]
  rw [eq]
  zprice [ha, e, r]

lemma deviation (h : Ingot θ g) (hc : Screw.Close (2 * hVal) c 1) (hx : X ∈ kBelt) :
    Price (2 * hVal + 2 * hVal)
      (c.pull g X - g X - (c.pullToro Mer.refG X - Mer.refG X)) := by
  have a := effect hc hx (show Price _ (g X - Mer.refG X) from h.close hx)
  rw [map_sub, sub_sub_sub_comm] at a
  rw [c.pull_toro (h.toric hx) (fun t => h.toric ((kBelt_shiftT t).mpr hx))]
  exact a

lemma Ingot.change [KerrK.Theory] [Cal.ZoomTheory] [ArcTheory]
    (h : Ingot θ g) (hc : Screw.Close (2 * hVal) c 1) (hx : X ∈ mantle) :
    Fine.Change g (c.pull g) X := by
  let F := fun Y => c.pullToro Mer.refG Y - Mer.refG Y
  have k := mantle_belt hx
  have p {Y} (hy : Y ∈ kBelt) : Price (2 * hVal) (F Y) := by
    simpa only [zero_add] using! effect hc hy (price_ref hy)
  have dx := deviation h hc k
  change Price _ (_ - F X) at dx
  refine ⟨(h.good.pull (Screw.Theory.mild (by price []) hc)).hol hx, by zprice [dx, p k], ?_⟩
  intro Y hy
  have y := disc_anti (show 0 ≤ DVal by price []) hy
  have f : Hol F (disc 0 X) :=
    let r := (Screw.Theory.hol_roll c).mono (Set.subset_univ (disc 0 X))
    ((r.transposeZ.mul (hol_ref k)).mul r).sub (hol_ref k)
  have m := f.price_sub_disc (fun _ d => p (kBelt_disc k d)) y mem_disc_self
    (mem_disc.mp hy).price
  have dy := deviation h hc (kBelt_disc k y)
  change Price _ (_ - F Y) at dy
  rw [← sub_add_sub_cancel _ (F Y), ← sub_add_sub_cancel (F Y) (F X)]
  zprice [dy, m, dx]

end

open Stage
variable [Loop] [Loop.Layout]

local notation "belt" => Belt.base

variable {l : Lane}

section
variable [Atlas.Geometry] [AxK.Theory]

lemma Good.ship [Cal.ZoomTheory] (h : Good g) (l : Lane) : Ship l g where
  symmetries :=
    ⟨fun hx => (h.metric (Fine.area_mantle hx)).isSymm,
     fun hx => h.toric (Fine.area_mantle hx),
     fun hx => h.rev (Fine.area_mantle hx)⟩
  vacuum hx := h.vacuum (Fine.area_mantle hx)
  cart :=
    ⟨h.lifts.mono (fun _ => Fine.area_mantle),
     fun _ hx => (h.hol (Fine.area_mantle hx)).mono (disc_anti (by price []))⟩

lemma Good.twist [ArcTheory] [ElemTheory] [IntegrationTheory] [AxisTwistTheory]
    (h : Good g) (l : Lane) : NoTwist l g :=
  fun _ hx => h.circular (mantle_crown (Fine.area_mantle hx))

lemma Ingot.hess [Ridge.Valid] [ArcTheory] [ElemTheory] [KerrK.Theory] [TransferTheory]
    (h : Ingot θ g) (l : Lane) {g' : KFieldM}
    (hc : ∀ X ∈ mantle, Fine.Change g g' X) : HessCart l g' := by
  intro X hx j hj v hv
  obtain ⟨P, p, rfl⟩ := Fine.visit hx
  exact Fine.controlled p h (hc _ p.mantle) hj hv

end

/-! ## Regularity on the box -/

open Round.Frame
variable {z : KV 2}

def seat (l : Lane) (z : KV 2) := Mer.atX ((belt l).x z)

lemma seat_ok (hz : z ∈ (belt l).box) : Fine.Station (seat l z) :=
  Fine.in_box hz (bot2_stack2 ..)

lemma low_x (hz : z ∈ (belt l).box) (j) : Low DVal ((belt l).x z - loc j) := by
  simpa only [seat, Mer.atX, bot2_stack2] using (seat_ok hz).low j

omit [Loop.Layout] in
lemma seat_disc {y} (hy : y ∈ disc 0 z) :
    seat l y ∈ disc DVal (seat l z) := by
  have h : High DVal ((belt l).x y - (belt l).x z) := by
    rw [Belt.x, Belt.x, add_sub_add_left_eq_sub, ← smul_sub]
    change High _ ((DZ * _) • _)
    zprice [mem_disc.mp hy]
  apply high_pi_iff.mpr
  intro i; fin_cases i
  · change High _ (0 - (0 : K)); simp
  · change High _ (0 - (0 : K)); simp
  · exact h.apply 0
  · exact h.apply 1

omit [Loop.Layout] in
lemma hol_seat (l : Lane) : Hol (seat l) Set.univ := by
  have h : Hol (belt l).x Set.univ :=
    (Hol.const _).add ((Hol.const _).smul Hol.id)
  apply hol_pi_iff.mpr
  intro i; fin_cases i
  · exact Hol.const _
  · exact Hol.const _
  · exact h.apply 0
  · exact h.apply 1

variable [Atlas.Geometry] [AxK.Theory]
open Atlas.Geometry

omit [AxK.Theory] in
lemma reach (hz : z ∈ (belt l).box) {y} (hy : y ∈ disc 0 z) :
    Atlas.chart (seat l y) ∈ disc DVal (Atlas.chart (seat l z)) :=
  (chart_disc (by price []) (seat_ok hz).domain).mapsTo (seat_disc hy)

lemma Good.hol_met (h : Good g) (hz : z ∈ (belt l).box) :
    Hol ((belt l).met g) (disc 0 z) := by
  have d := (seat_ok hz).domain
  have m : Set.MapsTo (seat l) (disc 0 z) (disc 0 (seat l z)) :=
    fun _ hy => disc_anti (by price []) (seat_disc hy)
  have b := (hol_seat l).mono (Set.subset_univ (disc 0 z))
  have j := (chartJac_hol d).comp b m
  have a := (h.hol (seat_ok hz).mantle).comp ((chart_hol d).comp b m) (fun _ => reach hz)
  rw [funext (met_eq l g)]
  exact ((Hol.const _).mul ((j.transposeZ.mul a).mul j)).mul (.const _)

variable [ArcTheory]

lemma Good.lifts_met (h : Good g) (l : Lane) :
    LiftsOn ((belt l).met g) (belt l).box := by
  have m : Set.MapsTo (seat l) (belt l).box Atlas.domain := fun _ hz => (seat_ok hz).domain
  have b : LiftsOn (seat l) (belt l).box :=
    (hol_seat l).lifts_univ.mono (Set.subset_univ _)
  have j := chartJac_lifts.comp b m
  have a := h.lifts.comp (chart_lifts.comp b m) (fun _ hz => (seat_ok hz).mantle)
  rw [funext (met_eq l g)]
  exact ((LiftsOn.const _).mul (((t_lifts j).mul a).mul j)).mul (.const _)

lemma Good.weld (h : Good g) (l : Lane) : Weld l g (s 279) :=
  ⟨h.lifts_met l, fun _ hz => (h.hol_met hz).mono (disc_anti (by price []))⟩

variable [KerrK.Theory]

omit [ArcTheory] [AxK.Theory] in
lemma Ingot.met_price (h : Ingot θ g) (hz : z ∈ (belt l).box) :
    Price 0 ((belt l).met g z) := by
  rw [met_eq]
  exact drag_price transfer_price (drag_price
    (chartJac_limited (seat_ok hz).domain).price (h.price (seat_ok hz).belt))

section
variable {f : KV 2 → KFieldM}
  (h : ∀ t ∈ knobs, Ingot t (f t))
  (hf : ∀ X ∈ kBelt, Hol (fun t => f t X) knobs)

include hf

omit [KerrK.Theory] [ArcTheory] in
lemma vary (hz : z ∈ (belt l).box) {y} (hy : y ∈ disc 0 z) :
    Hol (fun t => slab l (f t) y) knobs :=
  let p := hf _ (mantle_belt (mantle_open (seat_ok hz).mantle (reach hz hy)))
  ((Hol.const _).mul p).mul (.const _)

include h in
lemma joint (l : Lane) :
    Adapted (s 279) (knobs ×ˢ (belt l).box) (fun x => (belt l).met (f x.1) x.2) := by
  have j {z} (hz : z ∈ (belt l).box) {y} (hy : y ∈ disc 0 z) :
      Hol (fun t => (belt l).met (f t) y) knobs := by
    simp only [met_eq]
    exact ((Hol.const _).mul (vary hf hz hy)).mul (.const _)
  constructor
  · exact liftsOn_disc_prod (f := fun t => (belt l).met (f t))
      (fun _ hz => j hz mem_disc_self)
      (fun _ ht => ⟨0, fun _ => (h _ ht).met_price⟩)
      (fun _ ht => (h _ ht).good.lifts_met l)
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  suffices Hol (fun x => (belt l).met (f x.1) x.2) (knobs ×ˢ disc 0 z) by
    apply this.mono
    intro y hy
    exact ⟨disc_subset ht (disc_anti (by price []) (mem_disc.mp hy).fst),
      disc_anti (by price []) (mem_disc.mp hy).snd⟩
  exact hol_prod (fun _ ht => (h _ ht).good.hol_met hz) (fun _ => j hz)

omit [KerrK.Theory] in
lemma boost_reg [Ridge.Valid] [TransferTheory] :
    Adapted (s 279) knobs
      (fun t => (choose .main t (f t)).fiber (belt .main)) := by
  have b := probe_box .main
  have p := fiber_hol ((vary hf b mem_disc_self).entryZ 0 0)
    (fun j => (low_x b j).ne_zero)
  exact ⟨p.lifts_disc, fun _ ht => p.mono
    (fun _ hy => disc_subset ht (disc_anti (by price []) hy))⟩

end

/-! ## Precise estimates -/

variable [TransferTheory] [Ridge.Valid]

section
omit [ArcTheory] [AxK.Theory] [KerrK.Theory]

lemma Ingot.measured (h : Ingot θ g) {u : KV 2} {r : ℝ} (hu : Shadows u 0)
    (hr : r ≤ s 290) (hm : Price r (goal θ - goal (mark l u))) :
    Measured l u g r := by
  obtain ⟨M, C, a⟩ := h.ink
  have p : Price r (M - goal (mark l u)) := by
    rw [← sub_add_sub_cancel _ (goal θ)]
    exact (a.strength.mono hr).add hm
  apply Frame.measured hu (by price [hr]) (fun _ hz j => (low_x hz j).ne_zero)
    p (C 0 0) (price_matrix_iff.mp a.constant 0 0)
  intro z hz x
  constructor
  · have s := seat_ok hz
    have k := drag_price (chartJac_limited s.domain).price (h.close s.belt)
    rw [map_sub, drag_apply, drag_apply, metric_chart s.domain] at k
    exact k
  · have m := a.model ((x_price hz).mono (by price [])) (low_x hz)
    have e : bar M x = Soft.logModel M x 0 0 := by
      rw [bar, Soft.logModel, Matrix.sum_apply]
      rfl
    rw [e]
    exact price_matrix_iff.mp m 0 0

lemma Ingot.main (h : Ingot θ g) : Measured .main θ g (s 290) :=
  h.measured (Shadows.zero.on_disc (disc_anti (by price []) h.tuned)) le_rfl
    (by rw [mark, ite_eq_left rfl, sub_self]; exact .zero)

end

/-! ## Providers -/

variable [Radii.Spec] [RawFamily] [KRespond] [RawVac.Theory] [Soft.World]
  [LightTheory] [SlideTheory] [Cal.ZoomTheory]
  [AxisTwistTheory] [IntegrationTheory] [ElemTheory]

@[instance_reducible] public def makeGold : Gold where
  g := naked
  boost t := choose .main t (naked t)
  ship ht := (ingot ht).good.ship _
  ore ht := (ingot ht).main.ore (by price []) (by price [])
  twist ht := (ingot ht).good.twist _
  hess ht := (ingot ht).hess _ fun _ hx =>
    ⟨(ingot ht).good.hol hx, by rw [sub_self]; exact .zero, by simp⟩
  joint := joint (fun _ => ingot) (fun _ => hol_family) _
  boost_reg := boost_reg (fun _ => hol_family)

section
attribute [local instance] makeGold

public theorem makeConcord : Concord := ⟨rfl⟩

public theorem makeDense : Gold.Dense where
  zero ht hz := ((ingot ht).main.close hz).mono (by price [])
  affine ht :=
    let ⟨c, hc⟩ := (ingot ht).main.affine
    ⟨c, fun z hz => (hc z hz).mono (by price [])⟩

end

variable [Gold] [Tuned] [Screw.Theory]

omit [Loop.Layout] [Atlas.Geometry] [AxK.Theory] [ArcTheory] [KerrK.Theory] [TransferTheory]
  [Soft.World] [LightTheory] [SlideTheory] [Cal.ZoomTheory] [AxisTwistTheory]
  [IntegrationTheory] [ElemTheory] [Screw.Theory] in
lemma axle_small (i) : Screw.Close (2 * hVal) (axle Tuned.θ i) 1 :=
  cog_close i ((quality Tuned.tuned).detune i)

def privateG (i) := (axle Tuned.θ i).pull (naked Tuned.θ)

omit [Loop.Layout] [ArcTheory] [KerrK.Theory] [TransferTheory]
  [AxisTwistTheory] [IntegrationTheory] [ElemTheory] in
lemma private_good (i) : Good (privateG i) :=
  (ingot Tuned.tuned).good.pull (Screw.Theory.mild (by price []) (axle_small i))

@[instance_reducible] public def makeDisk : DiskBase where
  g := privateG
  boost i := choose (.disk i) 0 (privateG i)
  ship i := (private_good i).ship _
  weld i := (private_good i).weld _
  ore i := by
    have m : Price (s 286) (goal Tuned.θ - goal (mark (.disk i) 0)) := by
      rw [mark, ite_self, goal_zero]
      exact (goal_price (by price []) Tuned.θ_price).mono (by price [])
    have a := (ingot Tuned.tuned).measured Shadows.zero (by price []) m
    exact (a.pull (by price []) _ (axle_small i)).ore (by price []) (by price [])
  twist i := (private_good i).twist _
  hess i :=
    let h := ingot Tuned.tuned
    h.hess _ (fun _ => h.change (axle_small i))

attribute [local instance] makeDisk

public theorem makeLock : Lock := ⟨fun _ => rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Round.makeGold
  SmoothBranching.ADS.Ext.T.Round.makeConcord
  SmoothBranching.ADS.Ext.T.Round.makeDense
  SmoothBranching.ADS.Ext.T.Round.makeDisk
  SmoothBranching.ADS.Ext.T.Round.makeLock

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
