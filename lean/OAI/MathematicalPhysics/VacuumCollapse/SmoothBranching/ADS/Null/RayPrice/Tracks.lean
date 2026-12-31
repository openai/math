module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Eye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glaze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump

/-!
# Geometry of the rays

Here rays on short intervals, used for ADS Xray kernel estimates, are extended to global rays.

Main tools:

* Derivative and speed control of their positions and directions.
* Pivot estimate. For two rays on short intervals, even asynchronous, one can
  select a pivot time so that (distance between directions) times (time distance
  to the pivot) is controlled by cyclic spacetime separation. This is via short-leg
  ray occupancy and the time periodicity of the geometry.

The resulting inverse-distance-to-pivot loss is only logarithmic in our applications.
We also apply this to a ray and its mirror to control sign variation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix DecArith RealArith Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Null.Diag WGeo Glaze Leak

namespace RailPrices
open scoped Ultra.Auction

@[scoped price_rule dist]
lemma nonneg (E : Type*) (_ : Dist E) (x y : E) [PseudoMetricSpace E] :
    0 ≤ @dist E PseudoMetricSpace.toDist x y := dist_nonneg

@[scoped price_rule cdist]
lemma cd [Period] (x y : ESU) :
    cdist x y = max (arc x.1 y.1) (dist x.2 y.2) ∧ 0 ≤ cdist x y :=
  ⟨rfl, dist_nonneg.trans (le_max_right ..)⟩

end RailPrices

open scoped RailPrices

/-! ## Tracks

Global ray tracks with normalized directions.
-/

structure Rail where
  x : ℝ → S3
  a : ℝ → S2

namespace Rail

def y (p : Rail) (t : ℝ) : ESU := (t, p.x t)

def start (p : Rail) (t : ℝ) : Ray.Point :=
  (p.x t, (p.a t).1)

def Follows (p : Rail) (g : Ray.Metric) : Prop :=
  ∀ s t, ∃ r : ℝ, 0 < r ∧
    Ray.flow g .pos s t (p.start s) = (p.x t, r • (p.a t).1)

def fromPoint (g : Ray.Metric) (s : ℝ) (P : Ray.Point) : Rail where
  x t := (Ray.flow g .pos s t P).1
  a t := sph.toSph (Ray.flow g .pos s t P).2

lemma ne (p : Rail) (t) : (p.start t).2 ≠ 0 :=
  sph.incl_ne_zero _

lemma unit (p : Rail) (t) : rad (p.start t).2 = 1 :=
  sph.rad_incl _

variable [Ray.FlowTheory] {g : Ray.Metric} {p : Rail}

lemma follows_fromPoint (hg : Ray.Good g) (s) {P : Ray.Point} (h : P.2 ≠ 0) :
    (fromPoint g s P).Follows g := by
  let p := fromPoint g s P
  let q (t) := Ray.flow g .pos s t P
  let r (t) := rad (q t).2
  have hr (t) : 0 < r t := rad_pos_iff.mpr (hg.flow_ne .pos s t h)
  have he (t) : r t • (p.a t).1 = (q t).2 :=
    sph.rad_smul_incl_toSph _
  intro t u
  change ∃ a : ℝ, 0 < a ∧ Ray.flow g .pos t u (p.start t) = (p.x u, a • (p.a u).1)
  have hr' := inv_pos.mpr (hr t)
  refine ⟨_, mul_pos hr' (hr u), ?_⟩
  have he' : p.start t = ((q t).1, (r t)⁻¹ • (q t).2) := by
    rw [← he, inv_smul_smul₀ (hr t).ne']
    rfl
  rw [he', hg.flow_smul .pos t u (hg.flow_ne .pos s t h) hr',
    hg.flow_comp .pos s t u h, mul_smul, he]
  rfl

def raw (p : Rail) (g : Ray.Metric) (t : ℝ) :=
  Ray.field g .pos t (Ray.pack (p.start t))

omit [Ray.FlowTheory] in
lemma vel (p : Rail) (hg : Ray.Good g) (t) :
    (p.raw g t).1 = Ray.frame (p.x t).1 (space (rootRay (g (p.y t)) .pos (p.a t).1)) := by
  rw [raw, hg.field_velocity .pos t (Ray.pack_valid (p.ne t))]
  rw [show (t, (Ray.pack (p.start t)).1) = Ray.incl (p.y t) from rfl, Ray.lift_incl]
  rfl

namespace Follows

omit [Ray.FlowTheory] in
lemma pos (h : p.Follows g) (s t) : (Ray.flow g .pos s t (p.start s)).1 = p.x t := by
  obtain ⟨_, _, h⟩ := h s t
  rw [h]

lemma dx (h : p.Follows g) (hg : Ray.Good g) (t) :
    HasDerivAt (fun s => (p.x s).1) (p.raw g t).1 t := by
  have d := hg.flow_fst_deriv .pos t t (p.ne t)
  rw [hg.flow_self .pos t (p.ne t)] at d
  simp only [h.pos] at d
  exact d

lemma da (h : p.Follows g) (hg : Ray.Good g) (t) :
    HasDerivAt (fun s => (p.a s).1)
      (fderiv ℝ dir (p.a t).1 (p.raw g t).2) t := by
  have hd := hg.flow_snd_deriv .pos t t (p.ne t)
  have hd' := ((contDiffAt_dir (k := 1) (hg.flow_ne .pos t t (p.ne t))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t hd
  rw [hg.flow_self .pos t (p.ne t)] at hd'
  apply hd'.congr_of_eventuallyEq
  refine Eventually.of_forall fun u => ?_
  obtain ⟨r, r0, he⟩ := h t u
  rw [Function.comp_apply, he, dir_smul r0]
  exact (dir_eq (sph.rad_incl _)).symm

lemma cont_x (h : p.Follows g) (hg : Ray.Good g) : Continuous p.x :=
  continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun t =>
    (h.dx hg t).continuousAt)

lemma cont_y (h : p.Follows g) (hg : Ray.Good g) : Continuous p.y :=
  continuous_id.prodMk (h.cont_x hg)

lemma cont_a (h : p.Follows g) (hg : Ray.Good g) : Continuous p.a :=
  continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun t =>
    (h.da hg t).continuousAt)

end Follows

def mirror (p : Rail) : Rail where
  x t := S3.mirror (p.x t)
  a t := sph.toSph (Ray.mirror (p.start t)).2

def turn (p : Rail) (e : Event) := if e.flip then p.mirror else p

omit [Ray.FlowTheory] in
lemma turn_y (p : Rail) (e : Event) (t) :
    (p.turn e).y t = e.turn (p.y t) := by
  unfold turn Event.turn
  split <;> rfl

omit [Ray.FlowTheory] in
lemma turn_a (p : Rail) (e : Event) (t) :
    (p.turn e).a t = e.turnAngle (p.y t) (p.a t) := by
  unfold turn Event.turnAngle
  split <;> rfl

def Even (g : Ray.Metric) : Prop :=
  ∀ x, (ESU.mirrorRot x)ᵀ * g (ESU.mirror x) * ESU.mirrorRot x = g x

omit [Ray.FlowTheory] in
lemma mirror_a (p : Rail) (t) :
    (p.mirror.a t).1 = -S3.rotate (p.x t)⁻¹ *ᵥ (p.a t).1 := by
  have hr : rad (-S3.rotate (p.x t)⁻¹ *ᵥ (p.a t).1) = 1 := by
    rw [neg_mulVec, rad_neg, S3.rotate_rad]
    exact p.unit t
  exact congrArg Subtype.val (sph.toSph_incl (n := 2) ⟨_, rad_eq_one.mp hr⟩)

lemma Follows.mirror [Ray.GaugeTheory] (h : p.Follows g) (hg : Ray.Good g) (he : Even g) :
    p.mirror.Follows g := by
  intro s t
  obtain ⟨r, r0, h⟩ := h s t
  refine ⟨r, r0, ?_⟩
  have e : p.mirror.start s = Ray.mirror (p.start s) :=
    Prod.ext rfl (p.mirror_a s)
  rw [e, hg.flow_mirror hg he .pos s t (p.ne s), h, mirror_a]
  exact Prod.ext rfl (mulVec_smul (-S3.rotate (p.x t)⁻¹) r (p.a t).1)

lemma Follows.turn [Ray.GaugeTheory] (h : p.Follows g) (hg : Ray.Good g) (he : Even g)
    (e : Event) : (p.turn e).Follows g := by
  unfold Rail.turn
  split
  · exact h.mirror hg he
  · exact h

def retime (p : Rail) (c : ℝ) : Rail := ⟨fun t => p.x (t+c), fun t => p.a (t+c)⟩

lemma Follows.retime (h : p.Follows g) (hg : Ray.Good g) {c : ℝ}
    (he : ∀ t q, g (t, q) = g (t+c, q)) :
    (p.retime c).Follows g := by
  intro s t
  rw [hg.flow_shift hg .pos s t c ((p.retime c).ne s) (fun u _ => he u)]
  exact h _ _

end Rail

lemma Rail.Follows.diff [Ray.FlowTheory] {p : Rail} {g : Ray.Metric}
    (h : p.Follows g) (hg : Ray.Good g) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t} {f : ESU → E} {k : ℕ∞ω} (hf : CmAt ESU k f (p.y t)) (hk : k ≠ 0) :
    DifferentiableAt ℝ (fun s => f (p.y s)) t := by
  refine (((Ray.cd_lift_incl hf).differentiableAt hk).comp
    (f := fun s => Ray.incl (p.y s)) _
    (differentiableAt_id.prodMk (h.dx hg t).differentiableAt)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun s => (Ray.lift_incl ..).symm

/-! ## The Glaze ray data -/

section Tip

variable [StagePt] [KitPt]

def tip (y : ESU) (a : S2) : Tip :=
  ⟨y, RayBG.actual.solder y, RayBG.actual.cov y a, RayBG.actual.dir y a⟩

def Rail.tip (p : Rail) (t : ℝ) := RayPrice.tip (p.y t) (p.a t)

lemma tip_on (y : ESU) (a : S2) : On RayBG.actual.solder (tip y a) :=
  ⟨rfl, .pos, a.1, sph.rad_incl a, rfl, rfl⟩

lemma Rail.Follows.advances [Ray.FlowTheory] [TieSym] {p : Rail}
    (h : p.Follows bothMetric) (hg : Ray.Good bothMetric) (t)
    (hs : Cm ESU 2 RayBG.actual.solder)
    (hc : ContDiffAt ℝ 1 coneData (RayBG.actual.solder (p.y t), (p.a t).1)) :
    Advances p.tip t := by
  refine ⟨hasDerivAt_id _, ?_, ?_⟩
  · have hx := h.dx hg t
    rw [Rail.vel p hg] at hx
    exact hx
  · have hd := h.diff hg (hs (p.y t)) (by decide)
    exact hd.prodMk (((hc.differentiableAt one_ne_zero).comp
      (f := fun x => (RayBG.actual.solder (p.y x), (p.a x).1)) t
      (hd.prodMk (h.da hg t).differentiableAt)).fst)

end Tip

section

variable [Request] [Design] [Scene] [Stage] [Kit] [TieSym]

/-- Geometric input estimates. -/
structure Geometry : Prop where
  good : Ev (Ray.Good bothMetric)
  even : Ev (Rail.Even bothMetric)
  per : Ev (Per bothMetric)
  short : ∃ C : ℝ, 0 < C ∧ Ev (Ray.Estimates bothMetric 1 2 1 1 C (1/100))
  aligned : Ev (Leak.Rays.Aligned bothMetric)
  cm : Ev (Cm ESU 2 RayBG.actual.solder)
  beam : BeamLip .actual

section

variable [Yard] [Soft.Geo.Match]

omit [Kit] [TieSym] in
lemma both_eq : Ev (bothMetric = Yard.dome) :=
  Soft.Geo.Match.both.mono fun h => funext h

theorem geometry [Ray.ShortTheory] [YardOK] [Leak.Rays.RayShape] [StageCost] [StageDuo]
    [KitSym] [TieSymOK] [ReflectionAPI]
    (h : Ray.Close Yard.dome) : Geometry where
  good := by
    filter_upwards [h.good, both_eq] with i hg he using he.symm ▸ hg
  even := by
    filter_upwards [YardOK.setup, both_eq] with i hg he
    rw [he]
    exact hg.circ.mirror
  per := per_both.mono fun hp y => by unfold bothMetric; rw [hp]
  short := by
    obtain ⟨C, hC, hs⟩ := h.short 2 1 1 zero_lt_one
    refine ⟨C, hC, ?_⟩
    filter_upwards [both_eq, hs (1/100) (by norm_num)] with i he hb using he.symm ▸ hb
  aligned := Leak.Rays.RayShape.align
  cm := StageDuo.cm
  beam := beam_actual

end

section Lip
omit [Request] [Design] [Scene] [Stage] [Kit] [TieSym]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (ℝ → E)}

lemma lip_to_deriv {r : Hy ℝ} (h : ∀ x y : Hy ℝ, dist (f x) (f y) ≲ r * dist x y) (t : Hy ℝ) :
    ‖deriv f t‖ ≲ r := by
  obtain ⟨C, hC, hu⟩ := uniformizeBound (fun _ : ℝ × ℝ => True)
    (fun p => dist (f p.1) (f p.2)) (fun p => r * dist p.1 p.2)
    (fun p _ => h p.1 p.2)
  have : Ev (‖deriv f t‖ ≤ C * |r|) := by
    filter_upwards [hu] with i hu
    refine norm_deriv_le_of_lipschitz (C := ⟨_, mul_nonneg hC.le (abs_nonneg r)⟩)
      (lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_)
    change _ ≤ C * |r| * dist x y
    simpa only [abs_mul, abs_of_nonneg dist_nonneg, ← mul_assoc] using hu (x, y) trivial
  vgrow [this]

lemma deriv_to_lip (hd : Ev (Differentiable ℝ f)) (h : ∀ x : Hy ℝ, ‖deriv f x‖ ≲ 1)
    (s t : Hy ℝ) : dist (f s) (f t) ≲ dist s t := by
  obtain ⟨C, _, hu⟩ := uniformizeBound (fun _ => True)
    (fun x => ‖deriv f x‖) (fun _ => 1) (fun x _ => h x)
  have : Ev (dist (f s) (f t) ≤ C * dist s t) := by
    filter_upwards [hu, hd] with i hu hd
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_univ).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hd x) (fun x _ => by simpa using hu x trivial) (mem_univ t) (mem_univ s)
  vgrow [this]

end Lip

/-- A ray, as needed for prices. -/
structure Riding (p : Hy Rail) : Prop where
  geom : Geometry
  follows : Ev (p.Follows bothMetric)

namespace Riding

variable [Ray.FlowTheory] {p q : Hy Rail} (hp : Riding p)
include hp

lemma mirror [Ray.GaugeTheory] : Riding p.mirror := by
  refine ⟨hp.geom, ?_⟩
  filter_upwards [hp.geom.good, hp.geom.even, hp.follows] with i g e h using h.mirror g e

lemma turn [Ray.GaugeTheory] (e : Hy Event) : Riding (p.turn e) := by
  refine ⟨hp.geom, ?_⟩
  filter_upwards [hp.geom.good, hp.geom.even, hp.follows] with i g e h using h.turn g e _

lemma advances : Ev (∀ t, Advances p.tip t) := by
  rw [ev_forall]
  intro t
  filter_upwards [hp.geom.good, hp.geom.cm, hp.follows,
    (hp.geom.beam.cone (p.y t) (p.a t)).cd]
    with i g c h j using h.advances g _ c j

omit hp [Request] [Design] [Scene] [Stage] [Kit] [TieSym] in
private lemma speed_start {g : Ray.Metric} (hg : Ray.Good g) (p : Rail) (t : ℝ) :
    Ray.speed g .pos (t, t, Ray.pack (p.start t)) = p.raw g t := by
  unfold Ray.speed Ray.joint Rail.raw
  rw [Ray.liftFlow_pack, hg.flow_self .pos t (p.ne t)]

lemma raw_size (t : Hy ℝ) : ‖p.raw bothMetric t‖ ≲ 1 := by
  obtain ⟨C, _, hC⟩ := hp.geom.short
  have : Ev (‖p.raw bothMetric t‖ ≤ C) := by
    filter_upwards [hC, hp.geom.good] with i hC g
    rw [← speed_start g]
    exact (hC.speed _).norm ⟨by simp, Ray.band_pack (p.unit t)⟩
  ugrow [this]

lemma raw_dist (q : Hy Rail) (t : Hy ℝ) :
    dist (p.raw bothMetric t) (q.raw bothMetric t) ≲
      dist (p.x t) (q.x t) + dist (p.a t) (q.a t) := by
  obtain ⟨C, _, hC⟩ := hp.geom.short
  have : Ev (dist (p.raw bothMetric t) (q.raw bothMetric t) ≤
      C * max (dist (p.x t) (q.x t)) (dist (p.a t) (q.a t))) := by
    filter_upwards [hC, hp.geom.good] with i hC g
    have h := (hC.speed .pos).leg_lip (a := t) (b := t) (by simp)
      (Ray.band_pack (p.unit t)) (Ray.band_pack (q.unit t))
    rw [speed_start g, speed_start g, Ray.pack_dist] at h
    exact h
  price [this]

lemma x_lip (s t : Hy ℝ) : dist (p.x s) (p.x t) ≲ dist s t := by
  apply deriv_to_lip (f := fun s => (p.x s).1) _ _ s t
  · filter_upwards [hp.geom.good, hp.follows] with i g h using
      fun r => (h.dx g r).differentiableAt
  · intro r
    have : Ev (deriv (fun s => (p.x s).1) r = (p.raw bothMetric r).1) := by
      filter_upwards [hp.geom.good, hp.follows] with i g h using (h.dx g _).deriv
    vgrow [this, hp.raw_size r]

lemma a_lip (s t : Hy ℝ) : dist (p.a s) (p.a t) ≲ dist s t := by
  apply deriv_to_lip (f := fun s => (p.a s).1) _ _ s t
  · filter_upwards [hp.geom.good, hp.follows] with i g h using
      fun r => (h.da g r).differentiableAt
  · intro r
    obtain ⟨a, ha⟩ := exists_near_of_compactSpace (p.a r)
    have ht : Tame dir (p.a r).val :=
      ⟨a.1, ha.map continuous_subtype_val.continuousAt,
        contDiffAt_dir (sph.incl_ne_zero _)⟩
    have : Ev (deriv (fun s => (p.a s).1) r =
        fderiv ℝ dir (p.a r).1 (p.raw bothMetric r).2) := by
      filter_upwards [hp.geom.good, hp.follows] with i g h using (h.da g _).deriv
    vgrow [this, ht.fderiv_size, hp.raw_size r]

variable [GeoMetric]

lemma y_lip (s t : Hy ℝ) : cdist (p.y s) (p.y t) ≲ dist s t := by
  have : Ev (cdist (p.y s) (p.y t) ≤ max (dist s t) (dist (p.x s) (p.x t))) :=
    .of_forall (cdist_le_dist _ _)
  price [this, hp.x_lip s t]

lemma rate_size (t : Hy ℝ) : ‖rate p.tip t‖ ≲ 1 := by
  refine lip_to_deriv (f := fun s => ((p.tip s).e, (p.tip s).π)) ?_ _
  intro s u
  let hb := hp.geom.beam
  have he : dist (p.tip s).e (p.tip u).e ≲ cdist (p.y s) (p.y u) :=
    hb.solder_lip _ _
  have hd : dist (p.tip s).π (p.tip u).π ≲ cdist (p.y s) (p.y u) + dist (p.a s) (p.a u) :=
    hb.cov_lip _ _ _ _
  simp only [Prod.dist_eq]
  price [he, hd, hp.a_lip s u, hp.y_lip s u]

end Riding

end

/-! ## Two-ray geometry -/

def window (a : ℝ) := _root_.Metric.closedBall a ((1 : ℝ) / 10)

lemma narrow {a s t} (hs : s ∈ window a) (ht : t ∈ window a) : dist s t ≤ 2 :=
  (dist_triangle_right s t a).trans ((add_le_add hs ht).trans (by norm_num))

section
variable [Period]

/-- The shift from the first window to the second used to align near times. -/
def delay (a b : ℝ) : ℝ := fold (a-b) - (a-b)

lemma delay_eq (a b) : ∃ n : ℤ, delay a b = n • Period.len := by
  obtain ⟨n, e⟩ := exists_fold (a-b)
  exact ⟨n, by rw [delay, e, add_sub_cancel_left]⟩

lemma delay_dist {a b t s} (ht : t ∈ window a) (hs : s ∈ window b) :
    dist (t + delay a b) s ≤ 2 * arc t s := by
  change |t-a| ≤ 1/10 at ht
  change |s-b| ≤ 1/10 at hs
  have hs' : arc s b ≤ 1/10 := (arc_le ..).trans hs
  have ht' : arc a t ≤ 1/10 := (arc_comm ..).trans_le ((arc_le ..).trans ht)
  have h : |fold (a-b)| ≤ arc t s + 1/5 := by
    change arc a b ≤ _
    rarith [arc_triangle a t b, arc_triangle t s b, hs', ht']
  have h' : |t + delay a b - s| ≤ arc t s + 2/5 := by
    apply abs_le.mpr
    unfold delay
    constructor <;> rarith [(abs_le.mp ht).1, (abs_le.mp ht).2, (abs_le.mp hs).1, (abs_le.mp hs).2,
      (abs_le.mp h).1, (abs_le.mp h).2]
  rw [Real.dist_eq]
  rcases le_total (2/5) (arc t s) with h0 | h0
  · rarith [h', h0]
  have hlen : 2 ≤ Period.len := by
    unfold Period.len
    rarith [Period.valid, Real.two_le_pi, Real.pi_pos * Period.valid]
  have he : |t + delay a b - s| < Period.len / 2 := by rarith [h', h0, hlen]
  obtain ⟨n, hn⟩ := delay_eq a b
  rw [← fold_self he, hn, add_sub_right_comm, fold_add_zsmul, ← arc]
  rarith [arc_nonneg t s]

end

section

variable [Request] [Design] [Scene] [Stage] [Kit] [TieSym] [Ray.FlowTheory]

lemma Riding.retime {p : Hy Rail} (hp : Riding p) (a b : Hy ℝ) :
    Riding (p.retime (delay a b)) := by
  refine ⟨hp.geom, ?_⟩
  filter_upwards [hp.geom.good, hp.geom.per, hp.follows] with i hg per h
  refine h.retime hg fun t q => ?_
  obtain ⟨n, e⟩ := delay_eq a b
  rw [e]
  have : Function.Periodic (fun t => bothMetric (t, q)) Period.len := fun t => per (t, q)
  exact (this.zsmul n t).symm

variable {p q : Hy Rail} (hp : Riding p) (hq : Riding q)

include hp hq in
lemma pivot_sync (a : Hy ℝ) :
    Ev (∃ τ ∈ window a, ∀ t ∈ window a,
      dist τ t * dist (p.a t) (q.a t) ≤ 20 * dist (p.x t) (q.x t)) := by
  obtain ⟨C, _, hC⟩ := hp.geom.short
  filter_upwards [hp.geom.good, hC, hp.follows, hq.follows] with i hg hC p' q'
  have na : a ∈ window a := _root_.Metric.mem_closedBall_self (by norm_num)
  obtain ⟨τ, hτ, h⟩ := (isCompact_closedBall ..).exists_isMinOn ⟨a, na⟩
    ((p'.cont_x hg).dist (q'.cont_x hg)).continuousOn
  refine ⟨τ, hτ, fun t ht => ?_⟩
  have hl := (hC.occupancy hg .pos (a := t) (b := τ) (narrow hτ ht) (p.unit t) (q.unit t)).lower
  rw [p'.pos, q'.pos] at hl
  exact hl.trans (by
    change 10 * (dist (p.x t) (q.x t) + _) ≤ _
    have hmin : dist (p.x τ) (q.x τ) ≤ dist (p.x t) (q.x t) := h ht
    rarith [hmin])

/-- Pivot estimate for two windows. -/
structure Pivot (p q : Hy Rail) (a b τ : Hy ℝ) : Prop where
  mem : Ev (τ ∈ window a)
  angle {t s : Hy ℝ} (ht : Ev (t ∈ window a)) (hs : Ev (s ∈ window b)) :
    dist τ t * dist (p.a t) (q.a s) ≲ cdist (p.y t) (q.y s)

include hp hq in
theorem pivot (a b : Hy ℝ) : ∃ τ, Pivot p q a b τ := by
  obtain ⟨τ, h⟩ := ev_exists.mp (pivot_sync hp (hq.retime a b) a)
  refine ⟨τ, h.mono fun hi => hi.1, ?_⟩
  intro t s ht hs
  let u : Hy ℝ := t + delay a b
  have hx : Ev (
      dist τ t ≤ 2 ∧
      dist τ t * dist (p.a t) (q.a u) ≤ 20 * dist (p.x t) (q.x u) ∧
      dist u s ≤ 2 * arc t s ∧
      cdist (p.y t) (q.y s) = max (arc t s) (dist (p.x t) (q.x s)) ∧
      dist (p.a t) (q.a s) ≤ dist (p.a t) (q.a u) + dist (q.a u) (q.a s) ∧
      dist (p.x t) (q.x u) ≤ dist (p.x t) (q.x s) + dist (q.x u) (q.x s)) := by
    filter_upwards [ht, hs, h] with i ht hs h
    exact ⟨narrow h.1 ht, h.2 t ht, delay_dist ht hs, rfl,
      dist_triangle .., dist_triangle_right ..⟩
  price [hx, hq.a_lip u s, hq.x_lip u s]

variable {a b τ t s : Hy ℝ}

section
omit [Ray.FlowTheory]

include hp in
lemma Pivot.angle_dir (P : Pivot p q a b τ)
    (ht : Ev (t ∈ window a)) (hs : Ev (s ∈ window b)) :
    dist τ t * dist (p.tip t).n (q.tip s).n ≲ cdist (p.y t) (q.y s) := by
  have h : dist (p.tip t).n (q.tip s).n ≲
      cdist (p.y t) (q.y s) + dist (p.a t) (q.a s) :=
    hp.geom.beam.dir_lip _ _ _ _
  have : Ev (dist τ t ≤ 2) := by
    filter_upwards [P.mem, ht] with _ h₁ h₂ using narrow h₁ h₂
  price [this, h, P.angle ht hs]

omit [Stage] [Kit] [TieSym] in
lemma Pivot.turn [ReflectionAPI] (P : Pivot p q a b τ)
    {e : Hy Event} {C : ℝ} (he : Ev (Site C e)) :
    Pivot (p.turn e) (q.turn e) a b τ where
  mem := P.mem
  angle {t s} ht hs := by
    have : Ev (dist τ t ≤ 2 ∧ cdist (e.turn (p.y t)) (e.turn (q.y s)) =
        cdist (p.y t) (q.y s)) := by
      filter_upwards [P.mem, ht, he] with _ h₁ h₂ h₃ using ⟨narrow h₁ h₂, h₃.turn ..⟩
    simp only [Rail.turn_a, Rail.turn_y]
    price [this, turn_angle_lip e (p.y t) (q.y s) (p.a t) (q.a s), P.angle ht hs]

/-! ## Reflection as second ray -/

omit [Request] [Design] [Scene] [Stage] [Kit] [TieSym] in
lemma dist_mirror (x : S3) :
    dist x (S3.mirror x) ≤ 2 * |S3.z x| := by
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  refine Fin.lastCases ?_ fun i => ?_
  · change |S3.z x - S3.z (S3.mirror x)| ≤ _
    rw [S3.z_mirror, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · change |S3.xyz x i - S3.xyz (S3.mirror x) i| ≤ _
    rw [S3.xyz_mirror, sub_self, abs_zero]
    positivity

end

section
include hp

lemma Riding.dz (t : Hy ℝ) :
    Ev (HasDerivAt (ESU.z ∘ p.y) ((p.raw bothMetric t).1 3) t) := by
  filter_upwards [hp.geom.good, hp.follows] with i hg h using hasDerivAt_pi.mp (h.dx hg t) 3

lemma Riding.z_rate (t : Hy ℝ) : |deriv (ESU.z ∘ p.y) t| ≲ 1 := by
  have : Ev (deriv (ESU.z ∘ p.y) t = (p.raw bothMetric t).1 3) :=
    (hp.dz t).mono fun h => h.deriv
  vgrow [this, hp.raw_size t]

lemma Pivot.z_rate [Ray.GaugeTheory] (P : Pivot p p.mirror a a τ)
    (ht : Ev (t ∈ window a)) :
    dist τ t * |deriv (ESU.z ∘ p.y) t| ≲ |ESU.z (p.y t)| := by
  have h := hp.raw_dist p.mirror t
  have h' : Ev (|deriv (ESU.z ∘ p.y) t| ≤
      dist (p.raw bothMetric t) (p.mirror.raw bothMetric t)) := by
    filter_upwards [hp.dz t, hp.mirror.dz t] with i h h'
    have he : ESU.z ∘ p.mirror.y = -(ESU.z ∘ p.y) :=
      funext fun s => ESU.z_mirror (p.y s)
    rw [he] at h'
    rw [h.deriv, dist_eq_norm]
    refine le_trans ?_ (norm_fst_le _)
    refine le_trans ?_ (norm_le_pi_norm _ 3)
    change _ ≤ |(p.raw bothMetric t).1 3 - (p.mirror.raw bothMetric t).1 3|
    rw [h'.unique h.neg, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
  have hx : Ev (dist τ t ≤ 2 ∧
      dist (p.x t) (p.mirror.x t) ≤ 2 * |ESU.z (p.y t)| ∧
      cdist (p.y t) (p.mirror.y t) = dist (p.x t) (p.mirror.x t)) := by
    filter_upwards [P.mem, ht] with i hτ ht
    refine ⟨narrow hτ ht, dist_mirror _, ?_⟩
    change max (arc t t) _ = _
    rw [arc_self, max_eq_right dist_nonneg]
    rfl
  price [hx, h, h', P.angle ht ht]

end
end

/-! ## Following the signed weight

`active` is an open enlargement of its support.
-/

def spike (r τ t : ℝ) : ℝ := (r + dist τ t)⁻¹

lemma turn_center (e : Event) : e.turn e.center = e.tile.center := by
  unfold Event.center Event.turn
  split
  · exact ESU.mirror_mirror _
  · rfl

def Away (e : Event) : Prop := 0.1 ≤ |ESU.z e.center|

section
variable [Request] [Design] [Moment]

def active (e : Event) (y : ESU) : Prop :=
  cdist y e.center < 0.00001 * e.tile.R

variable {C : ℝ} {e : Event} (he : Site C e) {y : ESU}
include he

lemma active_source [StagePt] [KitPt] (hy : active e y) (a : S2) :
    source e.tile (tip (e.turn y) a) := by
  apply he.chart
  change cdist (e.turn y) e.tile.center ≤ _
  rw [← turn_center, he.turn]
  unfold active at hy
  darith [hy, he.hi]

lemma away_sign (ha : Away e) (hy : active e y) :
    hWall e.k < |ESU.z (e.turn y)| := by
  have hd : |ESU.z y - ESU.z e.center| ≤ cdist y e.center :=
    (norm_le_pi_norm (y.2.1 - e.center.2.1) 3).trans (le_max_right ..)
  rw [show |ESU.z (e.turn y)| = |ESU.z y| by
    unfold Event.turn
    split
    · rw [ESU.z_mirror, abs_neg]
    · rfl]
  unfold active at hy
  unfold Away at ha
  darith [(abs_le.mp (abs_abs_sub_abs_le_abs_sub (ESU.z y) (ESU.z e.center))).1,
    hd, ha, hy, he.hi, he.sign.wall.2]

variable [Horizon]

lemma active_of_weight (hw : e.weight y ≠ 0) : active e y := by
  unfold active
  darith [he.support hw, he.pos]

lemma signed_le (y) : |e.signed y| ≤ 1 := by
  rw [Event.signed, abs_mul, abs_of_nonneg (he.range _).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (he.range _).2).trans (he.sign.le _)

lemma signed_zero_near [GeoMetric] (hy : ¬active e y) :
    e.signed =ᶠ[𝓝 y] (fun _ => 0) := by
  have hd : 0.000001 * e.tile.R < cdist y e.center := by
    darith [not_lt.mp hy, he.pos]
  have hc : Continuous (fun z => cdist z e.center) :=
    continuous_cdist.comp (continuous_id.prodMk continuous_const)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hd)] with z hz
  have : e.weight z = 0 := by
    by_contra hn
    exact not_lt.mpr (he.support hn) hz
  rw [Event.signed, this, zero_mul]

def Rail.ribbon (p : Rail) (e : Event) := e.signed ∘ p.y

lemma ribbon_zero_near [GeoMetric] {p : Rail} (hp : Continuous p.y)
    {t} (ht : ¬active e (p.y t)) :
    p.ribbon e =ᶠ[𝓝 t] (fun _ => 0) :=
  (signed_zero_near he ht).comp_tendsto hp.continuousAt

end

open Classical in
def burst (e : Event) : ℝ := if Away e then 0 else 1

section

variable [Request] [Design] [Scene] [Stage] [Kit] [TieSym] [Ray.FlowTheory]
  [Ray.GaugeTheory] [GeoMetric] [Span] {p : Hy Rail}

variable {e : Hy Event} {C : ℝ} (hp : Riding p) (he : Ev (Site C e))
include hp he

omit [Ray.GaugeTheory] in
lemma Riding.weight (t : Hy ℝ) : Ev (DifferentiableAt ℝ (e.weight ∘ p.y) t) ∧
    |deriv (e.weight ∘ p.y) t| ≲ e.tile.R⁻¹ := by
  constructor
  · filter_upwards [hp.geom.good, hp.follows, he] with i hg h he
    exact h.diff hg (he.smooth _) (by decide)
  · refine lip_to_deriv (f := e.weight ∘ p.y) ?_ t
    intro x y
    have h : Ev (dist ((e.weight ∘ p.y) x) ((e.weight ∘ p.y) y) ≤
        C / e.tile.R * cdist (p.y x) (p.y y)) :=
      he.mono fun s => s.lip _ _
    price [h, hp.y_lip x y]

lemma Riding.ribbon_cost :
    ∃ τ : Hy ℝ, ∀ t : Hy ℝ,
      Ev (DifferentiableAt ℝ (p.ribbon e) t) ∧
      (Ev (t ∈ window e.center.1) →
        |deriv (p.ribbon e) t| ≲ e.tile.R⁻¹ + burst e * spike (hWall e.k) τ t) := by
  let q : Hy Rail := p.turn e
  have hq : Riding q := hp.turn e
  obtain ⟨τ, P⟩ := pivot hq hq.mirror e.center.1 e.center.1
  refine ⟨τ, fun t => ?_⟩
  let w : Hy (ℝ → ℝ) := e.weight ∘ p.y
  let f : Hy (ℝ → ℝ) := smoothSign e.k ∘ q.y
  have h : Ev (DifferentiableAt ℝ (p.ribbon e) t ∧
      |deriv (p.ribbon e) t| ≤ |deriv w t| + |w t * deriv f t| ∧
      (w t * deriv f t ≠ 0 →
        |w t * deriv f t| ≤ C / hWall e.k * |deriv (ESU.z ∘ q.y) t| ∧
        |ESU.z (q.y t)| ≤ hWall e.k ∧ burst e = 1)) := by
    filter_upwards [he, (hp.weight he t).1, hq.dz t] with i he dw dz
    have er : p.ribbon e = w * f := by
      funext s
      change e.signed (p.y s) = e.weight _ * smoothSign e.k ((p.turn e).y s)
      rw [Rail.turn_y]
      rfl
    obtain ⟨df, d, z⟩ := he.sign.deriv_bound dz.differentiableAt
    change DifferentiableAt ℝ f t at df
    change DifferentiableAt ℝ w t at dw
    rw [er, deriv_mul dw df]
    refine ⟨dw.mul df, (abs_add_le ..).trans (add_le_add_left ?_ _), fun hn => ?_⟩
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (he.sign.le _)
    · obtain ⟨nw, nf⟩ := mul_ne_zero_iff.mp hn
      have hz : |ESU.z (q.y t)| ≤ hWall e.k := le_of_not_gt (fun lt => nf (z lt))
      refine ⟨?_, hz, ?_⟩
      · rw [abs_mul]
        apply le_trans _ d
        exact mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (he.range _).1).trans_le
          (he.range _).2)
      · unfold q at hz
        rw [Rail.turn_y] at hz
        have ha : active e (p.y t) := active_of_weight he nw
        exact ite_eq_right (fun h => (not_lt.mpr hz) (away_sign he h ha))
  refine ⟨h.left, fun ht => ?_⟩
  have hb : Ev (0 ≤ burst e ∧ 0 < hWall e.k ∧ 0 < e.tile.R) := by
    filter_upwards [he] with i he
    exact ⟨by unfold burst; split <;> norm_num, he.sign.wall.1, he.pos⟩
  unfold spike
  price [h.right, hb, hq.z_rate t, P.z_rate hq ht, (hp.weight he t).2]

end

/-! ## Speed test -/

lemma radial_mvt {I : Set ℝ} (hI : Convex ℝ I) {q v : ℝ → V 4}
    (hd : ∀ s ∈ I, HasDerivAt q (v s) s) {r : ℝ} (h : ∀ s ∈ I, rad (v s) ≤ r)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    rad (q t - q s) ≤ r * |t-s| := by
  let A := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have eq (x : V 4) : rad x = ‖A x‖ := by
    rw [EuclideanSpace.norm_eq]
    change rad x = Real.sqrt (∑ i, ‖x i‖ ^ 2)
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [sq]
    rfl
  rw [eq, map_sub]
  exact hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (A.hasFDerivAt.comp_hasDerivAt t (hd t ht)).hasDerivWithinAt)
    (fun t ht => (eq _).symm.trans_le (h t ht)) hs ht

lemma width_le (x : ESU) : width x ≤ 2 := by
  have h : ‖S3.xyz x.2‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (norm_le_pi_norm x.2.1 i.castSucc).trans
      ((norm_le_rad _).trans (sph.rad_incl _).le)
  unfold width
  rarith [Real.abs_sin_le_one x.1, h]

def Fair (q : ℝ → S3) : Prop :=
  ∃ v : ℝ → V 4, (∀ t, HasDerivAt (fun t => (q t).1) (v t) t) ∧
    ∀ t, rad (v t) ≤ 1 + width (t, q t)

lemma Fair.stride {q : ℝ → S3} (h : Fair q) (t s : ℝ) :
    rad ((q t).1 - (q s).1) ≤ 3 * |t-s| :=
  let ⟨_, hd, hw⟩ := h
  radial_mvt convex_univ (fun t _ => hd t)
    (fun t _ => (hw t).trans (by rarith [width_le (t, q t)])) (mem_univ _) (mem_univ _)

lemma Fair.step {q : ℝ → S3} (h : Fair q) (t s : ℝ) :
    dist (q t) (q s) ≤ 3 * dist t s :=
  (norm_le_rad _).trans (h.stride ..)

lemma time_gap {S : LocalScale} {s t : ℝ} (hs : s ∈ S.time) (ht : t ∈ S.time) :
    |s - t| ≤ 0.002 * S.R :=
  (dist_triangle_right s t S.c.1).trans ((add_le_add hs ht).trans (by darith []))

variable [Request] [Design]

lemma Fair.speed [Moment] [Rays.Stripe] {q : ℝ → S3} (h : Fair q)
    {S : LocalScale} (pos : 0 < S.R) (near : width S.c ≤ 4 * S.R)
    {a : ℝ} (ha : a ∈ S.time) (da : dist (q a) S.c.2 ≤ 2 * S.R)
    (one : 1 ≤ N) {δ : ℝ} (hd : δ ≤ 1) :
    S.Speed q δ := by
  intro t ht s hs
  have slack : N⁻¹ ≤ N ^ (-δ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le one (by rarith [hd])
  split
  case isFalse =>
    exact (h.stride ..).trans (by
      rarith [abs_nonneg (t-s), ((inv_nonneg.mpr (zero_le_one.trans one)).trans slack) * pos.le])
  case isTrue small =>
    have w (u) (hu : u ∈ S.time) : width (u, q u) ≤ 10 * S.R := by
      have dx : cdist (u, q u) S.c ≤ 3 * S.R := by
        apply max_le ((arc_le ..).trans (hu.trans (by darith [pos])))
        refine (dist_triangle (q u) (q a) S.c.2).trans ?_
        have step : dist (q u) (q a) ≤ 3 * |u-a| := h.step u a
        darith [step, da, time_gap hu ha, pos]
      rarith [dx, near, (abs_le.mp (Rays.Stripe.width_dist (u, q u) S.c)).2]
    obtain ⟨_, hv, hr⟩ := h
    have cv : Convex ℝ S.time := convex_closedBall ..
    exact (radial_mvt cv (fun t _ => hv t) (r := 1 + 10 * S.R)
      (fun t ht => (hr t).trans (by rarith [w t ht])) ht hs).trans (by
      darith [mul_le_mul_of_nonneg_left (time_gap ht hs) pos.le,
        mul_le_mul_of_nonneg_left (small.trans slack) pos.le, sq_nonneg S.R])

lemma Riding.fair [Scene] [Stage] [Kit] [TieSym] [Ray.FlowTheory] {p : Hy Rail}
    (hp : Riding p) : Ev (Fair p.x) := by
  filter_upwards [hp.geom.good, hp.geom.aligned, hp.follows] with i hg ha h
  refine ⟨_, h.dx hg, fun t => ?_⟩
  rw [Rail.vel _ hg, Ray.rad_frame]
  exact ha.speed (p.y t) _ _ (p.ne t)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice
