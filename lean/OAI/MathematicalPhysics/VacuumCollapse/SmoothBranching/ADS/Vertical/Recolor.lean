module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Propagation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossPane
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Changing gauges at the wall

Continuations and local isometry extensions will use the same device:
between two local problems on the cylinder, integrate vertical Cartan
equations.

Here we develop local integration tools; in particular we show how to
change gauge from agreements at a cut plane. ODE uniqueness ensures
agreements over a short wall patch. This works also from anchors at
moving times, as needed to cross a possible point of non-Hausdorffness.

* `flow`, `unique`: local vertical ODE helpers
* `shoot`, `apply_shot`: from a nearby anchor time, solve, preserving
  the full wall relation if the cut prescriptions agree
* `recolor`: `Sweep.Gauge.RecolorAPI` (solution near an initial point)
* `cross`: continuing agreement to the tip of a spike
  (the agreement includes all strict causal predecessors).
  Here we first recolor to a common gauge, retaining the agreement
  on its original domain; then we use PEC propagation.

Related: through-pair identification continuation, which uses the same
ODE to *get* an overlap of this form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Vertical

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan CEFE Sweep
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-! ## Local ODE with uniform lifetimes -/

variable {k : ℕ∞ω} {p : V 4}

section Raster

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along each thread the pointwise ODE, with ambient regularity. -/
structure Sol (F : V 4 × E → E) (y : V 4 → E) (k : ℕ∞ω) (p : V 4) : Prop where
  eqn : HasDerivAt (fun t => y (tx t (sp p))) (F (p, y p)) (p 0)
  cd : ContDiffAt ℝ k y p
  field : ContDiffAt ℝ 1 F (p, y p)

variable {F : V 4 × E → E} {J I : Set ℝ} {a t : ℝ} {y : V 4 → E} {x : V 3}

lemma Sol.deriv (h : Sol F y k (tx t x)) :
    HasDerivAt (fun s => y (tx s x)) (F (tx t x, y (tx t x))) t := by
  simpa only [sp_tx, tx_zero] using h.eqn

lemma unique {z : ℝ → E} (hJ : IsPreconnected J)
    (hy : ∀ t ∈ J, Sol F y k (tx t x))
    (hz : ∀ t ∈ J, HasDerivAt z (F (tx t x, z t)) t)
    (ha : a ∈ J) (init : y (tx a x) = z a) :
    ∀ t ∈ J, y (tx t x) = z t := by
  let v : ℝ × E → E := fun q => F (tx q.1 x, q.2)
  have oy : (ode univ v).Sol (fun t => y (tx t x)) J :=
    fun _ ht => ⟨trivial, (hy _ ht).deriv.hasDerivWithinAt⟩
  have oz : (ode univ v).Sol z J := fun _ ht => ⟨trivial, (hz _ ht).hasDerivWithinAt⟩
  refine Evolution.induction_clopen hJ ha _ init ?_ ?_
  · intro t ht e
    have hv : ContDiffAt ℝ 1 v (t, y (tx t x)) :=
      (hy _ ht).field.comp (f := fun z : ℝ × E => (tx z.1 x, z.2)) (t, y (tx t x))
        ((contDiffAt_fst.tx contDiffAt_const).prodMk contDiffAt_snd)
    exact (OdeAt.of_contDiffAt hv).unique_local hJ oy oz ht e
  · exact fun t ht hf => isClosed_diagonal.mem_of_frequently_of_tendsto hf
      ((ode_continuousOn oy t ht).prodMk_nhds (ode_continuousOn oz t ht))

/-- Uniform short-time flow. We can start anywhere in the time
interval I with values prescribed on the cross-section through that
time. The spatial patch of the solution may depend on that data. -/
lemma flow [CompleteSpace E] (low : 1 ≤ k) (high : k ≤ ∞)
    {b : E} {P : V 4 → E → Prop}
    (h : ∀ᶠ z in 𝓝 (p, b), ContDiffAt ℝ k F z ∧ P z.1 z.2) :
    ∃ I : Set ℝ, p 0 ∈ I ∧ IsOpen I ∧ IsPreconnected I ∧
    ∃ R ∈ 𝓝 b, ∀ a ∈ I, ∀ g : V 3 → E,
      (∀ᶠ x in 𝓝 (sp p), ContDiffAt ℝ k g x) → g (sp p) ∈ R →
      ∃ y, ∀ᶠ x in 𝓝 (sp p), y (tx a x) = g x ∧
        ∀ t ∈ I, Sol F y k (tx t x) ∧ P (tx t x) (y (tx t x)) := by
  let A : ℝ × V 3 × E → V 4 × E := fun z => (tx z.1 z.2.1, z.2.2)
  let v : ℝ × V 3 × E → V 3 × E := fun z => (0, F (A z))
  have ca : ContDiff ℝ k A := (contDiff_fst.tx contDiff_snd.fst).prodMk contDiff_snd.snd
  have ta : Tendsto A (𝓝 (p 0, sp p, b)) (𝓝 (p, b)) := by
    simpa only [A, tx_sp] using ca.continuous.tendsto (p 0, sp p, b)
  obtain ⟨D, sub, op, hd⟩ := mem_nhds_iff.mp (ta.eventually h)
  have cv : ContDiffOn ℝ k v D :=
    fun _ hz => (contDiffAt_const.prodMk ((sub hz).1.comp _ ca.contDiffAt)).contDiffWithinAt
  let e := ode D v
  have good : e.Good := ode_good_of_contDiffOn op (cv.of_le low)
  have lives : (p 0, (sp p, b), p 0) ∈ e.flowSet := good.lives_refl hd
  obtain ⟨r, rpos, live⟩ := Metric.isOpen_iff.mp good.isOpen_flowSet _ lives
  let I := Metric.ball (p 0) r
  have convex : Convex ℝ I := convex_ball _ _
  refine ⟨I, Metric.mem_ball_self rpos, Metric.isOpen_ball, convex.isPreconnected,
    Metric.ball b r, Metric.ball_mem_nhds b rpos, ?_⟩
  intro a ha g cg gb
  let y (z : V 4) := (e.flow a (sp z, g (sp z)) (z 0)).2
  have ytx x t : y (tx t x) = (e.flow a (x, g x) t).2 := by simp only [y, sp_tx, tx_zero]
  refine ⟨y, ?_⟩
  filter_upwards [cg, Metric.ball_mem_nhds (sp p) rpos,
    cg.self_of_nhds.continuousAt (Metric.isOpen_ball.mem_nhds gb)] with x cx hx gx
  let z0 := (x, g x)
  have init : e.flow a z0 a = z0 := e.flow_self ..
  refine ⟨(ytx _ _).trans (congr_arg Prod.snd init), fun t ht => ?_⟩
  have hl {s} (hs : s ∈ I) : (a, z0, s) ∈ e.flowSet := by
    apply live
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ha, ⟨hx, gx⟩, hs⟩
  have eft : (e.flow a z0 t).1 = x := by
    have ed : ∀ s ∈ I, HasDerivAt (fun s => (e.flow a z0 s).1) 0 s :=
      fun s hs => (good.hasDerivAt (hl hs)).fst
    have op : IsOpen I := Metric.isOpen_ball
    exact (op.is_const_of_deriv_eq_zero convex.isPreconnected
      (fun _ hs => (ed _ hs).differentiableAt.differentiableWithinAt)
      (fun _ hs => (ed _ hs).deriv) ht ha).trans (congr_arg Prod.fst init)
  have az : A (t, e.flow a z0 t) = (tx t x, y (tx t x)) := by
    rw [ytx]
    change (tx t _, _) = _
    rw [eft]
  have ⟨reg, pg⟩ := sub (good.finish (hl ht))
  rw [az] at reg pg
  refine ⟨⟨?_, ?_, reg.of_le low⟩, pg⟩
  · rw [sp_tx, tx_zero, ← az]
    simp only [ytx]
    exact (good.hasDerivAt (hl ht)).snd
  · have high' : k ≠ ω := (high.trans_lt (by decide)).ne
    have cf := (good.contDiffOn_flowMap low high' cv).contDiffAt
      (good.isOpen_flowSet.mem_nhds (hl ht))
    have cx' : ContDiffAt ℝ k g (sp (tx t x)) := by rwa [sp_tx]
    have cf' : ContDiffAt ℝ k e.flowMap (a, (sp (tx t x), g (sp (tx t x))), tx t x 0) := by
      rw [sp_tx, tx_zero]
      exact cf
    exact (cf'.comp (f := fun z : V 4 => (a, (sp z, g (sp z)), z 0)) _
      (contDiffAt_const.prodMk ((contDiff_sp.contDiffAt.prodMk
        (cx'.comp _ contDiff_sp.contDiffAt)).prodMk (contDiff_apply ℝ _ 0).contDiffAt))).snd

end Raster

/-! ## Shooting from a nearby cut -/

open Sweep.Gauge (Plate ThreadWall ThreadODE ThreadAPI PlateAPI)

abbrev Phase := V 4 × Mat 6 6

/-- A PEC solution patch with the physical positivity condition. -/
structure Patch (d : Drum) (k : ℕ∞ω) (B : Plate) (u : V 4 → Raw)
    (U : Set (V 4)) : Prop where
  low : 3 ≤ k
  high : k ≤ ∞
  tube : RelOpen U d.tube
  sat : ∀ p ∈ U, B.Sat d k u p
  pos : ∀ p ∈ interior U, 0 < (u p).I.Ω

def field (u : V 4 → Raw) (B : Plate) (z : V 4 × Phase) : Phase :=
  cartanField (u z.2.1).conn (B.a z.1).mat z.2.2

def edge (B B' : Plate) (q : V 4) : Prop :=
  B'.z q = B.z q ∧ B'.H q = B.H q

variable {d : Drum} {B B' : Plate} {u : V 4 → Raw} {U : Set (V 4)}
  {x : V 3} {I : Set ℝ} {a t : ℝ}

lemma Patch.region [PlateAPI] (h : Patch d k B u U) : (B.marked u).Local k U :=
  Gauge.recover_local h.low h.high h.tube h.sat h.pos

lemma Patch.of_le {l} (h : Patch d k B u U) (low : 3 ≤ l) (le : l ≤ k) :
    Patch d l B u U :=
  ⟨low, le.trans h.high, h.tube, fun _ hp => (h.sat _ hp).of_le le, h.pos⟩

def wallPair (d : Drum) (B B' : Plate) (q : V 4) (z : Phase) : Prop :=
  z.1 ∈ d.wall ∧ B'.z q = B.z z.1 ∧ B'.H q * z.2 = B.H z.1

private def WallGood (d : Drum) (B B' : Plate) (u : V 4 → Raw)
    (w : V 4 → Phase) (q : V 4) : Prop :=
  q ∈ d.wall →
    HasDerivAt (fun t => w (tx t (sp q))) (field u B' (q, w q)) (q 0) ∧
    wallPair d B B' q (w q) ∧ (edge B B' q → w q = (q, 1))

lemma hasDerivAt_tx_here {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (tx t (sp p))) (pd 0 f p) (p 0) := by
  simpa only [tx_sp] using hasDerivAt_tx_left
    (show DifferentiableAt ℝ f (tx (p 0) (sp p)) by rwa [tx_sp])

-- Wall data as a competitor for the ODE.

private lemma wall_flow [ThreadAPI] (h : Patch d k B u U) (hp : p ∈ U)
    (hv : ∀ᶠ q in 𝓝[d.tube] p, B'.Valid d k q)
    (hz : p ∈ d.wall → B'.z p = B.z p) :
    ∃ w, ∀ᶠ q in 𝓝 p, WallGood d B B' u w q := by
  by_cases hw : p ∈ d.wall
  swap
  · use 0
    filter_upwards [d.isClosed_wall.isOpen_compl.mem_nhds hw] with q hq hd
    exact False.elim (hq hd)
  have hv' : ∀ᶠ q in 𝓝[d.wall] p, B'.Valid d 2 q :=
    (hv.filter_mono (nhdsWithin_mono _ d.wall_subset_tube)).mono
      fun _ b => b.of_le (le_trans (by decide) h.low)
  obtain ⟨S, y, G, hs, -, cy, cg, e⟩ := ThreadAPI.recolorWall
    h.tube (h.of_le le_rfl h.low).sat h.pos hw ⟨hp, hw⟩ hv' (hz hw)
  refine ⟨fun q => (y q, G q), eventually_nhdsWithin_iff.mp ?_⟩
  filter_upwards [hs, nhdsWithin_le_nhds (cy.eventually (by decide)),
    nhdsWithin_le_nhds (cg.eventually (by decide)), (hv'.self_of_nhdsWithin hw).nick hw, e]
    with q hqs cy cg nick e
  obtain ⟨pair, ode, self⟩ := e
  refine ⟨?_, ⟨pair.maps, pair.tag, pair.nick⟩, fun edge => ?_⟩
  · have dy := hasDerivAt_tx_here (cy.differentiableAt one_ne_zero)
    have dg := hasDerivAt_tx_here (cg.differentiableAt one_ne_zero)
    have ode : _ = field u B' (q, y q, G q) := ode
    exact ode ▸ dy.prodMk dg
  · have ey := self q hqs edge.1
    refine Prod.ext ey ?_
    have en := pair.nick
    rw [ey, ← edge.2] at en
    have ei := isOrtho_iff_adj.mp nick.ortho
    change G q = 1
    rw [← one_mul (G q), ← ei, mul_assoc, en]

structure Shot (d : Drum) (B B' : Plate) (k : ℕ∞ω) (u : V 4 → Raw)
    (w : V 4 → Phase) (q : V 4) : Prop where
  sol : Sol (field u B') w k q
  gauge : IsGauge (w q).2
  pair : q ∈ d.wall → wallPair d B B' q (w q)

lemma shoot [GaugeAPI] [ThreadAPI] (h : Patch d k B u U) (hp : p ∈ U)
    (hv : ∀ᶠ q in 𝓝[d.tube] p, B'.Valid d k q)
    (hz : p ∈ d.wall → B'.z p = B.z p)
    {O : Set (V 4)} (ho : O ∈ 𝓝 p) :
    ∃ I : Set ℝ, p 0 ∈ I ∧ IsOpen I ∧ IsPreconnected I ∧
    ∀ᶠ a in 𝓝 (p 0), a ∈ I ∧
      ((∀ᶠ x in 𝓝[d.rim] (sp p), edge B B' (tx a x)) →
        ∃ w, ∀ᶠ x in 𝓝 (sp p), w (tx a x) = (tx a x, 1) ∧
          ∀ t ∈ I, tx t x ∈ O ∧ Shot d B B' k u w (tx t x)) := by
  obtain ⟨r, hr⟩ := wall_flow h hp hv hz
  have bs := h.sat p hp
  have ca := (hv.self_of_nhdsWithin (h.tube.subset hp)).reg
  have cu := bs.reg
  have hd := (cd_rawcof cu.self_of_nhds).continuousAt.matrix_det.eventually_ne bs.thread.det
  let P (q : V 4) (z : Phase) := q ∈ O ∧ WallGood d B B' u r q ∧
    ContinuousAt (rawConn u) z.1 ∧ Good ((u z.1).conn) ∧ ContinuousAt (fun q => (B'.a q).mat) q
  let b : Phase := (p, 1)
  have hf : ∀ᶠ z in 𝓝 (p, b), ContDiffAt ℝ k (field u B') z ∧ P z.1 z.2 := by
    have id := tendsto_id (x := 𝓝 (p, b))
    filter_upwards [id.fst_nhds.eventually (hr.and (ca.and ho)),
      id.snd_nhds.fst_nhds.eventually (cu.and hd)] with z hs hm
    obtain ⟨hr, ca, ho⟩ := hs
    obtain ⟨cu, hd⟩ := hm
    have ca := TAlg.cd_mat ca
    have cu := cd_rawconn cu
    refine ⟨?_, ho, hr, cu.continuousAt, Raw.good_conn hd, ca.continuousAt⟩
    exact cd_cartanField (cu.comp z contDiffAt_snd.fst)
      (by rw [Raw.coframe_conn]; exact hd)
      (ca.comp z contDiffAt_fst) contDiffAt_snd.snd
  obtain ⟨I, hi, op, conn, R, hR, solve⟩ := flow (le_trans (by decide) h.low) h.high hf
  refine ⟨I, hi, op, conn, ?_⟩
  have init : Tendsto (fun a => (tx a (sp p), (1 : Mat 6 6))) (𝓝 (p 0)) (𝓝 b) := by
    rw [show b = (tx (p 0) (sp p), 1) by rw [tx_sp]]
    exact (continuousAt_id.tx continuousAt_const).prodMk continuousAt_const
  filter_upwards [op.mem_nhds hi, init hR] with a ha haR
  refine ⟨ha, fun he => ?_⟩
  let g : V 3 → Phase := fun x => (tx a x, 1)
  obtain ⟨w, hw⟩ := solve a ha g
    (.of_forall fun _ => (contDiffAt_const.tx contDiffAt_id).prodMk contDiffAt_const) haR
  refine ⟨w, ?_⟩
  filter_upwards [hw, eventually_nhdsWithin_iff.mp he] with x hx he
  obtain ⟨init, run⟩ := hx
  refine ⟨init, fun t ht => ⟨(run t ht).2.1, (run t ht).1, ?_, ?_⟩⟩
  · exact GaugeAPI.isGauge_of_ode conn.ordConnected
      (a := fun t => (u (w (tx t x)).1).conn)
      (H := fun t => (w (tx t x)).2) (B := fun t => (B'.a (tx t x)).mat)
      (fun t ht => ((run t ht).2.2.2.1.comp (f := fun t => (w (tx t x)).1)
        (run t ht).1.deriv.continuousAt.fst).continuousWithinAt)
      (fun t ht => ((run t ht).2.2.2.2.2.comp (f := fun t => tx t x)
        (continuousAt_id.tx continuousAt_const)).continuousWithinAt)
      (fun t ht => (run t ht).2.2.2.2.1) (fun _ _ => TAlg.skew_mat _)
      (fun t ht => HasDerivAt.hasDerivWithinAt (run t ht).1.deriv.snd)
      ha (by rw [init]; exact isGauge_one) t ht
  · intro ht'
    have hx := Drum.tx_mem_wall.mp ht'
    have along s (hs : s ∈ I) := (run s hs).2.2.1 (Drum.tx_mem_wall.mpr hx)
    rw [unique (z := fun s => r (tx s x)) conn (fun s hs => (run s hs).1)
      (fun s hs => by simpa only [tx_zero, sp_tx] using (along s hs).1)
      ha (init.trans ((along a ha).2.2 (he hx)).symm) t ht]
    exact (along t ht).2.1

/-! ## Preserving the physical side -/

variable {X : Wall (flat 4)} {y : V 4 → V 4}

lemma face (h : X.Basic k U) (hu : RelOpen U d.tube) (hp : p ∈ U) :
    p ∈ X.face U ↔ p ∈ d.wall := by
  rw [h.face_eq, hu.interior_eq, d.interior_tube]
  simp only [Set.mem_sdiff, mem_inter_iff, hp, hu.subset hp, true_and, not_not]

lemma side (h : X.Basic k U) (hu : RelOpen U d.tube) (hp : p ∈ U)
    (cy : ContDiffAt ℝ 2 y p) (fix : y p = p)
    (hd : (jacmat y p).det ≠ 0)
    (wall : ∀ᶠ q in 𝓝 p, q ∈ d.wall → y q ∈ d.wall)
    (anchor : ∃ᶠ q in 𝓝 p, q ∈ interior d.tube ∧ y q = q) :
    ∀ᶠ q in 𝓝[U] p, y q ∈ U ∧ (q ∈ interior U → y q ∈ interior U) := by
  have ty : Tendsto y (𝓝 p) (𝓝 p) := by simpa only [fix] using cy.continuousAt.tendsto
  apply eventually_nhdsWithin_iff.mpr
  rcases h.dichotomy hp with hi | hf
  · filter_upwards [ty.eventually (isOpen_interior.eventually_mem hi)] with q hq _
    exact ⟨interior_subset hq, fun _ => hq⟩
  have ch := (h.cdNear.of_le h.low).eventually hp
  have yc : ∀ᶠ q in 𝓝 p, CdAt (flat 4) (flat 4) 2 y q :=
    (cy.eventually (by decide)).mono fun _ => (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr
  have mem := eventually_nhdsWithin_iff.mp (hu.mem p hp)
  have hz : ∀ᶠ q in 𝓝 p, X.Ω q = 0 → (X.Ω ∘ y) q = 0 := by
    filter_upwards [h.eventually_face hp, wall, ty.eventually mem] with q fq w m hq
    have hq := fq.mpr hq
    have wy := w ((face h hu hq.1).mp hq)
    exact ((face h hu (m (d.wall_subset_tube wy))).mpr wy).2
  have pos : ∃ᶠ q in 𝓝 p, 0 < X.Ω q ∧ 0 ≤ (X.Ω ∘ y) q := by
    refine (anchor.and_eventually mem).mono ?_
    rintro q ⟨⟨iq, eq⟩, m⟩
    have hq := h.pos (hu.interior_eq.symm ▸ show q ∈ U ∩ interior d.tube from
      ⟨m (interior_subset iq), iq⟩)
    exact ⟨hq, by rw [Function.comp_apply, eq]; exact hq.le⟩
  obtain ⟨r, -, e⟩ := exists_pos_div (k := 1) le_rfl (by decide)
    (((h.reg.of_le le_self_add).of_le h.low).eventually hp) ch
    ((yc.and (ty.eventually ch)).mono fun q hab => hab.2.comp q hab.1)
    (h.transverse _ hf)
    (h.transverse_comp (by rw [fix]; exact hf)
      (yc.self_of_nhds.of_le (by decide)) hd) hf.2 hz pos
  filter_upwards [e, ty.eventually (h.eventually hp)] with q eq mem hq
  have eqn : X.Ω (y q) = _ := eq.2
  have ym := mem.mpr (eqn.symm ▸ mul_nonneg eq.1.le (h.nonneg hq))
  exact ⟨ym, fun hi => h.interior_iff.mpr ⟨ym, eqn.symm ▸ mul_pos eq.1 (h.pos hi)⟩⟩

/-! ## Applying the shot -/

variable {G : V 4 → Mat 6 6}

lemma thread_open {m : Mat 4 4} (h : Thread m 0) : ∀ᶠ n in 𝓝 m, Thread n 0 :=
  ((continuousAt_id.matrix_mulVec continuousAt_const).eventually
    (isOpen_timelike.eventually_mem h.time) |>.and h.eventually).mono fun _ a => ⟨a.2, a.1⟩

lemma det_ne {m n : Mat 4 4} (h : Thread (m * n) 0) : n.det ≠ 0 :=
  right_ne_zero_of_mul ((Matrix.det_mul m n) ▸ h.det)

private lemma recolor_point [ThreadAPI] [TransformAPI] (low : 2 ≤ k)
    (h : B.Sat d k u (y p))
    (hv : B'.Valid d k p)
    (cy : Gauge.RegNear (k+1) y p)
    (cg : Gauge.RegNear (k+1) G p)
    (hg : ∀ᶠ q in 𝓝 p, IsGauge (G q))
    (ode : ThreadODE u B'.a y G p)
    (wall : ∀ᶠ q in 𝓝[d.wall] p, ThreadWall d B B' y G q)
    (pos : 0 < factor (G p))
    (thread : Thread ((u (y p)).cof * jacmat y p) 0)
    (thread' : Thread (gaugeM (G p) * ((u (y p)).cof * jacmat y p)) 0) :
    B'.Sat d k (transform u y G) p ∧
      ∃ a, (B'.marked (transform u y G)).Conformal (B.marked u) y p a := by
  have dg := cg.self_of_nhds.differentiableAt (by positivity)
  have dy := det_ne thread
  have e := transform_eq h.thread.det dy dg hg
  constructor
  · apply ThreadAPI.recolorAt low h hv cy dy cg hg ode (fun _ => wall)
    rw [e, gaugeRaw_cof _ dg hg, pullRaw_cof]
    exact thread'
  refine ⟨_, inv_pos.mpr pos, ?_, ?_⟩
  · change _ = _ * (transform u y G p).I.Ω
    rw [e, gaugeRaw_I, pullRaw_I, gaugeI_Ω _ hg.self_of_nhds, inv_mul_cancel_left₀ pos.ne']
    rfl
  · change (Cone.ofSlice (u (y p)).metric).pull (jacmat y p) =
      (Cone.ofSlice (transform u y G p).metric).scale _
    rw [e, gaugeRaw_metric _ dg hg, Cone.ofSlice_smul (pow_pos pos _), Cone.scale_scale,
        inv_pow, inv_mul_cancel₀ (pow_pos pos 2).ne', Cone.scale_one]
    rw [Raw.metric, Raw.metric, pullRaw_cof, h.thread.cone, thread.cone, Cone.pull_mul]

lemma Shot.relation (h : Shot d B B' k u (fun q => (y q, G q)) p)
    (low : 1 ≤ k) :
    ThreadODE u B'.a y G p ∧ (p ∈ d.wall → ThreadWall d B B' y G p) := by
  have dh := h.sol.cd.differentiableAt ((lt_of_lt_of_le zero_lt_one low).ne')
  exact ⟨((hasDerivAt_tx_here dh.fst).prodMk
    (hasDerivAt_tx_here dh.snd)).unique h.sol.eqn, fun hp =>
      ⟨(h.pair hp).1, (h.pair hp).2.1, (h.pair hp).2.2⟩⟩

lemma Patch.mono {D} (h : Patch d k B u U) (hd : RelOpen D U) :
    Patch d k B u D :=
  ⟨h.low, h.high, hd.trans h.tube, fun _ hx => h.sat _ (hd.subset hx),
    fun _ hx => h.pos _ (interior_mono hd.subset hx)⟩

/-- Implement the ODE solution once it is correctly threaded at one
point, and anchored in the physical side. -/
lemma apply_shot [PlateAPI] [ThreadAPI] [TransformAPI]
    (h : Patch d k B u U) (hp : p ∈ U)
    (hv : ∀ᶠ q in 𝓝[d.tube] p, B'.Valid d k q)
    {l} (hl : k+1 ≤ l)
    (hs : ∀ᶠ q in 𝓝 p, Shot d B B' l u (fun s => (y s, G s)) q)
    (fix : y p = p) (one : G p = 1)
    (thread : Thread ((u p).cof * jacmat y p) 0)
    (anchor : ∃ᶠ q in 𝓝 p, q ∈ interior d.tube ∧ y q = q)
    {O} (ho : O ∈ 𝓝 p) :
    ∃ D, RelOpen D U ∧ D ⊆ O ∧ p ∈ D ∧ Patch d k B' (transform u y G) D ∧
      (B'.marked (transform u y G)).Emb (B.marked u) k D U y := by
  have lo : 2 ≤ k := le_trans (by decide) h.low
  have lo' : 1 ≤ l := le_trans le_add_self hl
  have cy : Gauge.RegNear (k+1) y p := hs.mono fun _ s => s.sol.cd.fst.of_le hl
  have cg : Gauge.RegNear (k+1) G p := hs.mono fun _ s => s.sol.cd.snd.of_le hl
  have gauge := hs.mono fun _ s => s.gauge
  have wall := hs.mono fun _ s => (s.relation lo').2
  have basic := h.region.toBasic
  have maps := side basic h.tube hp (cy.self_of_nhds.of_le (lo.trans le_self_add)) fix
    (det_ne thread) (wall.mono fun _ h hw => (h hw).maps) anchor

  let m := fun q => (u (y q)).cof * jacmat y q
  have cm : ContinuousAt m p :=
    ((cd_rawcof (h.sat _ (fix.symm ▸ hp)).reg.self_of_nhds).continuousAt.comp
      cy.self_of_nhds.continuousAt).matrix_mul
        (cy.self_of_nhds.jacmat le_rfl).continuousAt
  have tm : Thread (m p) 0 := by simpa only [m, fix] using thread
  have tm' : Thread (gaugeM (G p) * m p) 0 := by rwa [one, gaugeM_one, one_mul]
  have pos : 0 < factor (G p) := by rw [one, factor_one]; exact zero_lt_one
  have cf := (cd_factor cg.self_of_nhds pos.ne').continuousAt
  have cm' : ContinuousAt (fun q => gaugeM (G q) * m q) p :=
    (cf.smul (cd_quotientMap cg.self_of_nhds).continuousAt).matrix_mul cm

  let W := B'.marked (transform u y G)
  have out : ∀ᶠ q in 𝓝 p, q ∈ U →
      Gauge.RegNear (k+1) y q ∧ (y q ∈ U ∧ (q ∈ interior U → y q ∈ interior U)) ∧
      (q ∈ d.wall → ThreadWall d B B' y G q) ∧ B'.Sat d k (transform u y G) q ∧
      ∃ a, W.Conformal (B.marked u) y q a := by
    filter_upwards [hs, eventually_nhdsWithin_iff.mp maps,
      eventually_nhdsWithin_iff.mp hv, cy.eventually_nhds, cg.eventually_nhds,
      gauge.eventually_nhds, wall.eventually_nhds, cf.eventually (lt_mem_nhds pos),
      cm.eventually (thread_open tm), cm'.eventually (thread_open tm')]
      with q s maps hv cy cg gauge wall pos tm tm' hq
    exact ⟨cy, maps hq, wall.self_of_nhds, recolor_point lo (h.sat _ (maps hq).1)
      (hv (h.tube.subset hq)) cy cg gauge (s.relation lo').1
      (eventually_nhdsWithin_iff.mpr wall) pos tm tm'⟩
  obtain ⟨V, hV, op, mem⟩ := mem_nhds_iff.mp (out.and ho)
  let D := U ∩ V
  have hd : RelOpen D U := (RelOpen.refl U).inter_open op
  have d_out {q} (hq : q ∈ D) := (hV hq.2).1 hq.1
  have conf {q} (hq : q ∈ D) := (d_out hq).2.2.2.2
  have patch : Patch d k B' (transform u y G) D := by
    refine ⟨h.low, h.high, hd.trans h.tube, fun _ hq => (d_out hq).2.2.2.1, ?_⟩
    intro q iq
    have hq := interior_subset iq
    obtain ⟨a, ha, e, -⟩ := conf hq
    have iy := basic.pos ((d_out hq).2.1.2 (interior_mono hd.subset iq))
    rw [e] at iy
    exact pos_of_mul_pos_right iy ha.le
  have imm : W.Imm (B.marked u) k D U y := by
    refine Wall.Imm.of_conformal patch.region.toBasic basic
      (fun _ hq => (d_out hq).2.1.1) ?_ (fun _ => conf) ?_
    · exact cdNear_iff.mpr fun _ hq => (d_out hq).1.mono fun _ =>
        (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr
    · intro q fq
      have wq := (face patch.region.toBasic patch.tube fq.1).mp fq
      exact congr_arg (Function.invFun cylMap) ((d_out fq.1).2.2.1 wq).tag.symm
  obtain ⟨_, mem', hd', emb⟩ := imm.exists_emb (x := p) ⟨hp, mem⟩
  exact ⟨_, hd'.trans hd, fun _ hq => (hV (hd'.subset hq).2).2, mem', patch.mono hd', emb⟩

/-! ## At a cut -/

private lemma pd_space (dy : DifferentiableAt ℝ y (tx t x))
    (ey : (fun z => y (tx t z)) =ᶠ[𝓝 x] tx t) (i : Fin 3) :
    pd i.succ y (tx t x) = Pi.single i.succ 1 := by
  rw [← pd_tx_right dy, ey.pd_eq, pd_tx_right']

lemma cartanVel_one (b : Raw) (a : TAlg) :
    cartanVel b.conn a.mat 1 = b.cof⁻¹ *ᵥ a.e := by
  rw [cartanVel, adj_one, mul_one, one_mul, TAlg.middle_mulVec_X, Raw.coframe_conn]

private lemma bottom_cof
    (ode : ThreadODE u B'.a y G (tx t x)) (dy : DifferentiableAt ℝ y (tx t x))
    (ey : (fun z => y (tx t z)) =ᶠ[𝓝 x] tx t)
    (one : G (tx t x) = 1)
    (hd : (u (tx t x)).cof.det ≠ 0) :
    (u (tx t x)).cof * jacmat y (tx t x) = (Sweep.Gauge.writeState u (tx t x)).cof (B'.a (tx t x)) := by
  have vel := congr_arg Prod.fst ode
  change pd 0 y (tx t x) = cartanVel _ _ _ at vel
  rw [ey.eq_of_nhds, one, cartanVel_one] at vel
  ext j i
  change ((u (tx t x)).cof *ᵥ pd i y (tx t x)) j = _
  cases i using Fin.cases with
  | zero =>
    rw [vel, mulVec_inv_mulVec₀ hd]
    rfl
  | succ i =>
    rw [pd_space dy ey, Matrix.mulVec_single_one]
    fin_cases i <;> rfl

private lemma pull_spatial {P Q : Mat 4 4} (h : ∀ i (j : Fin 3), P i j.succ = Q i j.succ)
    (b : Raw) :
    (pullRawAt P b).spatial = (pullRawAt Q b).spatial := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
  · change pull₁ P b.A i.succ = pull₁ Q b.A i.succ
    simp only [pull₁, push, Matrix.transpose_apply, h]
  · change (pull₂ P b.r).2 = (pull₂ Q b.r).2
    have h1 i : P i 1 = Q i 1 := h i 0
    have h2 i : P i 2 = Q i 2 := h i 1
    have h3 i : P i 3 = Q i 3 := h i 2
    simp only [pull₂, two, h1, h2, h3]

private lemma gauge_spatial [TransformAPI]
    (dG : DifferentiableAt ℝ G (tx t x))
    (eG : ∀ᶠ z in 𝓝 x, G (tx t z) = 1) :
    (gaugeRaw u G (tx t x)).spatial = (u (tx t x)).spatial := by
  let H : V 4 → Mat 6 6 := fun _ => 1
  have cut : (fun z => G (tx t z)) =ᶠ[𝓝 x] fun z => H (tx t z) := eG
  have e := cut.eq_of_nhds
  trans (gaugeRaw u H (tx t x)).spatial
  · refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
    · change (gaugeRaw ..).I = (gaugeRaw ..).I
      rw [gaugeRaw_I, gaugeRaw_I, e]
    · change (gaugeRaw ..).A i.succ = (gaugeRaw ..).A i.succ
      rw [gaugeRaw_A, gaugeRaw_A, e, ← pd_tx_right dG, cut.pd_eq, pd_tx_right]
      exact differentiableAt_const _
    · change (gaugeRaw ..).r.2 = (gaugeRaw ..).r.2
      rw [gaugeRaw_r, gaugeRaw_r, e]
  · rw [show gaugeRaw u H = u from gaugeRaw_one u]

private lemma bottom_spatial [TransformAPI]
    (dy : DifferentiableAt ℝ y (tx t x)) (ey : (fun z => y (tx t z)) =ᶠ[𝓝 x] tx t)
    (dG : DifferentiableAt ℝ G (tx t x))
    (eG : ∀ᶠ z in 𝓝 x, G (tx t z) = 1)
    (gauge : ∀ᶠ q in 𝓝 (tx t x), IsGauge (G q))
    (hd : (u (tx t x)).cof.det ≠ 0)
    (det : (jacmat y (tx t x)).det ≠ 0) :
    (transform u y G (tx t x)).spatial = (u (tx t x)).spatial := by
  have hy : (u (y (tx t x))).cof.det ≠ 0 := by rwa [ey.eq_of_nhds]
  rw [transform_eq hy det dG gauge, gauge_spatial dG eG, pullRaw, ey.eq_of_nhds,
      pull_spatial (Q := 1), pullRawAt_one]
  intro i j
  rw [jacmat_apply, pd_space dy ey, Pi.single_apply, Matrix.one_apply]

lemma columns {P : V 4 → Prop} (hi : I ∈ 𝓝 (p 0))
    (h : ∀ᶠ x in 𝓝 (sp p), ∀ t ∈ I, P (tx t x)) :
    ∀ᶠ q in 𝓝 p, P q := by
  filter_upwards [continuous_sp.continuousAt.eventually h, (continuous_apply 0).continuousAt hi]
    with q hq ht
  exact tx_sp q ▸ hq _ ht

private lemma cut_anchor (hx : tx t x ∈ d.tube) (ey : (fun z => y (tx t z)) =ᶠ[𝓝 x] tx t) :
    ∃ᶠ q in 𝓝 (tx t x), q ∈ interior d.tube ∧ y q = q := by
  have meet : x ∈ closure (interior d.base) := by
    rw [d.closure_interior_base]; exact Drum.tx_mem_tube.mp hx
  have ty : Tendsto (tx t) (𝓝 x) (𝓝 (tx t x)) := continuousAt_const.tx continuousAt_id
  apply ty.frequently
  refine ((mem_closure_iff_frequently.mp meet).and_eventually ey).mono
    fun z h => ⟨?_, h.2⟩
  simpa only [d.interior_tube, Set.mem_sdiff, Drum.tx_mem_tube, Drum.tx_mem_wall,
    d.interior_base] using h.1

theorem recolor [GaugeAPI] [PlateAPI] [ThreadAPI] [TransformAPI] :
    Sweep.Gauge.RecolorAPI where
  recolorWall := ThreadAPI.recolorWall
  recolorAt := ThreadAPI.recolorAt
  recolor {d k U x u B B'} low high hU hx h hpos hv ht hedge := by
    have patch : Patch d (k+4) B u U :=
      ⟨low.trans le_self_add, add_le_add_left high 4, hU, h, hpos⟩
    have lo := (show k + 1 ≤ k + 4 from add_le_add_right (by decide) k)
    have low' : 1 ≤ k+4 := le_trans le_add_self lo
    obtain ⟨I, hi, op, -, run⟩ := shoot patch hx hv
      (fun hw => (hedge.self_of_nhdsWithin (Drum.tx_mem_wall.mp hw)).1) univ_mem
    have run := run.self_of_nhds.2
    rw [sp_tx, tx_zero] at run
    obtain ⟨w, hw⟩ := run hedge
    let y := fun q => (w q).1
    let G := fun q => (w q).2
    have ey : (fun z => y (tx 0 z)) =ᶠ[𝓝 x] tx 0 := hw.mono fun _ h => congr_arg Prod.fst h.1
    have eg : ∀ᶠ z in 𝓝 x, G (tx 0 z) = 1 := hw.mono fun _ h => congr_arg Prod.snd h.1
    have one : G (tx 0 x) = 1 := eg.self_of_nhds
    have hs : ∀ᶠ q in 𝓝 (tx 0 x), Shot d B B' (k+4) u (fun q => (y q, G q)) q := by
      apply columns (op.mem_nhds hi)
      rw [sp_tx]
      exact hw.mono fun _ h t ht => (h.2 t ht).2
    have localize : ∀ᶠ q in 𝓝 (tx 0 x),
        DifferentiableAt ℝ y q ∧ DifferentiableAt ℝ G q ∧ (∀ᶠ s in 𝓝 q, IsGauge (G s)) ∧
        (∀ᶠ z in 𝓝 (sp q), y (tx 0 z) = tx 0 z ∧ G (tx 0 z) = 1) := by
      have sp' : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
        simpa only [sp_tx] using continuous_sp.tendsto (tx 0 x)
      filter_upwards [hs.eventually_nhds, sp'.eventually (ey.and eg).eventually_nhds]
        with q hs cut
      have diff := hs.self_of_nhds.sol.cd.differentiableAt ((lt_of_lt_of_le zero_lt_one low').ne')
      exact ⟨diff.fst, diff.snd, hs.mono fun _ h => h.gauge, cut⟩
    have thread : Thread ((u (tx 0 x)).cof * jacmat y (tx 0 x)) 0 := by
      rwa [bottom_cof (hs.self_of_nhds.relation low').1 localize.self_of_nhds.1
        ey one (h _ hx).thread.det]
    obtain ⟨D, hd, sub, mem, patch', emb⟩ := apply_shot (patch.of_le low le_self_add) hx
      (hv.mono fun _ h => h.of_le le_self_add) lo hs ey.eq_of_nhds one thread
      (cut_anchor (hU.subset hx) ey) localize
    refine ⟨D, _, y, patch'.tube, mem, hd.subset, patch'.sat, patch'.pos, emb, ?_⟩
    intro z hz
    obtain ⟨dy, dg, gauge, cut⟩ := sub hz
    rw [sp_tx] at cut
    exact ⟨cut.self_of_nhds.1, bottom_spatial dy (cut.mono fun _ h => h.1) dg
      (cut.mono fun _ h => h.2) gauge (h _ (hd.subset hz)).thread.det (emb.det _ hz)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Vertical.recolor

/-! ## Pointed overlap -/

variable {W : Wall (flat 4)} {D U' : Set (V 4)}

lemma unit_tube : Drum.unit.tube = tube := Set.ext fun _ => mem_disk.symm

lemma paneTube (h : W.Pane k U) : RelOpen U Drum.unit.tube := unit_tube.symm ▸ h.tube

structure Spike (W : Wall (flat 4)) (U D : Set (V 4)) (p : V 4) : Prop where
  pane : W.Pane ∞ U
  ro : RelOpen D U
  mem : p ∈ U
  pos : 0 < p 0
  past : W.h.PastSet U D
  strict : {q | W.h.Causal U q p ∧ q ≠ p} ⊆ D

lemma Spike.restrict [PaneAPI] (h : Spike W U D p) (r : RelOpen U' U) (m : p ∈ U') :
    Spike W U' (U' ∩ D) p :=
  ⟨h.pane.restrict r.subset (r.trans h.pane.tube), (r.inter h.ro).mono inter_subset_left r.subset,
    m, h.pos, fun _ _ c hx => ⟨c.left_mem, h.past (c.mono r.subset) hx.2⟩,
    fun _ c => ⟨c.1.left_mem, h.strict ⟨c.1.mono r.subset, c.2⟩⟩⟩

section Causal
variable [Lor.PathCalc]

lemma along (h : W.Pane k U) (le : a ≤ t) (m : ∀ b ∈ Icc a t, tx b x ∈ U) :
    W.h.Causal U (tx a x) (tx t x) := by
  refine Lor.Causal.of_vel (p := fun b => tx b x) le
    (fun _ _ => (cdAt_iff_contDiffAt line (flat 4)).mpr
      (contDiffAt_id.tx contDiffAt_const))
    (fun _ => m _) ?_
  intro b hb
  rw [vel_eq_deriv, (hasDerivAt_tx_left' b x).deriv, ← tx_single_zero]
  exact (h.good (m b hb)).causal_of_time (h.time _ (m b hb))

omit [Lor.PathCalc] in
lemma axis_limit : Tendsto (fun t => tx t (sp p)) (𝓝 (p 0)) (𝓝 p) := by
  simpa only [tx_sp] using
    (show ContinuousAt (fun t => tx t (sp p)) (p 0) from
      continuousAt_id.tx continuousAt_const).tendsto

lemma axis (h : W.Pane k U) (hp : p ∈ U) :
    ∀ᶠ a in 𝓝[<] (p 0), W.h.Causal U (tx a (sp p)) p ∧ tx a (sp p) ≠ p := by
  have m : ∀ᶠ a in 𝓝 (p 0), tx a (sp p) ∈ U :=
    (axis_limit.eventually (eventually_nhdsWithin_iff.mp (h.tube.mem p hp))).mono fun _ r =>
      r (tx_mem_tube.mpr (h.tube.subset hp))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_id.uIcc tendsto_const_nhds) _ m] with a m ha
  have ha : a < p 0 := ha
  have c := along h ha.le (x := sp p) (fun _ hb => m (Icc_subset_uIcc hb))
  rw [tx_sp] at c
  exact ⟨c, fun e => ha.ne (congrFun e 0)⟩

lemma Spike.axis_mem (h : Spike W U D p) :
    ∀ᶠ a in 𝓝[<] (p 0), tx a (sp p) ∈ D :=
  (axis h.pane h.mem).mono fun _ hc => h.strict hc

lemma Spike.close (h : Spike W U D p) : p ∈ closure (interior D) := by
  have q := ((h.pane.toBasic.mono h.ro).closure)
  exact isClosed_closure.mem_of_tendsto (axis_limit.mono_left nhdsWithin_le_nhds)
    (h.axis_mem.mono fun _ ha => q ha)

end Causal

/-! ## Compact-field agreements -/

structure Match (W X : Wall (flat 4)) (D : Set (V 4)) : Prop where
  cone : EqOn W.h.cone X.h.cone D
  scale : EqOn W.Ω X.Ω D
  mark : EqOn W.mark X.mark (D ∩ Drum.unit.wall)

namespace Match

lemma mono (h : Match W X D) (s : U ⊆ D) : Match W X U :=
  ⟨h.cone.mono s, h.scale.mono s, h.mark.mono (inter_subset_inter_left _ s)⟩

lemma symm (h : Match W X D) : Match X W D :=
  ⟨h.cone.symm, h.scale.symm, h.mark.symm⟩

lemma trans {Y} (h : Match W X D) (h' : Match X Y D) : Match W Y D :=
  ⟨h.cone.trans h'.cone, h.scale.trans h'.scale, h.mark.trans h'.mark⟩

lemma emb (h : Match W X U) (w : W.Basic k U) (x : X.Basic k U)
    (hu : RelOpen U Drum.unit.tube) : W.Emb X k U U id := by
  refine ⟨Wall.Imm.of_conformal w x (mapsTo_id _) w.reg ?_
    (fun _ f => (h.mark ⟨f.1, (face w hu f.1).mp f⟩).symm), injOn_id U⟩
  intro q hq
  refine ⟨1, zero_lt_one, by rw [id_eq, one_mul, h.scale hq], ?_⟩
  rw [id_eq, jac_id, Cone.pull_one, one_pow, Cone.scale_one, h.cone hq]

end Match

section Lift

open Sweep.Gauge (wallLift liftPlate Sheet SheetAPI LiftAPI)

private def ink (W : Wall (flat 4)) := liftPlate Drum.unit false W 0

private def fields (W : Wall (flat 4)) := wallLift false W 0

variable [PaneAPI]

lemma sheet (h : W.Pane k U) : Sheet Drum.unit W k U :=
  ⟨h.toDirichlet, paneTube h, h.time, fun _ => h.sliced⟩

variable [SheetAPI]

private lemma agree_fields (hw : W.Pane ∞ U) (hx : X.Pane ∞ U) (m : Match W X U) :
    EqOn (fields W) (fields X) U ∧
      ∀ q ∈ U ∩ Drum.unit.wall, edge (ink X) (ink W) q := by
  obtain ⟨h, hz, hh⟩ := SheetAPI.sheet_agree false
    (sheet (hw.downgrade (by decide) (by decide)))
    (sheet (hx.downgrade (by decide) (by decide)))
    (fun _ hq => congr_arg Cone.g (m.cone hq)) m.scale m.mark
  exact ⟨h, fun _ hq => ⟨hz hq, hh hq⟩⟩

private lemma field_patch [LiftAPI] (hw : W.Pane ∞ U) :
    Patch Drum.unit ∞ (ink W) (fields W) U ∧
    Match W ((ink W).marked (fields W)) U := by
  have lift {q} (hq : q ∈ U) : Sweep.Gauge.Lifted W.h.mat W.Ω (fields W) q :=
    LiftAPI.lifted false ((SheetAPI.sheetLiftAt (sheet hw) hq contDiffAt_const).of_le (by decide))
  constructor
  · refine ⟨by decide, le_rfl, paneTube hw,
      fun _ => SheetAPI.sat_lift false (sheet hw) hw.toLocal, ?_⟩
    intro q hq
    rw [(lift (interior_subset hq)).scale]
    exact hw.pos hq
  · refine ⟨fun q hq => ?_, fun _ hq => (lift hq).scale.symm, fun q hq => ?_⟩
    · change _ = Cone.ofSlice (fields W q).metric
      rw [(lift hq).metric, hw.cone_eq hq]
    · change _ = Function.invFun _ (cylMap (W.mark (Drum.unit.retract q)))
      rw [Drum.retract_eq hq.2, Function.leftInverse_invFun injective_cylMap _]

end Lift

/-! ## Spike recoloring -/

variable {v : V 4 → Raw}

lemma field_self (h : B.Sat d k u p) : field u B (p, p, 1) = (Pi.single 0 1, 0) := by
  have e := inv_mulVec_mulVec₀ h.thread.det (Pi.single 0 1)
  rw [Matrix.mulVec_single_one] at e
  change _ *ᵥ ((u p).A 0).e = _ at e
  simp only [field, cartanField, ← h.temporal, cartanVel_one, e, evalOne_single, one_mul, mul_one]
  exact Prod.ext rfl (sub_self _)

private lemma spike_shoot [Lor.PathCalc] [GaugeAPI] [ThreadAPI]
    (s : Spike W U D p)
    (u₂ : Patch Drum.unit ∞ B u U)
    (u₁ : Patch Drum.unit ∞ B' v U)
    (eq : EqOn v u D)
    (edge' : ∀ q ∈ D ∩ Drum.unit.wall, edge B B' q) :
    ∃ w, (∀ᶠ q in 𝓝 p, Shot Drum.unit B B' ∞ u w q) ∧
      ∀ᶠ q in 𝓝 p, q ∈ D → w q = (q, 1) := by
  have hv : ∀ᶠ q in 𝓝[Drum.unit.tube] p, B'.Valid Drum.unit ∞ q :=
    (show ∀ᶠ q in 𝓝[Drum.unit.tube] p, q ∈ U from u₁.tube.mem p s.mem).mono
      fun _ hq => (u₁.sat _ hq).valid
  have hz (hw : p ∈ Drum.unit.wall) : B'.z p = B.z p := by
    have ty := axis_limit (p := p) |>.mono_left
      (nhdsWithin_le_nhds (s := Iio (p 0)))
    have c₁ := ((u₁.sat _ s.mem).valid.reg_z hw).self_of_nhds.continuousAt
    have c₂ := ((u₂.sat _ s.mem).valid.reg_z hw).self_of_nhds.continuousAt
    have ez : (B'.z ∘ Drum.unit.retract) p = (B.z ∘ Drum.unit.retract) p := by
      apply tendsto_nhds_unique_of_eventuallyEq (c₁.tendsto.comp ty) (c₂.tendsto.comp ty)
      filter_upwards [s.axis_mem] with a ha
      have hwa : tx a (sp p) ∈ Drum.unit.wall := Drum.tx_mem_wall.mpr hw
      simp only [Function.comp_apply, Drum.retract_eq hwa]
      exact (edge' _ ⟨ha, hwa⟩).1
    simpa only [Function.comp_apply, Drum.retract_eq hw] using ez
  obtain ⟨I, hi, op, conn, run⟩ := shoot u₂ s.mem hv hz
    (eventually_nhdsWithin_iff.mp (u₂.tube.mem p s.mem))
  obtain ⟨a, ⟨ha, shoot_a⟩, ad, alt⟩ :=
    ((run.filter_mono nhdsWithin_le_nhds).and
      (s.axis_mem.and eventually_mem_nhdsWithin)).exists
  have are : ∀ᶠ x in 𝓝[Drum.unit.rim] (sp p), edge B B' (tx a x) := by
    refine (Drum.unit.tendsto_tx_wall _ _).eventually ?_
    filter_upwards [nhdsWithin_mono _ Drum.unit.wall_subset_tube
      ((s.ro.trans u₂.tube).mem _ ad), self_mem_nhdsWithin]
      with q qd qw using edge' _ ⟨qd, qw⟩
  obtain ⟨w, hw⟩ := shoot_a are
  refine ⟨w, columns (op.mem_nhds hi) (hw.mono fun _ h t ht => (h.2 t ht).2),
    columns (I := I ∩ Ioi a) (inter_mem (op.mem_nhds hi) (Ioi_mem_nhds alt)) ?_⟩
  filter_upwards [hw] with x hx t ht td
  have seg := conn.ordConnected.out ha ht.1
  have le : a ≤ t := (show a < t from ht.2).le
  have hxbase := Drum.tx_mem_tube.mp ((s.ro.trans u₂.tube).subset td)
  have mu b (hb : b ∈ Icc a t) : tx b x ∈ U :=
    (hx.2 b (seg hb)).1 (Drum.tx_mem_tube.mpr hxbase)
  refine unique (z := fun b => (tx b x, 1)) isPreconnected_Icc
    (fun b hb => (hx.2 b (seg hb)).2.sol) ?_ ⟨le_rfl, le⟩ hx.1 t ⟨le, le_rfl⟩
  intro b hb
  have bd : tx b x ∈ D :=
    s.past (along s.pane hb.2 (fun c hc => mu _ ⟨hb.1.trans hc.1, hc.2⟩)) td
  have f : field u B' (tx b x, tx b x, 1) = field v B' (tx b x, tx b x, 1) := by
    simp only [field, eq bd]
  rw [f, field_self (u₁.sat _ (s.ro.subset bd))]
  exact (hasDerivAt_tx_left' _ _).prodMk (hasDerivAt_const ..)

private lemma identity_transform [TransformAPI]
    (ey : y =ᶠ[𝓝 p] id) (eg : G =ᶠ[𝓝 p] fun _ => 1)
    (hd : (u p).cof.det ≠ 0) :
    transform u y G p = u p := by
  have hy : (u (y p)).cof.det ≠ 0 := by rwa [ey.eq_of_nhds]
  have hg : DifferentiableAt ℝ G p := (differentiableAt_const _).congr_of_eventuallyEq eg
  have det : (jacmat y p).det ≠ 0 := by rw [ey.jacmat_eq, jacmat_id, Matrix.det_one]; exact one_ne_zero
  rw [transform_eq hy det hg (eg.mono fun _ he => he.symm ▸ isGauge_one),
    gaugeRaw_congr _ (pullRaw_congr u ey rfl) eg, gaugeRaw_one, pullRaw_id]

private lemma spike_recolor [Lor.PathCalc] [GaugeAPI] [ThreadAPI] [PlateAPI] [TransformAPI]
    (s : Spike W U D p)
    (u₂ : Patch Drum.unit ∞ B u U)
    (u₁ : Patch Drum.unit ∞ B' v U)
    (eq : EqOn v u D)
    (edge' : ∀ q ∈ D ∩ Drum.unit.wall, edge B B' q) :
    ∃ y v' S, RelOpen S U ∧ p ∈ S ∧ Patch Drum.unit ∞ B' v' S ∧
      (B'.marked v').Emb (B.marked u) ∞ S U y ∧ EqOn v v' (S ∩ D) ∧
      y p = p ∧ EqOn y id (S ∩ D) := by
  obtain ⟨w, hs, ew⟩ := spike_shoot s u₂ u₁ eq edge'
  let y := fun q => (w q).1
  let G := fun q => (w q).2
  have cw := hs.self_of_nhds.sol.cd
  have close := mem_closure_iff_frequently.mp s.close
  have both := close.and_eventually ew
  have wp : w p = (p, 1) := tendsto_nhds_unique_of_frequently_eq cw.continuousAt
    (tendsto_id.prodMk_nhds tendsto_const_nhds)
    (both.mono fun _ h => h.2 (interior_subset h.1))
  have fix : y p = p := congr_arg Prod.fst wp
  have jac : jacmat y p = 1 := by
    refine tendsto_nhds_unique_of_frequently_eq (cw.fst.jacmat (r := ∞) le_rfl).continuousAt
      tendsto_const_nhds ?_
    refine (close.and_eventually ew.eventually_nhds).mono fun q h => ?_
    have ey : y =ᶠ[𝓝 q] id := by
      filter_upwards [mem_interior_iff_mem_nhds.mp h.1, h.2] with r rd er
      exact congr_arg Prod.fst (er rd)
    exact ey.jacmat_eq.trans jacmat_id
  have dm := interior_mono (s.ro.trans u₁.tube).subset
  have hv : ∀ᶠ q in 𝓝[Drum.unit.tube] p, B'.Valid Drum.unit ∞ q :=
    (show ∀ᶠ q in 𝓝[Drum.unit.tube] p, q ∈ U from u₁.tube.mem p s.mem).mono
      fun _ hq => (u₁.sat _ hq).valid
  obtain ⟨S, r, e, mem, patch, emb⟩ := apply_shot (G := G) u₂ s.mem hv le_rfl hs fix
    (congr_arg Prod.snd wp)
    (by rw [jac, mul_one]; exact (u₂.sat _ s.mem).thread)
    (both.mono fun _ h => ⟨dm h.1, congr_arg Prod.fst (h.2 (interior_subset h.1))⟩) ew
  have ey : EqOn y id (S ∩ D) := fun _ h => congr_arg Prod.fst (e h.1 h.2)
  have eg : EqOn G (fun _ => 1) (S ∩ D) := fun _ h => congr_arg Prod.snd (e h.1 h.2)
  refine ⟨_, _, S, r, mem, patch, emb, ?_, fix, ey⟩
  refine EqOn.of_subset_closure ?_
    (fun _ h => (u₁.sat _ (r.subset h.1)).reg.self_of_nhds.continuousAt.continuousWithinAt)
    (fun _ h => (patch.sat _ h.1).reg.self_of_nhds.continuousAt.continuousWithinAt)
    interior_subset (s.pane.toBasic.mono (r.inter s.ro)).closure
  intro q hq
  have m := interior_subset hq
  exact (eq m.2).trans (identity_transform
    (ey.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hq))
    (eg.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hq))
    (u₂.sat _ (r.subset m.1)).thread.det).symm

/-! ## Crossing with fixed gauge -/

private lemma drain [Lor.LimitAPI] [PaneAPI] (s : Spike W U D p) :
    ∃ K E, DrainedTo Drum.unit W.h K E ∧ p ∈ K ∧ K ⊆ U ∧
      (∀ q ∈ K, 0 < q 0) ∧ E ⊆ D := by
  have t := paneTube s.pane
  have n := eventually_nhdsWithin_iff.mp (t.mem p s.mem)
  have m : ∀ᶠ q : V 4 in 𝓝 p, 0 < q 0 := (continuous_apply 0).continuousAt (lt_mem_nhds s.pos)
  obtain ⟨C, cp, ip, sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (n.and m))
  let L := C ∩ Drum.unit.tube
  have lp : p ∈ L := ⟨interior_subset ip, t.subset s.mem⟩
  have lu : L ⊆ U := fun _ h => (interior_subset (sub h.1)).1 h.2
  have cl := cp.inter_right Drum.unit.isClosed_tube
  have g := s.pane.goodOn.mono lu
  have c := ((s.pane.temporal.mono lu).stronglyCausal g).isClosed_causal g cl

  let K := L ∩ {q | W.h.Causal L q p}
  have ck : IsCompact K := cl.inter_right (c.preimage (continuous_id.prodMk continuous_const))
  have pos q (hq : q ∈ K) : 0 < q 0 := (interior_subset (sub hq.1.1)).2
  let E := K \ interior C
  have stop : E ⊆ D := fun _ h => s.strict ⟨h.1.2.mono lu, fun eq => h.2 (eq.symm ▸ ip)⟩
  refine ⟨K, E, ⟨ck, fun _ h => h.1.2, ck.diff isOpen_interior, sdiff_subset, ?_, ?_⟩,
    ⟨lp, .refl lp⟩, inter_subset_left.trans lu, pos, stop⟩
  · intro q hq _
    have iq : q ∈ interior C := by_contra fun f => hq.2 ⟨hq.1, f⟩
    exact ⟨L, inter_mem (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp iq))
      self_mem_nhdsWithin, fun _ c => ⟨c.left_mem, c.trans hq.1.2⟩⟩
  · intro q hq t
    exact (t.not_ge (pos _ hq.1).le).elim

open Sweep.Gauge (writeState)

lemma Patch.sol [PlateAPI] (h : Patch d k B u U) (hp : p ∈ U) :
    (B.problem d).Sol d (writeState u) p :=
  (Sweep.Gauge.sol_writeState (le_trans (by decide) h.low) (h.tube.subset hp)
    (by filter_upwards [h.tube.mem _ hp] with _ hq using h.sat _ hq)).1

private lemma spike_equal [PlateAPI] [Propagation] [Lor.LimitAPI] [PaneAPI]
    (s : Spike W U D p)
    (u₁ : Patch Drum.unit ∞ B u U)
    (u₂ : Patch Drum.unit ∞ B v U)
    (m : Match W (B.marked u) U)
    (eq : EqOn u v D) :
    u =ᶠ[𝓝[U] p] v := by
  obtain ⟨K, E, hd, mem, sub, pos, stop⟩ := drain s
  let P := B.problem Drum.unit
  have hd' : DrainedTo Drum.unit (P.lor (writeState u)) K E := by
    refine hd.change fun q hq => ?_
    filter_upwards [u₁.tube.mem _ (sub hq)] with z hz a
    change (Cone.ofSlice ((B.problem Drum.unit).raw _ z).metric).causal a → (W.h.cone z).causal a
    rw [m.cone hz, Sweep.Gauge.raw_writeState (u₁.sat _ hz)]
    exact id
  have e : writeState u =ᶠ[𝓝[Drum.unit.tube] p] writeState v := by
    refine Propagation.unique ?_ hd' ?_ ?_ ?_ p mem
    · rfl
    · intro q hq
      filter_upwards [u₁.tube.mem _ (sub hq)] with z hz using ⟨u₁.sol hz, u₂.sol hz⟩
    · exact fun _ h => ((pos _ h).ne rfl).elim
    · intro q hq
      filter_upwards [(s.ro.trans u₁.tube).mem _ (stop hq)] with z hz
      rw [writeState, writeState, eq hz]
  rw [← u₁.tube.nhds_eq s.mem] at e
  filter_upwards [e, self_mem_nhdsWithin] with q eq hq
  calc
    u q = P.raw (writeState u) q := (Sweep.Gauge.raw_writeState (u₁.sat _ hq)).symm
    _ = P.raw (writeState v) q := by rw [Problem.raw, Problem.raw, eq]
    _ = v q := Sweep.Gauge.raw_writeState (u₂.sat _ hq)

/-- Cross a point in the agreement set closure, given agreement in a
past set containing the strict predecessors (causal, other than the
point itself). The output is a local isometry extending the agreement;
both source and target panes have domain U. -/
theorem cross [PaneAPI] [Sweep.Gauge.SheetAPI] [Sweep.Gauge.LiftAPI]
    [PlateAPI] [ThreadAPI] [TransformAPI] [GaugeAPI] [Propagation] [Lor.PathCalc] [Lor.LimitAPI]
    (s : Spike W U D p) (x : X.Pane ∞ U)
    (m : Match W X D) :
    ∃ S y, RelOpen S U ∧ p ∈ S ∧ W.Emb X ∞ S U y ∧ y p = p ∧ EqOn y id (S ∩ D) := by
  obtain ⟨src, ms⟩ := field_patch s.pane
  obtain ⟨tgt, mt⟩ := field_patch x
  obtain ⟨e, edge'⟩ := agree_fields
    (s.pane.restrict s.ro.subset (s.ro.trans s.pane.tube))
    (x.restrict s.ro.subset (s.ro.trans x.tube)) m
  obtain ⟨y, v, R, rr, pr, third, emb, eq, fix, ey⟩ := spike_recolor s tgt src e edge'
  have ef := spike_equal (s.restrict rr pr) (src.mono rr) third (ms.mono rr.subset) eq

  obtain ⟨O, sub, op, mp⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ef)
  let S := R ∩ O
  have sr : RelOpen S R := (RelOpen.refl R).inter_open op
  have su := sr.trans rr
  have same : EqOn (fields W) v S := fun _ h => sub h.2 h.1
  have mm : Match W ((ink W).marked v) S := by
    refine (ms.mono su.subset).trans ⟨fun q h => ?_, fun q h => ?_, fun _ _ => rfl⟩
    · exact congr_arg (fun r : Raw => Cone.ofSlice r.metric) (same h)
    · exact congr_arg (fun r : Raw => r.I.Ω) (same h)

  have basic := s.pane.toBasic.mono su
  have i := mm.emb basic (third.region.toBasic.mono sr) (sr.trans third.tube)
  have j := mt.symm.emb tgt.region.toBasic x.toBasic tgt.tube
  have k := j.comp ((emb.restrict sr.subset subset_rfl).comp i basic) basic
  exact ⟨S, y, su, ⟨pr, mp⟩, k, fix, fun _ h => ey ⟨h.1.1, h.2⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Vertical
