module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicShoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The exponential map

On shots (segments in the interior, cf. `Shoot`), differentiability of the
exponential map (also with varying basepoint), radial derivative, Gauss
lemma at fixed basepoint. Invertibility of the differential of
`(p, v) ↦ (p, exp p v)` at zero velocity.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Filter Topology

variable {S : ST} {k : ℕ∞} {p : S} {v : X 4}

open Atlas Mat Function -- internal

/-! ## Regularity, radial derivative -/

lemma Regular.pairExp_zero (hS : S.Regular 2) (hp : p ∈ S.pts) :
    S.pairExp ⟨p, 0⟩ = (p, p) := /-impl-/
  Prod.ext rfl (hS.exp_zero hp)

namespace Shot
open scoped Est

lemma mapAt_pairExp (h : S.Shot p v 1) (hS : S.Regular (k+1)) (hk : 1 ≤ k) :
    S.tan.MapAt (S.toAtlas.prod S.toAtlas) k S.pairExp ⟨p, v⟩ := /-impl-/ by
  have hm : (⟨p, v⟩ : S.tan) ∈ S.tan.pts := h.start.1
  have ha := hS.good.of_le (show k+1 ≤ _ from le_self_add)
  have ht := ha.tan hk
  have hb := ha.map_base hk
  have i : S.tan.Map (S.tan.prod (real univ)) k (fun q => (q, (1 : ℝ))) :=
    ht.map_id.prodMk (Atlas.map_const (mem_univ _))
  have j := (h.mapAt hS hk).comp (i.mapAt hm) ht (ht.prod (good_real thick_univ)) ht hm
  exact (hb.mapAt hm).prodMk ((hb.mapAt (j.mem_pts hm)).comp (M := S.tan) (p := ⟨p, v⟩)
    (f := fun a => S.shot a 1) j ht ht ha hm)

-- begin internal

private lemma vertical (hS : S.Good 2) (hp : p ∈ S.pts) :
    S.tan.PlotAt k (fun b => ⟨p, b⟩) univ v := by
  rw [plotAt_tan_iff hS (mem_univ _)]
  refine ⟨(plot_const hp).plotAt (mem_univ _), ?_⟩
  intro c _ _
  exact (cNearAt_const (c := c.jac p)).mv cNearAt_id

-- end internal

lemma plotAt_exp (h : S.Shot p v 1) (hS : S.Regular (k+1)) (hk : 1 ≤ k) :
    S.PlotAt k (S.exp p) univ v := /-impl-/ by
  have hv := vertical (k := k) (v := v)
    (hS.good.of_le (show (1 : ℕ∞)+1 ≤ _ from add_le_add (one_le_step _) le_rfl)) h.start.1
  have ht := (hS.good.of_le le_self_add).tan hk
  exact ((h.mapAt_pairExp hS hk).comp_plot hv ht (hS.good.prod hS.good) (mem_univ _)).snd
    hS.good (mem_univ _)

-- begin internal

private lemma radial' (hS : S.Regular 2) {t : ℝ} (h : S.Shot p v t)
    (h' : S.Shot p (t • v) 1) :
    S.vel univ (S.exp p) (t • v) v = S.shootVel p v t := by
  have d : HasDerivWithinAt (fun a => a • v) v univ t := by
    simpa using ((hasDerivAt_id' t).smul_const v).hasDerivWithinAt (s := univ)
  have d' := (h'.plotAt_exp hS (show 1 ≤ 1 from le_rfl)).tangentAt_comp (w := fun a => a • v)
    d hS.good (mem_univ _) (Eventually.of_forall fun _ => mem_univ _)
  refine d'.unique ?_ hS.good (mem_univ _) uniqueDiffWithinAt_univ
  have m : S.times p v ∈ 𝓝[univ] t := mem_nhdsWithin_of_mem_nhds (hS.times_mem h.time h.finish)
  exact (((hS.geodesic_shoot p v).tangent t h.time).mono_of_mem m).congr (mem_univ _)
    (eventually_of_mem m fun _ => hS.exp_smul)

-- end internal

lemma radial (h : S.Shot p v 1) (hS : S.Regular 2) :
    S.vel univ (S.exp p) v v = S.shootVel p v 1 := /-impl-/ by
  simpa using radial' hS h (by rwa [one_smul])

/-! ## Gauss lemma -/

-- begin internal
-- First variation, in coordinates: differentiate a Gauss pairing in time,
-- using conservation of the variation derivative of energy.

private lemma deriv_gauss_coord {t : ℝ} {g : Mat 4} {G : X 4 → Mat 4}
    {x w : ℝ → X 4 → X 4} (hsym : g.Symm) (hg : MetricAt 1 G (x t v))
    (hx : CAt 1 (uncurry x) (t, v)) (hw : CAt 1 (uncurry w) (t, v))
    (hd : ∀ᶠ q in 𝓝 (t, v), HasDerivAt (fun s => x s q.2) (w q.1 q.2) q.1)
    (hc : Coord.CovAt G (x t v) (w t v) (fun s => w s v) 0 univ t)
    (he : (fun a => (G (x t a)).bil (w t a) (w t a)) =ᶠ[𝓝 v] (fun a => g.bil a a))
    (u : X 4) :
    HasDerivAt (fun s => (G (x s v)).bil (w s v) (fderiv ℝ (x s) v u)) (g.bil v u) t := by
  have d := hc.bil (q := fun s => x s v) (Coord.covAt_variation hg hx hw hd u)
    hg (hd.self_of_nhds.hasDerivWithinAt)
  have i : CAt 1 (fun a => (t, a)) v := by est
  have dx : CAt 1 (x t) v := hx.chain i
  have dw : CAt 1 (w t) v := hw.chain i
  have m := Coord.D_bil dx.diff1 dw.diff1 dw.diff1 hg u
  rw [he.fderiv_eq, (PathEst.moves_bil (Moves.const v u g)
    (Moves.id v u) (Moves.id v u)).velocity, hsym.bil u, hg.isMetric.symm.bil] at m
  refine (d.hasDerivAt univ_mem).congr_deriv ?_
  rw [bil_zero_left, zero_add]
  rw [zero_bil, add_zero] at m
  linarith only [m]

private lemma deriv_gauss (hS : S.Regular 2) {t : ℝ} (h : S.Shot p v t) (u : X 4) :
    HasDerivAt (fun s => (S.g (S.shoot p v s)).bil (S.shootVel p v s)
      (S.vel univ (fun a => S.shoot p a s) v u)) ((S.g p).bil v u) t := by
  have h1 : S.Regular 1 := hS.of_le (by decide)
  have ha := h1.good
  have ht := ha.tan le_rfl
  have hp := h.start.1
  -- Vary time and initial velocity in the open shot domain.
  let i (q : ℝ × X 4) : S.tan × ℝ := (⟨p, q.2⟩, q.1)
  have hi : (S.tan.prod (real univ)).PlotAt 1 i univ (t, v) :=
    ((vertical ha hp).comp (v := Prod.snd) cNearAt_id.snd (mem_univ _)
      (Eventually.of_forall fun _ => mem_univ _)).prodMk
    ((plotAt_real (mem_univ _)).mpr ⟨Eventually.of_forall fun _ => mem_univ _, cNearAt_id.fst⟩)
  have ev : ∀ᶠ q in 𝓝 (t, v), S.Shot p q.2 q.1 :=
    (hi.cont.continuousAt univ_mem).tendsto.eventually (h.eventually hS)
  have htvo := (h.mapAt hS (show 1 ≤ 1 from le_rfl)).comp_plot (u := i) hi
    (ht.prod (good_real thick_univ)) ht (mem_univ (t, v))
  -- Work at an arbitrary time on the shot, in a single chart there.
  obtain ⟨c, hc, hd⟩ := ha.exists_chart h.finish.1
  let G := c.repMetric 1 S.g
  let y (q : ℝ × X 4) := S.shoot p q.2 q.1
  let x (s : ℝ) (a : X 4) := c.coord (y (s, a))
  let w (s : ℝ) (a : X 4) := (c.jac (y (s, a))).mv (S.shootVel p a s)
  have hr : c.RepMetric 1 S.g G := h1.repMetric hc
  have hv := (plotAt_tan_chart ha hc (mem_univ _) le_rfl hd).mp htvo
  have hy : S.PlotAt 1 y univ (t, v) := hv.1
  have hw : CAt 1 (uncurry w) (t, v) := hv.2.cAt univ_mem
  have hx : CAt 1 (uncurry x) (t, v) := (hy.in_chart ha hc.one (mem_univ _) hd).cAt univ_mem
  have dom : ∀ᶠ q in 𝓝 (t, v), y q ∈ c.dom := by
    rw [← nhdsWithin_univ]
    exact hy.tendsto (hc.dom_mem hd)
  have bil (s : ℝ) (a : X 4) (h : y (s, a) ∈ c.dom) (b) :
      (G (x s a)).bil (w s a) ((c.jac (y (s, a))).mv b) =
        (S.g (y (s, a))).bil (S.shootVel p a s) b := by
    unfold x
    rw [hr.eq (hc.maps h)]
    exact hc.bil_metric h _ _ _
  have dg : HasDerivAt (fun s => (G (x s v)).bil (w s v) (fderiv ℝ (x s) v u))
      ((S.g p).bil v u) t := by
    apply deriv_gauss_coord (hS.isMetric hp).symm (hr.metricAt (hc.maps hd)) hx hw
    · filter_upwards [ev, dom] with ⟨s, a⟩ hs hm
      exact (((hS.geodesic_shoot p a).tangent _ hs.time).in_chart ha hc hs.time hm).hasDerivAt
        (hS.times_mem hs.time hs.finish)
    · have hgeo := hS.geodesic_shoot p v
      have m := (covAt_chart h1 hc hr (hgeo.tangent _ h.time) h.time hd).mp
        (hgeo.parallel _ h.time)
      rw [mv_zero] at m
      exact (m.hasDerivAt (hS.times_mem h.time h.finish)).hasDerivWithinAt
    · filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (ev.and dom)]
        with a ⟨hs, hm⟩
      exact (bil t a hm _).trans (hS.shoot_bil hs.time)
  -- Translate the pairing back; the velocity variation uses the plot derivative.
  apply dg.congr_of_eventuallyEq
  have lim : Tendsto (fun s => (s, v)) (𝓝 t) (𝓝 (t, v)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have ey := hy.eventually ha.one (mem_univ _)
  rw [nhdsWithin_univ] at ey
  filter_upwards [lim.eventually dom, lim.eventually ey] with s hs hs'
  let z (a) := y (s, a)
  have hz : S.PlotAt 1 z univ v :=
    hs'.comp (v := fun a => (s, a)) (cNearAt_const.prodMk cNearAt_id) (mem_univ _)
      (Eventually.of_forall fun _ => mem_univ _)
  have he := hz.eDeriv_chart ha hc thick_univ (mem_univ _) hs u
  rw [eDeriv_of_cAt thick_univ (mem_univ _)
    ((hz.in_chart ha hc.one (mem_univ _) hs).cAt univ_mem)] at he
  change fderiv ℝ (x s) v u = _ at he
  rw [he]
  exact (bil s v hs _).symm

-- end internal

/-- Gauss lemma. Here `shootVel` at time one is the radial derivative. -/
lemma gauss (h : S.Shot p v 1) (hS : S.Regular 2) (u : X 4) :
    (S.g (S.exp p v)).bil (S.shootVel p v 1) (S.vel univ (S.exp p) v u) =
    (S.g p).bil v u := /-impl-/ by
  let B (s : ℝ) := (S.g (S.shoot p v s)).bil (S.shootVel p v s)
    (S.vel univ (fun a => S.shoot p a s) v u) - s * (S.g p).bil v u
  have d : B 1 = B 0 := by
    refine PathInt.const B (I := uIcc 0 1) ordConnected_uIcc left_mem_uIcc right_mem_uIcc
      (fun t ht => ?_)
    simpa [B] using! (((h.mono ht).deriv_gauss hS u).sub
      ((hasDerivAt_id' t).mul_const ((S.g p).bil v u))).hasDerivWithinAt (s := uIcc 0 1)
  simpa [B, shoot_zero h.start.1, vel_const thick_univ (mem_univ _), sub_eq_zero] using! d

end Shot

/-! ## At zero velocity -/

lemma Regular.vel_exp_zero (hS : S.Regular 2) (hp : S.Interior p) (u : X 4) :
    S.vel univ (S.exp p) 0 u = u := /-impl-/ by
  simpa [shootVel_zero hp.1] using
    Shot.radial' hS (Shot.zero hp u) (by simpa using Shot.const hS hp 1)

lemma Regular.det_pairExp (hS : S.Regular 2) (hp : S.Interior p) :
    (S.tan.diff (S.toAtlas.prod S.toAtlas) S.pairExp ⟨p, 0⟩).det ≠ 0 := /-impl-/ by
  have a : S.Good (1+1) := hS.good.of_le (by decide)
  have t := a.tan le_rfl
  have r := a.prod a
  have s := Shot.const hS hp 1
  have e := s.mapAt_pairExp (k := 1) hS le_rfl
  let M := S.tan.diff (S.toAtlas.prod S.toAtlas) S.pairExp ⟨p, 0⟩
  -- The diagonal is covered by zero-section differentiation
  have diag (u : X 4) : ∃ x, M.mv x = u.append u := by
    let f (q : S) : S.tan := ⟨q, 0⟩
    have hf : S.MapAt S.tan 1 f p :=
      ((map_tan_section_iff a le_rfl).mpr vector_zero).mapAt hp.1
    have d := e.diff_comp (f := f) hf a t r hp.1
    have q : S.pairExp ∘ f =ᶠ[𝓝[S.pts] p] (fun q => (id q, id q)) :=
      eventually_of_mem self_mem_nhdsWithin (fun _ => hS.pairExp_zero)
    have hi := a.one.map_id.mapAt hp.1
    refine ⟨(S.diff S.tan f p).mv u, ?_⟩
    unfold M
    rw [← mm_mv, ← d, diff_congr a hp.1 q, hi.diff_prodMk hi a a a hp.1,
      diff_id a hp.1, one_mv]
  -- Vertical directions are covered by the fiber derivative
  have vert (u : X 4) : ∃ x, M.mv x = X.append (0 : X 4) u := by
    let f (v : X 4) : S.tan := ⟨p, v⟩
    refine ⟨_, (e.vel_comp_plot (u := f) (Shot.vertical a hp.1) t r thick_univ
      (mem_univ 0) u).symm.trans ?_⟩
    refine (((plot_const hp.1).plotAt (mem_univ 0)).vel_prodMk (s.plotAt_exp hS le_rfl) a a
      thick_univ (mem_univ _) u).trans ?_
    rw [vel_const thick_univ (mem_univ _), hS.vel_exp_zero hp]
  apply det_ne_iff.mpr
  refine (LinearMap.injective_iff_surjective (f := M.clm.toLinearMap)).mpr ?_
  intro z
  obtain ⟨x, hx⟩ := diag (X.fst (e := 4) z)
  obtain ⟨y, hy⟩ := vert (X.snd (d := 4) z - X.fst (e := 4) z)
  refine ⟨x+y, show M.mv _ = z from ?_⟩
  rw [mv_add, hx, hy, ← X.append_add, add_zero, add_sub_cancel, X.append_fst_snd]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
