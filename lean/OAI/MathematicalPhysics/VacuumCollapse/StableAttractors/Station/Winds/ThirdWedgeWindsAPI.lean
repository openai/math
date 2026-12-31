module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SkewAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

-- internal

/-!
# Stationary aligned chart

Under Winds. Besides basic periodicity and regularity,
we give the exact mark and slow variation in comoving coordinates
(`reads_mark`, `reads_slow`), skew-jet cancellation in aligned,
and check the wide extension doesn't affect zoom labels in the
open unit tube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open Extensions

open Cyl Wedge Ray Set

variable {c : Source.Config} {S : Station c} (h : S.Winds)
include h

-- begin internal

open _root_.Filter

private theorem charts : S.orbit.Charts (10*c.N) :=
  ⟨h.valid, fun t => (h.frame t trivial).fst, fun t => congrArg Prod.fst (h.periodic t)⟩

private theorem good : Cyl.Good (↑(4*c.M : ℕ)) S.G := by
  push_cast; exact h.opt.good

private theorem temporal {k : ℕ∞} (hk : k ≤ 10*c.N) (x : X 4) (hx : x ∈ tube 1) :
    TemporalAt k (S.G .inner) x :=
  ⟨(h.reg x hx).lower hk, (h.good.good _ x hx).eventually_temporal⟩

-- end internal

theorem phi_tube {x} : S.orbit.phi x ∈ tube 1 ↔ x ∈ tube 1 := /-impl-/
  h.charts.phi_tube (by norm_num)

theorem charted : S.zoom.Charted := /-impl-/ by
  have := h.rates.many
  have q : S.orbit.Charts 3 := h.charts.lower (by norm_cast; omega)
  exact ⟨fun x _ => q.phi_reg x, fun x _ => q.psi_reg x,
    S.orbit.phi_time, q.psi_phi, q.phi_psi⟩

theorem echo : S.zoom.Echo S.L := /-impl-/ by
  refine ⟨fun x => ?_, fun x => ?_, h.opt.periodic _⟩
  · simpa only [Int.cast_one, one_mul] using! h.charts.phi_shift 1 x
  · simpa only [Int.cast_one, one_mul] using! h.charts.psi_shift 1 x

theorem wide_echo : S.wideZoom.Echo S.L := /-impl-/
  ⟨h.echo.chart, h.echo.unchart, CoreModel.wide_periodic h.good h.opt.pos h.opt.periodic _⟩

theorem axial (t : ℝ) :
    S.orbit.phi (X.cons t focus) = S.mark.x t := /-impl-/ by
  change _ = X.cons t (S.mark.z t).1
  rw [h.tracks.ray, Aug.Play.phi, Source.chart, X.cons_zero, X.tail_cons]
  rfl

-- begin internal

open Source

private theorem base (r t m : ℝ) (x : X 3) :
    S.zoom.read r t (Ray.dil m ((S.frame t).1.cot (focus+x, -X.cons 1 0))) =
      (Wedge.dil S.v (depth S.v r t)⁻¹ x, X.cons (-(depth S.v r t * m)) 0) := by
  have e : (S.frame t).1.cot = sliceLift S.zoom.chart t := by
    ext1
    simp only [zoom, Aug.Play.phi, chart, sliceLift, X.cons_zero, X.tail_cons]
    rfl
  rw [e, Zoom.read_dil, Zoom.read]
  have j : ∀ p, sliceLift S.zoom.unchart t (sliceLift S.zoom.chart t p) = p :=
    h.charted.unchart_chart t
  rw [j]
  ext i
  · simp [uncomPhase, Ray.dil, dilPhase, zoom]
  · cases i using Fin.cases <;>
      simp [uncomPhase, Ray.dil, dilPhase, zoom, dil_apply, mul_comm]

-- end internal

theorem reads_mark (r t : ℝ) :
    S.zoom.read r t (S.mark.z t) =
      (0, X.cons (-(depth S.v r t * (S.frame 0).1.slope)) 0) := /-impl-/ by
  rw [h.tracks.ray]
  simpa only [add_zero, dil_zero, Pose.ray, Source.lift, pole] using
    h.base r t (S.frame 0).1.slope 0

/-- Reading the tangent distinguished by slow mode i at the marked ray:
position variation purely angular with inverse dilation scale,
momentum variation only in component 0. -/
theorem reads_slow (r t a : ℝ) (i : Fin 2) :
    let w := fderiv ℝ (S.zoom.read r t) (Ray.dil a (S.mark.z t))
      (Ray.dil a ((S.frame 0).1.axes i i • S.mark.slow i t))
    w.1 = Pi.single i.succ (depth S.v r t ^ (-αs S.v i)) ∧ X.tail w.2 = 0 := /-impl-/ by
  obtain ⟨z, hz⟩ := h.tracks.slow i t
  let P := (S.frame t).1
  let s := (S.frame 0).1.slope
  let e : X 3 := Pi.single i.succ 1
  let m (u : ℝ) := a*s + u*(a*(z*s))
  let y (u : ℝ) : Phase 3 := (focus + u • e, -X.cons 1 0)
  let x (u : ℝ) := Ray.dil (m u) (P.cot (y u))

  -- Vary linearly y in aligned coordinates and vary the dilation
  -- multiplier m too, to get exactly the Eulerian slow tangent.
  have dc : DifferentiableAt ℝ P.cot (Source.lift pole) :=
    (Pose.Valid.smooth_cot (h.valid t) _).right.differentiableAt (by simp)
  have dy : HasDerivAt y (e, 0) 0 :=
    (hasDerivAt_affine ..).prodMk (hasDerivAt_const ..)
  have y0 : y 0 = Source.lift pole := by simp [y, Source.lift, pole]
  have dc' : HasDerivAt (fun u => P.cot (y u)) (P.rayTangent i) 0 := dc.along_path dy y0
  have dm : HasDerivAt m (a*(z*s)) 0 := hasDerivAt_affine ..
  have x0 : x 0 = Ray.dil a (S.mark.z t) := by
    rw [h.tracks.ray]
    unfold x
    rw [y0]
    simp [m, Ray.dil, P, s, mul_smul, Pose.ray]
  have dx : HasDerivAt x (Ray.dil a ((S.frame 0).1.axes i i • S.mark.slow i t)) 0 := by
    refine (dc'.fst_val.prodMk (dm.smul dc'.snd_val)).congr_deriv ?_
    rw [y0, hz, h.tracks.ray]
    simp [m, Ray.dil, P, s, smul_add, smul_smul, Pose.ray]

  -- Read x in comoving coordinates; use base to identify the image of the tangent.
  have dd (v) : DifferentiableAt ℝ (S.zoom.read r t) v :=
    (h.charted.read_reg (r, t, v) trivial).right.right.differentiableAt (by simp)
  have d := (dd _).along_path dx x0
  simp only [x, y, P, h.base, dil_smul] at d
  constructor
  · refine d.fst_val.unique ?_
    have ee (v : ℝ) (hv : 0 < v) :
        Wedge.dil S.v v⁻¹ e = Pi.single i.succ (v ^ (-αs S.v i)) := by
      ext j
      simp only [dil_apply, e, Pi.single_apply]
      split
      · subst j; simp [Real.inv_rpow hv.le, Real.rpow_neg hv.le]
      · simp
    rw [← ee _ (depth_pos ..)]
    simpa using (hasDerivAt_affine 0 (Wedge.dil S.v (depth S.v r t)⁻¹ e) 0)
  · exact d.snd_val.xtail.unique (by simpa using hasDerivAt_const (0 : ℝ) (0 : X 2))

theorem skew_zero (t : ℝ) :
    skew c S.v (fun x => S.orbit.aligned (X.cons t x)) = 0 := /-impl-/ by
  have := h.rates.many
  apply skew_of_frame _ (h.valid t) _ (h.deriv t)
  · exact (h.frame t trivial).lower (by norm_cast; omega)
  · apply h.temporal (by norm_cast; omega)
    exact ((Pose.Valid.rad_event_lt (h.valid t) t).trans (by norm_num : (0.27:ℝ) < 1)).le

theorem aligned_echo : Periodic S.orbit.aligned S.L := /-impl-/ h.echo.align.g

theorem aligned_temporal (x : X 4) (hx : x ∈ tube 1) :
    TemporalAt (8*c.N) S.orbit.aligned x := /-impl-/ by
  have := h.rates.many
  have q : ChartAt (8*c.N) S.orbit.phi x :=
    ⟨(h.charts.lower (by norm_cast; omega)).phi_reg x, Eventually.of_forall S.orbit.phi_time,
      (h.charts.phi_det (by norm_cast; omega) x).ne'⟩
  exact q.temporalAt (h.temporal (by norm_cast; omega) _ (h.phi_tube.mpr hx))

theorem aligned_reg : COn (8*c.N) S.orbit.aligned (tube 1) := /-impl-/
  fun x hx => (h.aligned_temporal x hx).smooth

/-! ## Zoom and wide zoom coincide on tube -/

variable {r t u : ℝ} {p : Phase 3}

theorem wide_inner : EqOn S.wideZoom.g S.zoom.g (tube 1) := /-impl-/
  CoreModel.wide_eq h.good h.opt.pos h.opt.periodic .inner

theorem flow_wide (hn : p.2 ≠ 0) (hp : len p.1 ≤ 1) (hu : u ≤ t) :
    Flows S.zoom.g 0 t u p ∧ Flows S.wideZoom.g 0 t u p ∧
    flow S.wideZoom.g 0 t u p = flow S.zoom.g 0 t u p := /-impl-/ by
  have := h.many
  have k : 2 ≤ (↑(4*c.M : ℕ) : ℕ∞) := by norm_cast; omega
  have seg := (h.good.side .inner).segment (a := t) (b := u) k hn hp
    (by simp [Side.sign, hu])
  obtain ⟨seg', eq, -⟩ := seg.congr (tube_uniqueDiffOn one_pos)
    (fun x _ => (CoreModel.wide_temporal h.good h.opt.pos h.opt.periodic .inner x).of_le k)
    h.wide_inner.symm
  exact ⟨seg.flows, seg'.flows, eq.symm⟩

theorem sample_wide (hn : p.2 ≠ 0) (hp : len p.1 < 1) (hu : u ≤ t) :
    S.wideZoom.sample r t p u = S.zoom.sample r t p u := /-impl-/ by
  rw [Zoom.sample, Zoom.sample, (h.flow_wide hn hp.le hu).2.2]
  rfl

-- begin internal

private theorem samples (hn : p.2 ≠ 0) (hp : len p.1 < 1) :
    S.wideZoom.sample r t p =ᶠ[atBot] S.zoom.sample r t p :=
  (eventually_le_atBot t).mono fun _ hu => h.sample_wide hn hp hu

omit h in
private theorem ne {Z : Zoom} (hb : Z.Basin t p) : p.2 ≠ 0 := by
  intro he
  have := hb.freq_pos
  simp [freq, he] at this

-- end internal

theorem basin_wide (hp : len p.1 < 1) :
    S.wideZoom.Basin t p ↔ S.zoom.Basin t p := /-impl-/ by
  constructor
  · exact fun hb => Zoom.basin_of_limit (fun u hu => (h.flow_wide (ne hb) hp.le hu).1)
      (hb.limit.congr' (h.samples (ne hb) hp)) hb.neg
  · exact fun hb => Zoom.basin_of_limit (fun u hu => (h.flow_wide (ne hb) hp.le hu).2.1)
      (hb.limit.congr' (h.samples (ne hb) hp).symm) hb.neg

theorem label_wide (hp : len p.1 < 1) (hb : S.zoom.Basin t p) :
    S.wideZoom.label r t p = S.zoom.label r t p := /-impl-/
  Zoom.label_eq ((hb.tendsto r).congr' (h.samples (ne hb) hp).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds
