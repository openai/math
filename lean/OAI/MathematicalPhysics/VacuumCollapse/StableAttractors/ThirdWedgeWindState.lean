module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Winds.ThirdWedgeWindsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellHam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym

/-!
# Uniform bounds in converging stations and strong comoving estimates

`Uniform`, from station `Cvg` or for a fixed station: aligned metric
converges to high order. Extract bounds by pointwise limits modulo period.

`Scan`: probe zoom field at converging phase and depth tending to zero;
field estimates via shell Hamilton estimates (`Scan.field`). We apply
to a fixed station and at higher regularity on specific regions; we
also use these tests later under soft station convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open scoped Accelerate

noncomputable section
open Extensions

/-! ## Convergence, shifts and slices -/

section

open _root_.Filter

variable {d : ℕ} {t a : ℋ ℝ} {u : ℝ} {x : ℋ (X d)} {y : X d}
  {z : ℋ (X (d+1))} {w : X (d+1)}

theorem Cv.cons_shift (ht : Cv (t - a) u) (hx : Cv x y) :
    Cv (X.cons t x - X.cons a 0) (X.cons u y) := by
  simpa only [← X.cons_sub, sub_zero] using ht.xcons hx

theorem Cv.shift_time (h : Cv (z - X.cons a 0) w) : Cv (z 0 - a) (w 0) := by
  simpa using! tendsto_pi_nhds.mp h 0

namespace CvJet

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞}

/-- Restriction to a slice; no convergence of argument point needed. -/
theorem slice {f : ℋ (X (d+1) → F)} {g : X (d+1) → F}
    (h : CvJet k f (X.cons t x) g w) :
    CvJet k (f ∘ X.cons t) x (g ∘ X.cons (w 0)) (X.tail w) := by
  rw [← X.cons_tail w] at h
  exact (h.preClm (x := (t, x)) (x₀ := (w 0, X.tail w))
    (X.consEquiv d).toContinuousLinearEquiv.toContinuousLinearMap).right

end CvJet

end

namespace Station

open Wedge Cyl Ray Set _root_.Filter Topology

variable {c : Source.Config} {S : Station c} {T : ℋ (Station c)}

/-! ## Uniform high regularity -/

structure Uniform (T : ℋ (Station c)) (S : Station c) : Prop where
  winds : S.Winds
  ev : Ev T.Winds
  period : Ev (T.L = S.L)
  aligned : TubeCv (8*c.N) T.orbit.aligned S.orbit.aligned

theorem Cvg.phi (hc : Cvg T S) (h : S.Winds) {x : ℋ (X 4)} {y} (hx : Cv x y) :
    CvJet (nearLevel c) T.orbit.phi x S.orbit.phi y ∧
      CvJet (nearLevel c) T.orbit.psi x S.orbit.psi y :=
  Source.chart_cv (hc.slots _ _ (tendsto_pi_nhds.mp hx 0)).fst.fst hx (h.valid _)

theorem Winds.near_high [r : c.Ready] (h : S.Winds) :
    8*(c.N : ℕ∞)+1 ≤ ↑(nearLevel c) := by
  have := r.many
  have := r.high
  have := h.rates.many
  unfold nearLevel
  norm_cast; omega

theorem Cvg.uniform [c.Ready] (hc : Cvg T S) (h : S.Winds) (ht : Ev T.Winds) : Uniform T S := by
  have k := h.near_high
  refine ⟨h, ht, hc.period, fun x y cx hx => ?_⟩
  have cp := (hc.phi h cx).1
  have cg := hc.inner _ _ cp.val (by evt [ht, hx]; exact ht.phi_tube.mpr hx)
  exact (cp.lower k).pull_metric (CvJet.pi fun i => CvJet.pi fun j =>
    (cg.lower (le_self_add.trans k)).apply s(i, j))

theorem Winds.uniform (h : S.Winds) : Uniform S S :=
  ⟨h, Ev.all h, Ev.all rfl, fun _ y cx hx =>
    CvJet.fixed (h.aligned_reg y (cx.mem_closed (tube_closed _) hx)) cx⟩

namespace Wrap

variable {L : ℝ} {x : ℋ (X 4)}

theorem tube_sub {r} {p : X 4} (hp : p ∈ tube r) (B : ℝ) : p - X.cons B 0 ∈ tube r := by
  simpa [tube, rad] using hp

theorem block (hL : 0 < L) (hx : Ev (x ∈ tube 1)) :
    ∃ (n : ℋ ℤ) (p : X 4), Cv (x - X.cons (n*L) 0) p := by
  obtain ⟨n, u, hu⟩ := exists_cv_mod (x 0) hL
  have hm : Ev (x - X.cons (n*L) 0 ∈ slab (Icc (u-1) (u+1))) := by
    evt [hx, hu.ev (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))] with hx h
    exact ⟨tube_sub hx _, by simpa using h⟩
  obtain ⟨p, -, hp⟩ := exists_cv_mem (slab_compact isCompact_Icc) hm
  exact ⟨n, p, hp⟩

theorem cv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {f : ℋ (X 4 → F)} {f₀} {n : ℋ ℤ} {y}
    (hc : TubeCv k f f₀) (he : Ev (Periodic f L)) (hx : Ev (x ∈ tube 1))
    (cx : Cv (x-X.cons (n*L) 0) y) : y ∈ tube 1 ∧ CvJet k f x f₀ y := by
  have hm := hx.mono fun h => tube_sub h (n*L)
  refine ⟨cx.mem_closed (tube_closed _) hm, ?_⟩
  exact (hc _ _ cx hm).roll_period (he.mono fun h => h.int_mul n)

/-- If an internal test works for all positive unlimited bounds, get a standard bound. -/
theorem cost {P : ℋ (ℝ → Prop)} (h : ∀ b : ℋ ℝ, (∀ a : ℝ, Ev (a ≤ b)) → Ev (P b)) :
    ∃ C > (0 : ℝ), Ev (P C) := by
  obtain ⟨n, hn⟩ := (Sat.ev (X := ℝ) (fun b => ¬ P b)).finite_stage
    (fun i => Sat.ev (X := ℝ) (fun b => (i : ℝ) ≤ b)) (fun b hnb hall => Ev.not_iff.mp hnb
      (h b fun a => (hall ⌈a⌉₊).mono fun hb => (Nat.le_ceil _).trans hb))
  refine ⟨n+1, by positivity, ?_⟩
  by_contra he
  exact hn (n+1) (Ev.not_iff.mpr he) fun i hi => Ev.all (by
    intro; change (i : ℝ) ≤ n+1; exact_mod_cast hi.trans (Nat.le_add_right _ _))

end Wrap

namespace Uniform

variable (h : Uniform T S)
include h

theorem wrap {x : ℋ (X 4)} {y} {n : ℋ ℤ} (hx : Ev (x ∈ tube 1))
    (cx : Cv (x-X.cons (n*S.L) 0) y) :
    y ∈ tube 1 ∧ CvJet (8*c.N) T.orbit.aligned x S.orbit.aligned y :=
  Wrap.cv h.aligned (by evt [h.ev, h.period] with a b; rw [← b]; exact a.aligned_echo) hx cx

theorem point {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    ∃ y ∈ tube 1, CvJet (8*c.N) T.orbit.aligned x S.orbit.aligned y := by
  obtain ⟨n, y, cx⟩ := Wrap.block h.winds.opt.pos hx
  exact ⟨y, h.wrap hx cx⟩

theorem bounds {k : ℕ} (hk : (k : ℕ∞) ≤ 8*c.N) :
    ∃ C > (0 : ℝ), Ev (∀ x ∈ tube 1, temporalSize (T.orbit.aligned x) ≤ C ∧
      ‖tape k T.orbit.aligned x‖ ≤ C) := by
  refine Wrap.cost fun b hb => Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, hy, g⟩ := h.point hx
  have limit {f : ℋ ℝ} {a} (c : Cv f a) : Ev (f ≤ b) := by
    evt [c.ev (ge_mem_nhds (lt_add_one a)), hb (a+1)] with p q
    exact le_trans p q
  have t := (h.winds.aligned_temporal _ hy).temporal
  exact Ev.and (limit (g.val.post t.temporalSize_cont)) (limit (g.lower hk).tape_lim.norm)

end Uniform

/-! ## Strong comoving estimates -/

open Gauge

theorem near_focus {x : X 4} (h : ‖X.tail x - focus‖ ≤ 0.01) : rad x < 1 :=
  (Drum.rad_lt_of_near_focus (h.trans (by norm_num))).trans (by norm_num)

theorem cv_focus {x : ℋ (X 4)} (h : Cv (X.tail x) focus) : Ev (rad x < 1) :=
  (h.ev (Metric.closedBall_mem_nhds focus (by norm_num : (0 : ℝ) < 0.01))).mono
    fun h => near_focus (by simpa only [Metric.mem_closedBall, dist_eq_norm] using h)

structure Scan (c : Source.Config) (b : Rates) where
  good : Source.Good c b
  r : ℋ ℝ
  u : ℋ ℝ
  q : ℋ (Phase 3)
  ref : Phase 3
  cold : Cv (depth b r u) 0
  cv : Cv q ref
  neg : ref.2 0 < 0

namespace Scan

variable {b : Rates} (v : Scan c b) (k : ℕ∞)

@[expose] def sh : Shell 0 where
  c := c
  b := b
  G := ordinary
  k := k
  τc := v.r
  p := 0
  x := event v.u v.q
  pc := 1
  R := 1
  cap := 1

theorem d : @Shell.d _ (v.sh k) = (depth b v.r v.u : ℋ ℝ) := by
  unfold Shell.d sh event; simp

theorem ok : (v.sh k).Ok := by
  refine ⟨v.good, ?_, ?_, Dom.refl, fun _ => Dom.refl⟩
  · rw [d]; exact v.cold.dom
  · simp only [sh, event, X.tail_cons]; exact Cv.dom v.cv.fst_nhds

theorem mom : (v.sh k).Momentum v.q.2 := by
  have hv : Cv (v.q.2 0) (v.ref.2 0) := tendsto_pi_nhds.mp v.cv.snd_nhds 0
  exact ⟨hv.ev (gt_mem_nhds v.neg), hv.lower_dom v.neg.ne, Cv.dom v.cv.snd_nhds⟩

variable {k} {y : ℋ (X 4)}

theorem close_sub (hy : (v.sh k).On y) : Cv (y-(v.sh k).root) 0 := by
  have c : Cv (v.sh k).d 0 := v.d k ▸ v.cold
  have t : ¬(v.sh k).Warm := fun h =>
    cv_zero_iff.mp c (Dom.abs_right h)
  exact cv_zero_iff.mpr
    (by simpa [dist_eq_norm] using! (v.ok k).cold hy t)

theorem close (hy : (v.sh k).On y) : Cv (X.tail y) focus := by
  simpa [Shell.root] using (v.close_sub hy).xtail.add (cv_const (a := focus))

theorem inside (hy : (v.sh k).On y) : Ev (rad y < 1) :=
  cv_focus (v.close hy)

theorem field {g : ℋ GField} (hk : 1 ≤ k) (hp : (v.sh k).Pass 1 (fun _ => g)) :
    let M : ℋ GField := pullMetric (v.sh k).map g
    Ev (Ray.Good M 0 v.u v.q) ∧
      ordinary.Sym k (Function.uncurry (rhs M 0))
        (v.u, v.q) 1 (depth b v.r v.u ^ (0.4 * αs b 0)) := by
  have h := (hp.rhs (v.ok k) (v.mom k)).at_param
  constructor
  · have l : (↑(2 : ℕ) : ℕ∞) ≤ (v.sh k).k + ↑(1 : ℕ) := by
      exact add_le_add_left hk 1
    evt [Shell.ev_slice hp.fine.uc 2 l, hp.tame.temporal, (v.mom k).neg] with r t n
    have ty : TemporalAt 2 g (v.sh k).y := by
      refine ⟨by simpa using! r.self_of_nhds, ?_⟩
      exact (continuousAt_const.prodMk_nhds continuousAt_id).eventually t
    have tm := (chart_com _ _ _ (k := 2) (event v.u v.q)).temporalAt ty
    exact good_null.mpr ⟨tm, fun e => n.ne (congrFun e 0)⟩
  · let f (p : ℝ × Phase 3) := (X.cons p.1 p.2.1, p.2.2)
    have I : ordinary.Drift k (fun z => z) (v.u, v.q) 1 1 := Drift.id
    have c := h.comp (f := f) (x := (v.u, v.q))
      ((I.fst.xcons I.snd.fst).fits_one.prodMk I.snd.snd.fits_one)
    simpa [Function.comp_def, f, Shell.rhs, Shell.gain, Shell.d, sh, event] using! c

end Scan

namespace Winds

variable (h : S.Winds) (v : Scan c S.v)
include h

theorem main : (v.sh 5).Main (fun _ => S.orbit.aligned) := by
  have n := h.rates.many
  refine Shell.plainMain (v.ok 5) (fun y hy => ?_) ?_
  · obtain ⟨p, hp, j⟩ := h.uniform.point ((v.inside hy).mono fun a => a.le)
    have t := (h.aligned_temporal _ hp).temporal
    refine ⟨(j.lower ?_).sym, ?_, (j.val.post t.temporalSize_cont).dom⟩
    · change (5 : ℕ∞)+c.N+2 ≤ _
      norm_cast; omega
    · exact (v.inside hy).mono fun hx => (h.aligned_temporal _ hx.le).eventually_temporal
  · exact Ev.all (Eventually.of_forall h.skew_zero)

end Winds

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
