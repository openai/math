module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeForge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondNear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.ThirdWedgeGoodWinds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeWindState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Robust -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEPeriodCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet

-- internal

/-!
# Persistence of fixed wedges under station convergence

In `Nest.persist`, the delicate guard estimates near the axis come
from the station alignment plus the stability lemma of `Robust`.
Other geometric requirements of a nest:

* The lab cone condition, also stable by `Robust`.
* Inclusion of the closed horizon interior in the lab wedge,
  strict off axis. Use that it stays in the *full* region by
  compactness (in the limit even axis points are safe), then
  rule out contact with or penetration of the cavity at the
  upper barrier by the maximum principle of `Barrier` (so only
  non-strict inclusion on axis).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open Wedge Cyl

-- begin internal

section
open StableAttractors.Extensions
open Set _root_.Filter Topology ER

variable {c : Source.Config} {T : ℋ (Station c)} {S : Station c} {D : Drum}

namespace Winds
variable (h : S.Winds)
include h

theorem carry {x : X 4} {f : X 4 → ℝ} (hf : DifferentiableAt ℝ f (S.orbit.psi x))
    (ht : IsTime (S.orbit.aligned (S.orbit.psi x)) dtCov (grad4 f (S.orbit.psi x))) :
    IsTime (S.G .inner x) dtCov (grad4 (f ∘ S.orbit.psi) x) := by
  have ca : Ray.ChartAt 2 S.orbit.psi x := h.charted.unchart x
  have diff := ca.reg.diff (by decide)
  have met : (S.orbit.aligned (S.orbit.psi x)).pull (jac S.orbit.psi x) = S.G .inner x := by
    have p := pullMetric_comp (G := S.orbit.phi) (S.G .inner)
      ((h.charted.chart _).reg.diff (by decide)) diff
    rw [show S.orbit.phi ∘ S.orbit.psi = id from funext h.charted.right, pullMetric_id] at p
    exact p.symm
  have dt : (jac S.orbit.psi x).tp.mv dtCov = dtCov :=
    (funext (Mat.mv_axis_apply _ 0)).trans ca.jac_time
  have g : grad4 (f ∘ S.orbit.psi) x = (jac S.orbit.psi x).tp.mv (grad4 f (S.orbit.psi x)) :=
    funext fun i => pd_comp (g := f) (f := S.orbit.psi) i hf diff
  rwa [g, ← met, ← dt, isTime_pull ca.det]

theorem surround (hd : D.Sound) (hg : D.Guards S.orbit.aligned D.full)
    (hf : ∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ interior D.full) :
    (∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ D.wedge) ∧
    (∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ D.punct →
      S.orbit.psi x ∈ interior D.wedge) := by
  let f (x : X 4) := D.v x - D.hi (D.θ x)
  have df (x) : DifferentiableAt ℝ f x :=
    (D.v_reg.sub (hd.hi_reg.comp D.θ_reg)).contDiffAt.differentiableAt (by decide)
  have rψ (x) : CAt 1 S.orbit.psi x := (h.charted.unchart x).reg.lower (by decide)
  have mono (x) (hx : gap (S.H .inner) x ≤ 0)
      (hp : ‖D.rel (S.orbit.psi x)‖ < D.patch)
      (hn : S.orbit.psi x ∈ D.punct) (hnn : 0 ≤ f (S.orbit.psi x)) :
      IsTime (S.G .inner x) dtCov (grad4 (f ∘ S.orbit.psi) x) := by
    obtain ⟨_, hm, g⟩ := hg
    exact h.carry (df _) ((g _ (interior_subset (hf x hx))).time hd hm hp.le (sub_nonneg.mp hnn) hn)
  have l : (1 : ℕ∞) ≤ c.M := by norm_cast; exact le_trans (by decide) h.many
  have hh := (h.opt.horizon .inner).of_le l
  have ht (x) (hx : x ∈ tube 1) := (h.opt.good.good .inner x hx).temporal
  have hall : ∀ x, gap (S.H .inner) x ≤ 0 → S.orbit.psi x ∈ D.wedge := by
    refine hd.encloses ht hh (h.opt.horPeriodic _) h.opt.pos (fun x _ => rψ _)
      h.echo.unchart
      (fun x hx => interior_subset (hf x hx)) (fun x hx hw => ?_)
    have v := Classical.not_imp.mp (fun hl => hw ⟨interior_subset (hf x hx), hl⟩)
    have pos := lt_of_not_ge v.2
    refine mono x hx v.1 ?_ (sub_nonneg.mpr pos.le)
    intro e
    simp [Drum.v, Drum.θ, Drum.rel, e] at pos
  refine ⟨hall, fun x hx hn => hd.mem_interior_wedge (hf x hx) fun hp => ?_⟩
  by_contra! ge
  have ge' : 0 ≤ (f ∘ S.orbit.psi) x := sub_nonneg.mpr ge
  apply Drum.inside_increases (ht _ (hh.tube_of_gap hx)) hh hx
    ((df _).comp x (rψ x).diff1) (mono x hx hp hn ge')
  filter_upwards [((D.rel_reg.continuous.norm.continuousAt).comp
    (rψ x).continuousAt) (gt_mem_nhds hp)] with y hy ⟨hm, hl⟩
  exact (ge'.trans_lt hl).not_ge (sub_nonpos.mpr ((hall y hm).2 hy))

end Winds

theorem nesting (nd : S.Nest D) {x} (hx : gap (S.H .inner) x ≤ 0) :
    S.orbit.psi x ∈ interior D.full := by
  by_cases hp : X.tail (S.orbit.psi x) = D.o
  · obtain ⟨_, s⟩ := nd.sturdy
    have h := s.toSound
    have e : D.axis (S.orbit.psi x 0) = S.orbit.psi x := by rw [Drum.axis, ← hp, X.cons_tail]
    exact e ▸ h.cove_full (h.axis_cove _)
  exact interior_mono (fun _ hi => hi.1) (nd.strict x hx hp)

theorem wrap_full [c.Ready] (hc : Cvg T S) (hs : S.Good) (ht : Ev T.Good) (nd : S.Nest D) :
    Ev (∀ x, gap (T.H .inner) x ≤ 0 → T.orbit.psi x ∈ interior D.full) := by
  -- Coverage on one compact block implies global coverage, by periodicity.
  have K := PeriodCompact.tube hs.winds.opt.pos 1
  have e : Periodic (fun x => x ∈ interior D.full) S.L := by
    let f := Homeomorph.addRight (X.cons S.L (0 : X 3))
    have g : f ⁻¹' D.full = D.full := by
      ext x
      simp [f, Drum.full, tube, rad, nd.echo x]
    intro x
    change (x ∈ f ⁻¹' interior D.full) = _
    rw [f.preimage_interior, g]
  suffices Ev (∀ x ∈ tube 1 ∩ {x | x 0 ∈ Icc 0 S.L},
      gap (T.H .inner) x ≤ 0 → T.orbit.psi x ∈ interior D.full) by
    evt [this, ht, hc.period] with b ht p
    intro x hx
    refine K.all_of_block ?_ b x ((ht.winds.opt.horizon .inner).tube_of_gap hx) hx
    intro x _
    have ψ : T.orbit.psi (x + X.cons S.L 0) = T.orbit.psi x + X.cons S.L 0 :=
      p ▸ ht.winds.echo.unchart x
    rw [gap_periodic (p ▸ ht.winds.opt.horPeriodic .inner) x, ψ]
    exact implies_congr rfl (e _)
  refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun g => ?_
  obtain ⟨y, _, cy⟩ := exists_cv_mem K.compact hx
  refine (hc.phi hs.winds cy).2.val.ev (isOpen_interior.mem_nhds (nesting nd ?_))
  refine sub_nonpos.mpr ?_
  by_cases h : X.tail y = 0
  · simpa [rad, h] using ((hs.winds.opt.horizon .inner).height_pos_univ y).le
  have u : Cv (T.H .inner x) (S.H .inner y) := by
    have cr := hc.hor hs ht .inner (t := x 0) (t₀ := y 0)
      (by simpa using! tendsto_pi_nhds.mp cy 0) cy.xtail h
    simpa using cr.val
  exact le_of_tendsto_of_tendsto (cy.post continuous_rad.continuousAt) u
    (g.mono fun l => sub_nonpos.mp l)

theorem Uniform.guards (hc : Uniform T S) (nd : S.Nest D) (hv : Ev (T.v = S.v)) :
    Ev (D.Guards T.orbit.aligned D.full) := by
  have l : c.N+1 ≤ (8 : ℕ∞)*c.N := by norm_cast; have := hc.winds.rates.many; omega
  obtain ⟨_, sd⟩ := nd.sturdy
  obtain ⟨ε, pe, g⟩ := nd.guards.stable_full sd.toSound (nd.rates.symm ▸ hc.winds.rates)
    hc.winds.opt.pos nd.echo (fun x hx => (hc.winds.aligned_reg x hx.1).lower l)
    hc.winds.aligned_echo
  have close : Ev (∀ t y, X.cons t y ∈ D.full →
      dist (tape (c.N+1) (T.orbit.aligned ∘ X.cons t) y)
        (tape (c.N+1) (S.orbit.aligned ∘ X.cons t) y) ≤ ε) := by
    refine Ev.forall_iff.mpr fun t => Ev.forall_imp.mpr fun y h => ?_
    have u := h.mono fun m => m.1
    obtain ⟨n, x, cx⟩ := Wrap.block hc.winds.opt.pos u
    have k : (↑(c.N+1) : ℕ∞) ≤ 8*c.N := by simpa using l
    have z := ((hc.wrap u cx).2.slice.lower k).tape_lim
    have w := ((hc.winds.uniform.wrap u cx).2.slice.lower k).tape_lim
    exact (z.dist w).eventually (ge_mem_nhds (by simpa))
  evt [hc.ev, hv, close] with ht hv close
  refine ⟨ε, pe, fun x hx => ?_⟩
  have u := g (x 0) (T.orbit.aligned ∘ X.cons (x 0))
    (fun y hy => ((ht.aligned_reg _ hy.1).lower l).comp _
      (contDiffAt_const.xcons contDiffAt_id))
    (by rw [nd.rates, ← hv]; exact ht.skew_zero _)
    (fun y hy => ⟨(ht.aligned_temporal _ hy.1).temporal.lorentz.symm, close _ _ hy⟩)
    (X.tail x) (by simpa)
  simpa using u

theorem Winds.pose_periodic (h : S.Winds) : Function.Periodic S.orbit.pose S.L :=
  fun t => congrArg Prod.fst (h.periodic t)

theorem inward [c.Ready] (hc : Cvg T S) (hs : S.Winds) (ht : Ev T.Winds) (nd : S.Nest D) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (D.InwardImage T.orbit.phi δ) := by
  have k : 1 ≤ (nearLevel c : ℕ∞) := le_add_self.trans hs.near_high
  refine Drum.InwardImage.stable_cv hs.valid hs.opt.pos hs.pose_periodic nd.inward ?_
    fun _ _ c => ((hc.slots _ _ c).lower k).fst.fst
  evt [ht, hc.period] with ht p
  rw [← p]
  exact ht.pose_periodic

end

-- end internal

public section

variable {c : Source.Config} [c.Ready] {T : ℋ (Station c)} {S : Station c} {D : Drum}

/-- Nest geometry persists for nearby stations at fixed rates. -/
theorem Nest.persist (hd : S.Nest D) (hc : Cvg T S)
    (hs : S.Good) (ht : Ev T.Good) (hv : Ev (T.v = S.v)) :
    Ev (T.Nest D) ∧
      ∃ δ : ℝ, 0 < δ ∧ Ev (D.InwardImage T.orbit.phi δ) := /-impl-/ by
  have ws := hs.winds
  have wt := ht.mono fun h => h.winds
  have g := (hc.uniform ws wt).guards hd hv
  have f := wrap_full hc hs ht hd
  obtain ⟨δ, p, i⟩ := Station.inward hc ws wt hd
  obtain ⟨_, sd⟩ := hd.sturdy
  refine ⟨?_, δ, p, i⟩
  evt [wt, hv, g, i, f, hc.period] with w r g i f pe
  obtain ⟨a, b⟩ := w.surround sd.toSound g f
  exact ⟨r.symm ▸ hd.rates, hd.sturdy, ⟨δ, p, i⟩, g, pe.symm ▸ hd.echo, a, b⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
