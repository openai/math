module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Provision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Audit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorSlow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery.Game
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.Barrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationHigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures

/-!
# Low estimates and collar clearance

Low estimates for patched-solution ingredients from K–M (`Provision`).
Separation: the enlarged overlap (`r.near`) stays away from the marked
ray and from (aligned) nodes. After periodic normalization, this follows
from positivity of the **base** horizon gap on the overlap, nonpositivity
on both the base ray and the base nodes, and chart convergence.
Gives also outflow condition (`past`) and temporal function (`clock`)
for radial uniqueness here.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Surgery

open Set Filter
open scoped Topology

open Cyl ER Focus Aug Wedge

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue}
  {K : Scale} {a p : ℋ (Play c)} {x : ℋ (X 4)}

section
omit [c.Ready]

namespace Provision

variable (h : Provision j v K a p)
include h

lemma companion : Companion v K a p :=
  h.toPresented.companion h.retune h.correction.toEdited

lemma audit : Ev (Audit j.root j.D p) := by
  let g := h.correction.host
  evt [g.candidate, g.stage, g.settings, h.zero] with cand st set zero
  have fits : Fits j.root j.D p :=
    ⟨congrArg Stage.D st, congrArg Stage.par st, congrArg Stage.L st, zero, set, cand.solves⟩
  exact ⟨fits, cand.solves.charts, st.symm ▸ g.valid, h.deck.good⟩

lemma rates : Ev (p.rates = j.root.v) := by
  evt [h.retune.speed, h.approx.fixed] with he ha
  exact he.trans ha.2

end Provision

section
open scoped Dominance

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞} {f : ℋ (E → F)} {z : ℋ E}

/-- Exponent of smallness for chart differences etc. -/
@[expose] def gain {c : Source.Config} (j : Job c) := ((j.order : ℝ) + 1)/4

lemma drift_pds (h : K.g.Sym k f z 1 (j.drift K.val))
    (w : List ι) (hw : w.length ≤ k) :
    K.Bd (-gain j) (pds w f z) := by
  have hb := h.bound w hw
  simp only [Job.drift, Focus.a] at hb
  unfold gain
  dominance

lemma cvjet_drift {g : E → F} {y : E}
    (h : K.g.Sym k (f-g) z 1 (j.drift K.val))
    (hg : CAt k g y) (hc : Cv z y) : CvJet k f z g y :=
  (CvJet.fixed hg hc).perturb_scale h (Companion.fee K j)

lemma Slow.cv {f : ℋ (X 4 → F)} {g : X 4 → F} {n : ℕ} {b : ℝ} {y}
    (h : Slow K b n (f-g) x) (hb : b < 0) (hx : Cv x y) (hg : CAt n g y) : CvJet n f x g y :=
  (CvJet.fixed hg hx).perturb_scale h.sym (by dominance only [hb])

end

private lemma watch_mid : (watch c : ℕ∞) ≤ mid c := by norm_cast; unfold watch mid; omega

end

namespace Provision
open scoped Source.Config
variable (h : Provision j v K a p)
include h

omit [c.Ready] in
lemma chart : j.base.Charts (watch c) := by
  have hg := h.deck.good.solves.charts.lower watch_mid
  exact ⟨hg.pose_valid, hg.pose_reg, hg.pose_per⟩

lemma cv_phi {y} (hc : Cv x y) : CvJet (watch c) p.phi x j.base.phi y :=
  cvjet_drift (h.companion.sym_phi x) (h.chart.phi_reg _) hc

lemma cv_psi {y} (hc : Cv x y) : CvJet (watch c) p.psi x j.base.psi y :=
  cvjet_drift (h.companion.sym_psi x) (h.chart.psi_reg _) hc

lemma cv_pose (t : ℋ ℝ) (u) (hc : Cv t u) :
    CvJet (c.N+2) p.pose t j.root.orbit.pose u :=
  (h.companion.slotsCv hc).fst.fst.lower (by budget c [])

lemma placed {b : ℝ} (hb : b ≤ gain j) : Placed j.root K b p := by
  intro w hw y
  have hw' : (w.length : ℕ∞) ≤ watch c := by budget c [hw]
  apply ((drift_pds (h.companion.sym_phi y) w hw').mono (neg_le_neg hb)).congr
  evt [h.audit] with a
  exact pds_sub w (((a.lower watch_mid).phi_reg _).lower hw')
    ((h.chart.phi_reg _).lower hw')

omit [c.Ready] in
lemma psi_domain (hx : Ev (x ∈ p.domain)) : Ev (p.psi x ∈ j.D.wedge) := by
  evt [hx, h.audit] with hx a
  rw [a.mem_domain, a.toFits.domain] at hx
  exact hx

lemma g (hx : Ev (x ∈ p.domain)) : K.Bd (-1/4) (p.g x - j.base.g x) := by
  apply (Scale.bd_iff_dom.mpr (h.companion.whole_duo (h.psi_domain hx)).2.val).congr
  evt [h.audit] with a
  rw [a.phi_psi, Pi.sub_apply]

end Provision

/-- The strict temporal gradient bound, periodic, persists for uniformly
small metric perturbations. Here used on the lab side for radial uniqueness;
also on the outer side for regularity upgrade through the rim. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.PeriodCompact.prevails {L : ℝ} {D : Set (X 4)} (s : PeriodCompact L D)
    {b : ℝ} {r : X 4 → ℝ} {g : TenF} {f : ℋ TenF}
    (pr : Periodic r L) (pg : Periodic g L)
    (cr : COn 1 r D) (cg : ∀ y ∈ D, ContinuousAt g y)
    (h : ∀ y ∈ D, IsTime (tensor g y) dtCov (-grad4 r y))
    (hx : Ev (x ∈ D)) (close : K.Bd b (f x - g x)) (hb : b < 0) :
    Ev (IsTime (tensor f x) dtCov (-grad4 r x)) := by
  have per : Periodic (fun x => (g x, grad4 r x)) L :=
    fun x => Prod.ext (pg x) (funext fun i => per_pds pr [i] x)
  have cont (y) (hy : y ∈ D) : ContinuousAt (grad4 r) y :=
    continuousAt_pi.mpr fun i => ((cr y hy).pd (l := 0) i (by simp)).continuousAt
  obtain ⟨y, hy, c⟩ := s.cv per (fun y hy => (cg y hy).prodMk_nhds (cont y hy)) hx
  have c₁ : Cv (g x) (g y) := c.post continuous_fst.continuousAt
  have c₂ : Cv (grad4 r x) (grad4 r y) := c.post continuous_snd.continuousAt
  have cf : Cv (tensor f x) (tensor g y) :=
    (c₁.perturb_bd close hb).post continuous_unpack.continuousAt
  exact (cf.prodMk_nhds (tendsto_const_nhds.prodMk_nhds c₂.neg)).eventually (h y hy).eventually

namespace Provision

variable (h : Provision j v K a p) {r : Rim}
include h

local notation "H" => (j.root.H Side.inner)

omit [c.Ready] in
lemma gap_tick (n) (x) : gap H (tick j.root.L n x) = gap H x :=
  (gap_periodic (h.deck.good.geo.horPeriodic _)).int_mul n x

omit [c.Ready] in
lemma gap_node (x) (hx : x ∈ j.nodes) : gap H (j.base.phi x) < 0 := by
  obtain ⟨i, n, t, he, ht⟩ := hx
  have ht' : t = j.tv i := sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  rw [← h.gap_tick (-n)]
  have he' := h.chart.phi_shift (-n) x
  rw [show j.base.L = j.root.L from rfl] at he'
  rw [show x + _ = _ from he, ht'] at he'
  change _ = tick _ _ _ at he'
  rw [← he']
  exact (h.guard.lineup.sight i).inside

local notation "Ω" => (Set.ofPred (fun y => gap H (j.base.phi y) ≤ 0))

omit [c.Ready] in
lemma miss_ball (y) (hy : 0 < gap H y) :
    ∃ d > 0, ∀ z ∈ Ω, d ≤ dist z (j.base.psi y) := by
  have ho : ∀ᶠ z in 𝓝 (j.base.psi y), 0 < gap H (j.base.phi z) :=
    (h.chart.phi_reg _).continuousAt.eventually
      ((h.deck.good.geo.horizon .inner).open_gap_pos.mem_nhds (by rwa [h.chart.phi_psi]))
  obtain ⟨d, hd, ho⟩ := Metric.eventually_nhds_iff.mp ho
  exact ⟨_, hd, fun z hz => le_of_not_gt (fun hg => (ho hg).not_ge hz)⟩

/-- Uniform separation in aligned coordinates. The forbidden region `Ω` is
measured using the *base* lab map. -/
lemma separated (b : r.Atlas j.root) (hx : Ev (x ∈ r.near)) : Job.Away Ω (p.psi x) := by
  obtain ⟨n, -, y, hy, hc⟩ := b.near_periodCompact.slip_cv hx
  obtain ⟨d, hd, hm⟩ := h.miss_ball y (b.room _ hy.1)
  let z := (tick j.root.L n x : ℋ (X 4))
  refine ⟨d/2, by positivity, ?_⟩
  have he : Ev (dist (p.psi z) (j.base.psi y) < d/2) :=
    (h.cv_psi hc).val.ev (Metric.ball_mem_nhds _ (by positivity))
  evt [he, h.audit] with he ha
  intro u hu
  let v := tick j.root.L n u
  have eq : p.psi z = tick j.root.L n (p.psi x) := by
    change p.psi (tick j.root.L n x) = _
    rw [← ha.period]
    exact ha.psi_shift _ _
  have hv : v ∈ Ω := by
    have : j.base.phi v = tick j.root.L n (j.base.phi u) := h.chart.phi_shift _ _
    change gap H _ ≤ 0
    rw [this, h.gap_tick]
    exact hu
  rw [show dist (p.psi x) u = dist v (p.psi z) by
    rw [eq]
    simp only [v, tick, dist_add_right, dist_comm]]
  linarith only [he, dist_triangle v (p.psi z) (j.base.psi y), hm v hv]

lemma away (b : r.Atlas j.root) (hx : Ev (x ∈ r.near)) : Job.Away j.nodes (p.psi x) := by
  obtain ⟨d, hd, e⟩ := h.separated b hx
  refine ⟨_, hd, ?_⟩
  evt [e]
  exact fun y hy => e _ (h.gap_node y hy).le

omit [c.Ready] in
lemma sound : j.D.Sound := by
  obtain ⟨_, hs⟩ := h.deck.nest.sturdy
  exact hs.toSound

lemma punct_gap {y : X 4} (hy : gap H (j.base.phi y) ≠ 0) : y ∈ j.D.punct := by
  intro hn
  have eq : y = X.cons (y 0) focus := by
    rw [← h.sound.center, ← hn, X.cons_tail]
  rw [eq] at hy
  exact hy (h.deck.good.gap_ray _)

lemma off_mark {x : X 4} (hx : gap H x ≠ 0) : j.base.psi x ∈ j.D.punct :=
  h.punct_gap (by rwa [h.chart.phi_psi])

lemma punct (b : r.Atlas j.root) : Ev (∀ x ∈ r.near, p.psi x ∈ j.D.punct) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx
  obtain ⟨d, hd, e⟩ := h.separated b hx
  evt [e]
  refine h.punct_gap fun h₀ => ?_
  exact (hd.trans_le (e _ h₀.le)).ne (dist_self _).symm

lemma avoid (b : r.Atlas j.root) : Ev (∀ x ∈ r.near, x ∉ range p.ray) := by
  evt [h.punct b, h.audit] with hp ha
  rintro _ hx ⟨t, rfl⟩
  have hn := hp _ hx
  rw [Play.ray, ha.psi_phi] at hn
  exact hn (by rw [h.sound.center, X.tail_cons])

lemma past (b : r.Atlas j.root) :
    Ev (∀ x ∈ p.domain ∩ r.near, Wave.PastFace (tensor p.g x) p.domain x) := by
  evt [h.punct b, h.audit, h.companion.guards] with hp ha hg
  intro x hx
  apply ha.past
  have hw := ha.mem_domain.mp hx.1
  rw [ha.toFits.domain] at hw
  exact Wedge.Drum.Guards.past h.sound hg hw (hp _ hx.2)

lemma clock (b : r.Atlas j.root) :
    Ev (∀ x ∈ p.domain ∩ r.near, Wave.ClockAt (tensor p.g x) (-r.ρ) x) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro x hx
  have hn : Ev (x ∈ r.near) := hx.mono fun m => m.2
  have hd : Ev (x ∈ p.domain) := hx.mono fun m => m.1
  have ht := b.near_periodCompact.prevails (f := p.g) b.periodic
    (h.deck.good.geometry.periodic .inner)
    (fun _ hy => (b.reg _ hy.1).lower le_top)
    (fun _ hy => (h.deck.good.mid .inner _ hy.1).continuousAt)
    b.radial hn (h.g hd) (by norm_num)
  evt [hx, ht]
  refine ⟨((b.reg _ hx.2.1).lower le_top).neg, ?_⟩
  convert ht using 1
  exact funext fun i => pd_neg ..

end Provision
end Surgery

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
