module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctGeo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdLensAround -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter.Pilot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensTrack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitHalo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Through -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.RimAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

-- internal

/-!
# Duct geography

* Around final exit, and hence by outflow along whole duct, we
  are in the appropriate working cylinder.
* Clearances from the nominal kit.
* Duct adapter from remaining time to destination birth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

-- begin internal

open scoped Accelerate

section
namespace Lens
open Ep Filter Topology Gauge

namespace Travel
open scoped Dominance Epoch EvRW VDom
open Kit Kit.Encounter Set

epoch_bundle Pass where
  bg := background
  plans := built_all
  track := ductTracks
  low := lowBook
  wedge := wedges

attribute [local instance] Pass.bg Pass.low Pass.track
variable [Epoch] [Pass] {p : ℋ Port} {i : ℋ ℤ} {x : ℋ (X 4)}

lemma pilot (h : Ev (board.HasOut p)) (i : ℋ ℤ) : Pilot p i :=
  ⟨h, (Pass.plans p h i).toDuctGood, DuctTracks.track i h, (Pass.plans p h i).start⟩

/-! ### Outflow on the work cylinders -/

omit [Epoch] [Pass] in
lemma vector_future {d : Duct} {g : X 4 → Mat 4} {q : X 4} (w : d.Works g q) :
    Future (g (d.emb q)) dtCov
      (vector (g (d.emb q)) (Ray.dir (d.pose (d.emb q))).2) := by
  have e := w.flows.good
  have b := vector_dir e
  rw [← e.tick_eq, ← e.base] at b
  have a := e.future_base le_rfl
  rw [← b, w.flow_event] at a
  rw [w.pose]
  exact a

variable (h : Pilot p i)
include h

local notation "D" => duct p i

/-- Work membership propagates backwards on each ray. Apply the rim
barrier; metric-close on the work set, hence strictly outward at its
boundary. -/
lemma earlier {a : ℝ} (l : a ∈ levels) (u : a ≤ 60) {q r : ℋ (X 4)}
    (hq : Duct.Here D q) (hr : Duct.Here D r) (tail : Ev (X.tail q = X.tail r))
    (le : Ev (q 0 ≤ r 0)) (e : Ev ((D).emb r ∈ work a)) :
    Ev ((D).emb q ∈ work a) := by
  let f : ℋ (ℝ → X 4) := fun t => (D).emb (X.cons t (X.tail q))
  obtain ⟨C, pc, aC⟩ := Pass.wedge.geom_pos
  have c : Ev (∀ t ∈ Icc (q 0) (r 0), ContinuousAt f t ∧
      (f t ∈ work a → radial (f t) = a * rimDelta → 0 < deriv (radial ∘ f) t)) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    have g := hq.time_between hr (t := t) (ht.mono fun e => Icc_subset_uIcc e)
    refine ((h.deriv g).mono fun d => d.continuousAt).and (Ev.imp_iff.mpr fun w => ?_)
    have err : Ev (dist (ER.tensor g0 (f t)) (station.G .inner (f t)) ≤ rimDelta / C) := by
      have st := LowBook.tensor_close (f t) (w.mono fun b => mono_work u b)
      vdom [a_pos, st, pc, Pass.wedge.deltaPos, Pass.wedge.deltaMag]
    evt [aC, w, err, h.deriv g, (h.good.clear.sound g).works] with aC w err d r
    intro top
    have reg := (aC.reg (f t) trivial).diff le_top
    rw [(reg.hasFDerivAt.comp_hasDerivAt t d).deriv, map_smul, smul_eq_mul]
    exact mul_pos r.speed (aC.work_speed l w top r.temporal err zero_lt_one (vector_future r))
  evt [le, e, tail, c, aC]
  simpa [f] using aC.upstream l le (by simpa [f, tail]) c

/-! ### Final stem -/

local notation "j" => i + board.shift p

lemma exit :
    ∃ k : ℝ, 0 < k ∧ Ev (birth (j) + k ≤ (D).stop) := by
  obtain ⟨_, hc, b, e, _⟩ := h.final_stem
  obtain ⟨k, p, m⟩ := stop_after hc
  refine ⟨_, p, ?_⟩
  evrw [← b, e]
  exact m

lemma duration : ordinary.Dom ((D).stop - birth (j)) 1 := by
  obtain ⟨c, hc, b, e, _⟩ := h.final_stem
  obtain ⟨C, pc, a⟩ := atlas
  have u : Ev ((D).stop ≤ birth (j) + design.B) := by
    evt [a, hc, b, e]
    rw [e, ← b]
    have f := a.flight hc
    exact le_trans (le_trans (le_add_of_nonneg_right (inv_pos.mpr pc).le)
      (f.exit (levN 50)).finish)
      (f.knot.escape f.unit (by rw [← f.launch]; simp [Ray.event])).2
  obtain ⟨k, _, l⟩ := exit h
  vdom [l, u]

lemma stop : ordinary.Dom ((D).stop - mark (j)) 1 := by
  have b := duration h
  unfold birth at b; vdom [b]

/-- Around exit, locate using that stem's exit through level 50,
and the margin between levels. -/
lemma at_stop (hx : Duct.Inside D x) (b : ¬ K.Lo 0 (x 0 - (D).stop)) :
    Ev (x ∈ work 51) ∧ Ev (x ∉ work 49) := by
  obtain ⟨c, hc, _, e, f⟩ := h.final_stem
  obtain ⟨k, pk, l⟩ := exit h
  let y : ℋ (X 4) := c.pt (c.stop 50)
  have xy : Close x y := by
    unfold y
    have t : Close (x 0) (c.stop 50) := by vdom [b, e]
    vdom [cast_pt hc t, (f x hx (by vdom [l, pk, b])).point]
  obtain ⟨_, _, a⟩ := atlas
  obtain ⟨C, pc, w⟩ := Pass.wedge.geom_pos
  have d : Ev (dist x y ≤ rimDelta / C) := by
    vdom [xy, pc, Pass.wedge.deltaPos, Pass.wedge.deltaMag]
  rw [← Ev.and_iff]
  evt [a, hc, w, d]
  have m := (a.flight hc).exit (levN 50)
  have hy : y ∈ work 50 := (m.work_iff _).mpr le_rfl
  constructor
  · exact interior_subset <| (w.work 50 (levN 50)).margin 51 (levN 51) (by norm_num) y
      hy (Metric.mem_closedBall.mpr (by norm_num; exact d))
  · intro h
    have : y ∈ interior (work 50) :=
      (w.work 49 (levN 49)).margin 50 (levN 50) (by norm_num) x h
        (Metric.mem_closedBall.mpr (by rw [dist_comm]; norm_num; exact d))
    exact ((w.work_interior_iff (levN 50) hy).mp this).ne m.radial_eq

/-- In fact work 51 covers. Either already in a terminal collar,
or propagate from the stop section with the same labels. -/
lemma works (hx : Duct.Inside D x) : Ev (x ∈ work 51) := by
  by_cases b : Ev ((D).time x ≤ (D).stop)
  · have q := h.good.clear
    let r : ℋ (X 4) := X.cons (D).stop (X.tail ((D).back x))
    have m : Duct.Here D r := q.here (q.stop.mono fun p => ⟨p.le, le_rfl⟩) hx.here.labels
    have c : ¬ K.Lo 0 (((D).emb r) 0 - (D).stop) := (q.sound m).clock
    have e := earlier h (levN 51) (by norm_num) hx.here m (.all (by simp [r])) b
      (at_stop h (q.inside m) c).1
    evrw [hx.eq] at e; exact e
  · exact (at_stop h hx (by vdom [b, h.clock hx, h.before hx])).1

/-! ### Clearances -/

lemma away (hx : Duct.Inside D x) (a : Spacious x) : DuctAway x := by
  have w := works h hx
  have y : OffAxis x := a.off
  unfold Spacious at a
  have b : ¬ Cv (dist x (station.orbit.ray (x 0))) 0 := by
    rw [cv_zero_iff]; dominance! only [a]
  have w' : Ev (x ∈ work 58) := w.mono fun b => mono_work (by norm_num) b
  refine ⟨LowBook.exact_away x w' b,
    (Pass.wedge.off_iff x (levEv 55)).mp y, ?_⟩
  have e := Pass.wedge.away_cavity (levEv 51) w b
  have e : Ev (x ∈ wedge 51) := e.mono fun h => Wpunct_subset _ h
  obtain ⟨_, ⟨p, q⟩, r⟩ := Pass.wedge.margin (levN 51) (levN 58) (by norm_num) e y
  exact ⟨_, p.mono And.left, q, r⟩

variable {c : ℋ Cast} {t : ℋ ℝ}
omit h

omit [Pass] in
lemma distinct [Cur] {p : Port} {i : ℤ} {c : Cast} {t : ℝ} (b : OnTrack p i c t) :
    (∀ l, c ≠ Cast.rule l) ∧ (board.Regular p → board.WF → ¬ c.Printing) := by
  refine ⟨by cases b <;> simp, ?_⟩
  rintro r w ⟨p', i', e, k⟩
  cases b with
  | launch => cases e; exact r.2 k
  | arrive hp _ => cases e; exact w.separate _ (w.target p hp) k.choose_spec.1
  | bend => cases e

lemma far_track (f : Follow p i x c t) (r : Ev (board.Regular p)) : Spacious x := by
  have np : Ev (¬ c.Printing) := by
    evt [r, f.track, wf] with r b w
    exact (distinct b).2 r w
  exact (Spacious.track Encounter.Background.spacing f.track np).move Pass.wedge.toRims f.point

omit [Pass] in
lemma rural_of (h : OffBend x) : rural x :=
  fun l o => h l.bend (o.mono fun o => mem_bends.mpr ⟨l, o, rfl⟩)

include h

/-- Basic clearances given macroscopic separation from the axis.
For ruling clearance, use collision of nominal casts as in Compass. -/
lemma normal (hx : Duct.Inside D x) (f : Spacious x) :
    DuctAway x ∧ (OffBend x → Clear x) := by
  obtain ⟨_, _, m⟩ := h.follow hx
  have a := away h hx f
  refine ⟨a, fun r => ?_⟩
  refine clear_of_avoid a.axis fun l s n b => ?_
  have y := Spacious.contact Encounter.Background.spacing Pass.wedge.toRims f m.here m.point
    n b (m.track.mono fun h => (distinct h).1 _)
  vdom [y.1, rural_of r l n.ok]

lemma birth_pt (hx : Duct.Inside D x) (e : ¬ K.Lo 0 (x 0 - (D).birth)) :
    Close x (Cast.stem p i).knot.pt := by
  have m : Close (x 0) (birth i) := by vdom [e, h.start]
  have u : Close (x 0) (Cast.stem p i).u := m
  vdom [(h.early hx m).point, (Encounter.Background.spacing.cast_base h.cast u).1]

/-- Near birth, close to the nominal knot. Hence away from axis, and
knot separation gives bend clearance. -/
lemma launch (hx : Duct.Inside D x) (e : ¬ K.Lo 0 (x 0 - (D).birth)) :
    DuctAway x ∧ Clear x ∧ OffBend x := by
  have b := birth_pt h hx e
  obtain ⟨_, _, a⟩ := atlas
  have k := (a.and h.cast).mono fun z => (z.1.flight z.2).knot.ok
  have f := (Spacious.knot Encounter.Background.spacing k).move Pass.wedge.toRims b
  have r : OffBend x := by
    intro w hw
    obtain ⟨l, hl⟩ := Ev.exists_iff.mp (hw.mono fun h => mem_bends.mp h)
    evrw [← hl.mono And.right]
    change K.Lo 0 (x - l.pt)
    by_contra z
    have y := Encounter.Background.spacing.wiring.knot
      k (b := Knot.bend l) (hl.mono And.left)
      (by change Close _ l.pt; vdom [z, b])
    exact Ev.const_iff.mp (y.mono (fun y => show False from by cases y))
  have n := normal h hx f
  exact ⟨n.1, n.2 r, r⟩

/-! ### Adapter -/

/-- Within this radius of a bend, a track must be the owning wire. -/
def Owns [Cur] (δ : ℝ) : Prop :=
  ∀ p i c t (l : Kit.Lens), OnTrack p i c t → l.Ok →
    dist (c.pt t) l.pt ≤ δ → l.track = p ∧ l.epoch = i

omit h in
open Fourth.Bad in
lemma buffer : ∃ δ : ℋ ℝ, Room δ ∧ Ev (Owns δ) := by
  refine Room.spill _ (Sat.ev Owns) fun δ _ d => ?_
  unfold Owns
  simp only [Ev.forall_iff, Ev.imp_iff]
  exact fun _ _ _ _ _ track ok close =>
    Encounter.Background.spacing.traffic.lens track ok (by vdom [Tiny.iff.mp d, close])

/-- Close to a bend, ownership gives the matching of remaining
time up to O(1). Hence the exponential prices agree up to subpower. -/
lemma adapt (hx : Duct.Inside D x)
    {δ : ℋ ℝ} (pδ : Ev (0 < δ)) (mδ : K.Lo 0 δ) (b : Ev (Owns δ))
    {w : ℋ Scan.Bend} (hw : Ev (w ∈ bends))
    (e : Ev (dist x w.pt ≤ min (δ/2) 1)) :
    K.Mag 0 (Real.exp (((D).stop - x 0) - w.remaining)) := by
  obtain ⟨l, hl⟩ := Ev.exists_iff.mp (hw.mono fun h => mem_bends.mp h)
  evrw [← hl.mono And.right] at e
  evrw [← hl.mono And.right]
  change Ev (dist x l.pt ≤ _) at e
  obtain ⟨c, t, f⟩ := h.follow hx
  have d : Ev (dist (c.pt t) l.pt ≤ δ) := by
    vdom [e, mδ, pδ, f.point]
  have r : Ev (l.bend.remaining = birth (j) - l.pt 0) := by
    evt [d, b, hl, f.track] with d b hl ft
    obtain ⟨pl, il⟩ := b _ _ _ _ _ ft hl.1 d
    rw [← pl, ← il]; rfl
  have g : ordinary.Dom (((D).stop - x 0) - l.bend.remaining) 1 := by
    vdom [r, e, duration h]
  obtain ⟨C, g⟩ := g
  have lft := g.mono (fun h => Real.exp_le_exp.mpr (abs_le.mp h).1)
  have rgt := g.mono (fun h => Real.exp_le_exp.mpr (abs_le.mp h).2)
  dominance only [lft, rgt]

lemma geo : DuctGeo p i :=
  let d := Pass.plans p h.out i
  { start := d.start
    stop := stop h
    exit := exit h
    work := works h
    rim := fun hx b => (at_stop h hx b).2
    launch := launch h
    regular := fun hx r =>
      let ⟨_, _, m⟩ := h.follow hx
      normal h hx (far_track m r)
    birth_slow := d.birth_slow
    slow := fun hq r e => d.slow hq r (rural_of e)
    thick_slow := fun hq r e => d.thick_slow hq r (rural_of e) }

omit h in
lemma regions : DuctRegions where
  geo _ h := geo (pilot h _)
  adapter := by
    obtain ⟨δ, ⟨p, m⟩, b⟩ := buffer
    exact ⟨min (δ/2) 1, by vdom [p], by vdom [p, m], fun h hx => adapt (pilot h _) hx p m b⟩

end Travel
end Lens
end

-- end internal

namespace Ep

/-- Geographic estimates for all installed ducts. -/
public theorem ductRegions : Usually DuctRegions := /-impl-/
  Lens.Travel.Pass.usually.mono fun _ => Lens.Travel.regions

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
