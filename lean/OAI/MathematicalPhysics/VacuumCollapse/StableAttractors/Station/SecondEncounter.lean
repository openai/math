module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondETile -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeSkyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI

-- internal

/-!
# Encounters of rays

Tests for organizing lineups and their isolation; also used when
two probe jobs are allowed to have an interaction (V J).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
public section
noncomputable section

open StableAttractors.Extensions
open Ray Cyl Veil Kernel _root_.Filter Topology Set

variable {c : Source.Config}

@[expose] section

abbrev Spot := ℝ × Phase 3

/-- Raypoint hypotheses used to test possible intersections. Coordinates
are aligned. -/
structure InView (s : Station c) (x : Spot) : Prop where
  ne : x.2.2 ≠ 0
  inside : s.airGap (event x.1 x.2) < 0
  cross : s.airCross x.1 x.2 ≠ s.mark.orbit.ang 0

def Reaches (s : Station c) (x : Spot) (z : Pt) : Prop :=
  Segment s.glass x.1 (z 0) x.2 (tube 1) ∧
    event (z 0) (flow s.glass 0 x.1 (z 0) x.2) = z

end

variable [c.Ready] {s : Station c} {x y : Spot}

open Wedge

/-! ## Ray limits and properness under echo -/

/-- Comoving position relative to reference time zero. -/
@[expose] def logPos (s : Station c) (x : Pt) := X.tail (uncom focus s.v 0 x)

/-- Predicted limits of rays: a finite point on the arc (off the marked source) or
a point at infinity with the prescribed comoving position. The latter
distinguished from the former by spatial convergence to the focus. -/
@[expose] def RayLimit (s : Station c) (arc : Set Pt) (record : X 3) (z : ℋ Pt) : Prop :=
  (∃ a ∈ arc, X.tail a ≠ focus ∧ Cv z a) ∨
  (X.tail record ≠ 0 ∧ Cv (X.tail z) focus ∧ Cv (s.logPos z) record)

lemma early_or {t u : ℋ ℝ} {b} (hu : Cv u b) (ht : Ev (t ≤ u)) :
    Follows t atBot ∨ ∃ r ≤ b, Cv t r := /-impl-/ by
  by_cases h : ∀ w, Ev (t ≤ w)
  · exact .inl (tendsto_atBot.mpr h)
  right
  obtain ⟨w, hw⟩ := not_forall.mp h
  obtain ⟨r, _, hr⟩ := exists_cv_uIcc (cv_const (a := w)) hu
    ((Ev.not_iff.mpr hw).and ht |>.mono fun ⟨l, u⟩ => Icc_subset_uIcc ⟨le_of_not_ge l, u⟩)
  exact ⟨r, le_of_tendsto_of_tendsto hr hu ht, hr⟩

-- begin internal

omit [c.Ready] in
private lemma step_log (s : Station c) (x n) :
    logPos s (s.step n x) = Wedge.dil s.v (depth s.v (n * s.L) 0) (logPos s x) := by
  simp only [logPos, step, tail_uncom, Pi.add_apply, X.cons_zero, X.tail_add,
    X.tail_cons, add_zero, depth_inv]
  rw [dil_dil (depth_pos ..).le (depth_pos ..).le]
  have he := depth_add s.v (x 0) 0 (n * s.L)
  rw [zero_add] at he
  rw [mul_comm (depth ..), ← he, depth_mul]

private lemma int_constant {n : ℋ ℤ} {r u : ℝ} (hr : r ≠ 0) (h : Cv ((n : ℝ) * r) u) :
    ∃ m : ℤ, Ev (n = m) := by
  have cn : Cv (fun [Cur] => (n : ℝ)) (u/r) := by simpa [hr] using h.div_const r
  obtain ⟨m, hm⟩ := cn.mem_closed Int.isClosedEmbedding_coe_real.isClosed_range
    (Ev.all ⟨_, rfl⟩)
  rw [← hm] at cn
  exact ⟨m, (Int.isClosedEmbedding_coe_real.tendsto_nhds_iff.mpr cn).eventually
    (show ∀ᶠ z in 𝓝 m, z = m by simp)⟩

private def shellTime (s : Station c) (x : X 3) := Real.log (rho s.v (X.tail x))

private lemma tail_constant (hs : s.Good) {n : ℋ ℤ} {x : ℋ Pt} {u v}
    (cx : Cv (logPos s x) u) (cy : Cv (logPos s (s.step n x)) v)
    (hu : X.tail u ≠ 0) (hv : X.tail v ≠ 0) :
    ∃ m : ℤ, Ev (n = m) := by
  have hw := hs.source.weights
  have ha := hw.rho_reg.continuous.comp X.continuous_tail
  have cr z (hz : X.tail z ≠ 0) : ContinuousAt (shellTime s) z :=
    ha.continuousAt.log (hw.rho_pos.mpr hz).ne'
  apply int_constant (u := shellTime s v - shellTime s u)
    (mul_neg_of_pos_of_neg hs.pos (neg_lt_zero.mpr hs.source.pos)).ne
  refine Cv.congr_ev ((cy.post (cr v hv)).sub (cx.post (cr u hu))) ?_
  evt [(cx.post ha.continuousAt).ev (lt_mem_nhds (hw.rho_pos.mpr hu))] with h
  dsimp at h
  rw [step_log, shellTime, shellTime, tail_dil, hw.rho_adil (depth_pos ..).le,
    Real.log_mul (depth_pos ..).ne' h.ne', depth, Real.log_exp]
  ring

-- Two limits related by echoes have an eventually fixed delay;
-- and the nominal arcs, or the records, match up to this echo.

private lemma RayLimit.delay {U V : Set Pt} {r s' : X 3} {z : ℋ Pt} {n : ℋ ℤ}
    (ha : s.RayLimit U r z) (hs : s.Good) (hb : s.RayLimit V s' (s.step n z)) :
    ∃ m, Ev (n = m) ∧
      ((∃ a ∈ U, s.step m a ∈ V) ∨ Wedge.dil s.v (depth s.v (m * s.L) 0) r = s') := by
  have ht : Ev (X.tail (s.step n z) = X.tail z) := .all (by simp [step])
  rcases ha with ⟨u, hu, fu, cx⟩ | ⟨ru, fx, cx⟩ <;>
    rcases hb with ⟨v, hv, fv, cy⟩ | ⟨rv, fy, cy⟩
  · have hn : Cv ((n : ℝ) * s.L) (v 0 - u 0) := by
      simpa [step] using (tendsto_pi_nhds.mp cy 0).sub (tendsto_pi_nhds.mp cx 0)
    obtain ⟨m, e⟩ := int_constant hs.pos.ne' hn
    have he : s.step m u = v :=
      cvEq (cx.add_const _) cy (e.mono fun h => by rw [h]; rfl)
    exact ⟨m, e, .inl ⟨u, hu, he.symm ▸ hv⟩⟩
  · exact (fu (cvEq fy cx.xtail ht).symm).elim
  · exact (fv (cvEq cy.xtail fx ht)).elim
  · obtain ⟨m, e⟩ := tail_constant hs cx cy ru rv
    refine ⟨m, e, .inr (cvEq (cx.post (Wedge.dil_reg _ _ _).continuousAt) cy ?_)⟩
    exact e.mono fun h => by rw [step_log, h]

omit [c.Ready] in
private lemma InView.pilot (hx : s.InView x) : s.Pilot x.1 x.2 := ⟨hx.ne, hx.inside⟩

private lemma InView.rayLimit (hx : s.InView x) (hs : s.Good)
    {t : ℝ} (ht : t ≤ endTime s.G x.1 (s.euler x.1 x.2))
    {u : ℋ Spot} (hu : Cv u x) {v : ℋ ℝ} (hv : Cv v t)
    {z : ℋ Pt} (eq : Ev (s.land u.1 u.2 (z 0) = z)) (hi : Ev (z 0 ≤ v))
    {lo : ℝ} (hl : s.airLabel x.1 x.2 ∈ s.poles → Ev (lo ≤ z 0)) :
    s.RayLimit (s.land x.1 x.2 '' Iic t) (s.flake x.1 x.2).1 z := by
  have b := hx.pilot
  rcases early_or hv hi with h | ⟨r, rt, hr⟩
  · have hn : s.airLabel x.1 x.2 ∉ s.poles := fun hm =>
      ((hl hm).and (h.eventually (eventually_lt_atBot lo))).exists.elim fun _ p => p.2.not_ge p.1
    obtain ⟨c1, c2⟩ := b.frost_cv hs hn hu h
    exact .inr ⟨hs.flake_y (b.tube_mem hs) hx.ne hn,
      c2.congr_ev (eq.mono (congrArg X.tail)), c1.fst_nhds.congr' (eq.mono (congrArg s.logPos))⟩
  · have seg := (b.segment_iff hs).mpr (rt.trans ht)
    have f := seg.1.reg.continuousAt.tendsto.comp
      (hu.fst_nhds.prodMk_nhds (hr.prodMk_nhds hu.snd_nhds))
    exact .inl ⟨_, ⟨r, rt, rfl⟩, fun e => hx.cross ((b.land_focus hs seg).mp e).2,
      (hr.xcons f.fst_nhds).congr' eq⟩

private lemma InView.limit (hx : s.InView x) (hs : s.Good) {u : ℋ Spot} (hu : Cv u x)
    {z : ℋ Pt} (hz : Ev (s.Reaches u z)) {lo : ℝ}
    (hl : s.airLabel x.1 x.2 ∈ s.poles → Ev (lo ≤ z 0)) :
    s.RayLimit
      (s.land x.1 x.2 '' Iic (endTime s.G x.1 (s.euler x.1 x.2))) (s.flake x.1 x.2).1 z := by
  have b := hx.pilot
  refine hx.rayLimit hs le_rfl hu (hu.post (b.end_reg hs).continuousAt) (hz.mono (·.2)) ?_ hl
  evt [hz, hu.ev (b.near hs)] with r k
  exact (k.segment_iff hs).mp r.1

private lemma local_bound {α β : Type} [TopologicalSpace α] [FirstCountableTopology α] {x : α}
    [Preorder β] [IsCountablyGenerated (atTop : Filter β)] [NeBot (atTop : Filter β)]
    {P : β → α → Prop} (h : ∀ (N : ℋ β) (u : ℋ α), Follows N atTop → Cv u x → Ev (P N u)) :
    ∃ N, ∀ᶠ a in 𝓝 x, P N a := by
  have : ∀ᶠ w in atTop ×ˢ 𝓝 x, P w.1 w.2 := eventually_of_follows fun _ hw => h _ _ hw.fst hw.snd
  exact this.curry.exists

-- end internal

/-- Uniformly near any two nominal launches with good crossings, joint
events up to echo have bounded echo delay. A launch whose nominal past
label is a pole must only be followed down to a fixed lower time `lo`. -/
theorem InView.bounded_delay (hx : s.InView x) (hy : s.InView y)
    (hs : s.Good) (lo : ℝ) :
    ∃ N : ℕ, ∀ᶠ w in 𝓝 (x, y), ∀ (n : ℤ) (z : Pt),
      s.Reaches w.1 z → s.Reaches w.2 (s.step n z) →
      (s.airLabel x.1 x.2 ∈ s.poles → lo ≤ z 0) →
      (s.airLabel y.1 y.2 ∈ s.poles → lo ≤ s.step n z 0) →
      |n| ≤ (N : ℤ) := /-impl-/ by
  refine local_bound fun N w hN hw => ?_
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro n z ha hb h1 h2
  obtain ⟨m, he, -⟩ :=
    (hx.limit hs hw.fst_nhds ha (fun p => h1 (Ev.all p))).delay hs
      (hy.limit hs hw.snd_nhds hb (fun p => h2 (Ev.all p)))
  evt [he, hN.eventually (eventually_ge_atTop m.natAbs)] with he hN
  rw [he, ← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hN

/-- Limiting records differ if past labels differ (on good labels). -/
theorem Good.records_ne (hs : s.Good)
    (hx : s.InView x) (hy : s.InView y)
    (hpx : s.airLabel x.1 x.2 ∉ s.poles) (hpy : s.airLabel y.1 y.2 ∉ s.poles)
    (hne : s.airLabel x.1 x.2 ≠ s.airLabel y.1 y.2) :
    (s.flake x.1 x.2).1 ≠ (s.flake y.1 y.2).1 := /-impl-/
  fun e => hne ((hs.flake_y_inj (hx.pilot.tube_mem hs) hx.ne hpx
    (hy.pilot.tube_mem hs) hy.ne hpy).mp (congrArg X.tail e))

/-- If past records differ, all interactions even with sufficiently
thin launch bundles are in compact time. -/
theorem InView.bounded_time (hx : s.InView x) (hy : s.InView y) (hs : s.Good)
    (hpx : s.airLabel x.1 x.2 ∉ s.poles) (hpy : s.airLabel y.1 y.2 ∉ s.poles)
    (hne : (s.flake x.1 x.2).1 ≠ (s.flake y.1 y.2).1) :
    ∃ T : ℝ, ∀ᶠ w in 𝓝 (x, y), ∀ z : Pt, s.Reaches w.1 z → s.Reaches w.2 z →
      |z 0| ≤ T := /-impl-/ by
  refine local_bound fun T w hT hw => ?_
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro z ha hb
  have bound (p) (hp : Cv z p) : Ev (|z 0| ≤ T) := by
    evt [(tendsto_pi_nhds.mp hp 0).abs.eventually (ge_mem_nhds (lt_add_one _)),
      hT.eventually (eventually_ge_atTop (|p 0| + 1))] with a b
    exact le_trans a b
  rcases hx.limit hs hw.fst_nhds ha (lo := 0) (fun h => (hpx h).elim) with
    ⟨_, _, _, c⟩ | ⟨_, _, c⟩
  · exact bound _ c
  rcases hy.limit hs hw.snd_nhds hb (lo := 0) (fun h => (hpy h).elim) with
    ⟨_, _, _, d⟩ | ⟨_, _, d⟩
  · exact bound _ d
  exact (hne (tendsto_nhds_unique c d)).elim

/-! ## Intersection uniqueness

Two intersections on a common leg would identify the rays. The
optical clock of that leg would take equal values at both, hence have
zero derivative on the second ray at an off-vertex endpoint. -/

open Cyl.Cone
local notation "G" => (s.G Side.inner)
variable {R : ℝ}

-- begin internal

private lemma single_leg (hs : s.Good) (hl : s.Lobby R) {v t u : ℝ}
    (hne : t ≠ u) (hw : t ≠ v) (side : 0 ≤ (t - v) * (u - v))
    {z w : Phase 3} (hx : event v z ∈ tube R)
    (ft : Segment G v t z (tube 1)) (fu : Segment G v u z (tube 1))
    (seg : Segment G t u w (tube 1))
    (ex : event t w = event t (flow G 0 v t z))
    (ey : event u (flow G 0 t u w) = event u (flow G 0 v u z)) :
    pastLabel s.G s.H v z = pastLabel s.G s.H t w := by
  let a := fun _ : ℝ => z.1
  have ha : IsLine 1 s.G R a := hl.cone.vertical z.1 (tube_mem_cons.mp hx) _
  have g := ft.1.start.metric.eventually_temporal.self_of_nhds
  let d := Sky.label (G (event v z)) z.2
  have hd : d ∈ shell 3 := g.label_mem ft.1.start.snd_ne
  obtain ⟨r, hr, hdil⟩ : ∃ r > (0 : ℝ), Cone.start s.G a v d = Ray.dil r z :=
    Sky.phase_label g ft.1.start.snd_ne
  have bounds (p) (f : Segment G v p z (tube 1)) : p ≤ endTime s.G v (Cone.start s.G a v d) := by
    have exits : Exits s.G v (Cone.start s.G a v d) := hl.cone.shot_exits hx hd
    exact (exits.inner_iff (hl.cone.good.of_le (by decide))).mp (by rw [hdil]; exact f.to_dil hr)
  obtain ⟨l, he, ht, hu⟩ : ∃ l : Leg, l.side = .inner ∧ t ∈ times s.G l a v d ∧
      u ∈ times s.G l a v d := by
    rcases mul_nonneg_iff.mp side with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨.future, rfl, ⟨sub_nonneg.mp h1, bounds t ft⟩, sub_nonneg.mp h2, bounds u fu⟩
    · exact ⟨.past, rfl, sub_nonpos.mp h1, sub_nonpos.mp h2⟩
  have ride_eq (p) (f : Segment G v p z (tube 1)) :
      ride s.G l a v d p = Ray.dil r (flow G 0 v p z) := by
    rw [ride, he, through, hdil, f.1.flow_dil hr]
  have rigid := hl.cone.emit_rigid ha hd ht (.inr hw) (r := u) (w := w)
  have eq : event u (flow G 0 t u w) = hit s.G l a v d u := by
    rw [hit, ride_eq _ fu, ey]; rfl
  rw [he, eq] at rigid
  have ang_eq := rigid seg (by rw [hit, ride_eq _ ft, ex]; rfl)
    (hl.cone.region ha hd hu) (hl.cone.emit_hit ha hd hu) hne
  rw [ride_eq _ ft] at ang_eq
  have phase : dflow G v t z = Ray.dir w :=
    Prod.ext (by simpa [event] using! congrArg X.tail ex.symm) ((ang_smul hr _).symm.trans ang_eq)
  have attr := hs.biAttractor.attractor .inner
  refine (attr.label_dflow ft).symm.trans ?_
  rw [phase]
  exact attr.label_dir t (by simpa [event] using seg.start) seg.1.start.snd_ne

-- end internal

/-- With distinct past labels, at most one intersection on one leg
of the lobby ray. -/
theorem Lobby.not_two {R : ℝ} (h : s.Lobby R) (hs : s.Good)
    (hx : event x.1 x.2 ∈ tube R) {a b : Pt}
    (ha : s.Reaches x a) (hb : s.Reaches x b)
    (ha' : s.Reaches y a) (hb' : s.Reaches y b)
    (side : 0 ≤ (a 0 - x.1) * (b 0 - x.1))
    (hne : s.airLabel x.1 x.2 ≠ s.airLabel y.1 y.2) :
    a = b := /-impl-/ by
  have hb0 {a b : Pt} (ha : s.Reaches x a) (hb : s.Reaches x b)
      (ha' : s.Reaches y a) (hb' : s.Reaches y b)
      (side : 0 ≤ (a 0 - x.1) * (b 0 - x.1)) (ne : a 0 ≠ b 0) (hw : a 0 ≠ x.1) : False := by
    have sa := hs.euler_segment.mpr ha.1
    have sb := hs.euler_segment.mpr hb.1
    have pa := hs.euler_segment.mpr ha'.1
    have pb := hs.euler_segment.mpr hb'.1
    apply hne
    refine (single_leg hs h ne hw side ?_ sa sb (pa.change pb) ?_ ?_).trans
      ((hs.biAttractor.attractor _).label_flow pa)
    · rw [h.euler_eq hs hx]; exact hx
    · rw [hs.euler_flow ha'.1, hs.euler_flow ha.1, hs.event_euler, hs.event_euler, ha'.2, ha.2]
    · rw [pa.1.flow_change pb.1, hs.euler_flow hb'.1, hs.euler_flow hb.1,
        hs.event_euler, hs.event_euler, hb'.2, hb.2]
  by_cases he : a 0 = b 0
  · exact ha.2.symm.trans (by rw [he, hb.2])
  by_cases e : a 0 = x.1
  · exact (hb0 hb ha hb' ha' (by rwa [mul_comm]) (Ne.symm he) (fun h => he (e.trans h.symm))).elim
  exact (hb0 ha hb ha' hb' side he e).elim

/-! ## Sight and lineup -/

/-- At the lobby, it suffices to check the labels for forming a beam. -/
theorem Lobby.sight {R : ℝ} (h : s.Lobby R) (hs : s.Good)
    {p : Port} (hi : s.Inlet R p) (hu : p.2 ∈ shell 3)
    (hc : s.cross p ≠ s.mark.orbit.ang 0) :
    s.Sight p := /-impl-/ by
  have r := h.rayPass hs hi.rad.le hi.ne
  refine ⟨hu, h.inside hs hi.rad.le, h.quiet hs hi.rad.le, ?_, ?_, ?_, r.past⟩
  · rw [h.past_eq hs hi.rad.le]; exact hi.past
  · rw [h.cross_eq hs hi.rad.le]; exact hc
  · intro _ t ht hn
    rcases le_total t p.time with l | l
    · exact r.rank .past t l (.inr hn)
    have m := (h.at_reach hs hi.rad.le hi.ne).1.2
    rw [← h.euler_aim hs hi.rad.le] at m
    exact r.rank .future t ⟨l, ht.trans m⟩ (.inr hn)

theorem Sight.view {p : Port} (hp : s.Sight p) (hs : s.Good) :
    s.InView (p.time, s.aim p) := /-impl-/ by
  have b := hs.aim_pilot hp.inside (ne_zero_of_mem_shell hp.unit)
  exact ⟨b.ne, b.inside, hp.cross⟩

namespace Sight
variable {p : Port} (hp : s.Sight p) (hs : s.Good)
include hp hs

lemma record_y : X.tail (s.record p) ≠ 0 := /-impl-/
  hs.flake_y ((hp.view hs).pilot.tube_mem hs) (hp.view hs).ne hp.tail

lemma record_echo (n : ℤ) : s.record (p.shift (n * s.L)) =
    Wedge.dil s.v (depth s.v (n * s.L) 0) (s.record p) := /-impl-/ by
  have b := (hp.view hs).pilot
  change s.Pilot p.time (s.aim p) at b
  rw [record, Lobby.aim_shift hs, Lobby.time_shift, hs.flake_echo (b.tube_mem hs) b.ne hp.tail]
  rfl

lemma record_unique (n : ℤ) (h : s.record (p.shift (n * s.L)) = s.record p) : n = 0 := /-impl-/ by
  have w := hs.source.weights
  have e := congrArg (fun v => rho s.v (X.tail v)) h
  rw [hp.record_echo hs, tail_dil, w.rho_adil (depth_pos ..).le] at e
  have d : depth s.v (n * s.L) 0 = 1 :=
    mul_right_cancel₀ (w.rho_pos.mpr (hp.record_y hs)).ne' (by rwa [one_mul])
  simpa [depth, hs.source.pos.ne', hs.pos.ne'] using d

lemma rim_reaches {x : Pt} (hx : x ∈ s.rimArc p) : s.Reaches (p.time, s.aim p) x := /-impl-/ by
  obtain ⟨t, ht, rfl⟩ := hx
  have e : p.hit s.glass t 0 = t := by simp [Port.hit, Sky.hit, event]
  rw [Reaches, e]
  exact ⟨(hp.view hs).pilot.flight hs ht, rfl⟩

/-- Limits for rays tending to a nominal sight through its crossing. -/
lemma rayLimit {u : ℋ Spot} (hu : Cv u (p.time, s.aim p))
    {v : ℋ ℝ} (hv : Cv v (s.reach p)) {z : ℋ Pt}
    (eq : Ev (event (z 0) (flow s.glass 0 u.1 (z 0) u.2) = z)) (hi : Ev (z 0 ≤ v)) :
    s.RayLimit (s.rimArc p) (s.record p) z := /-impl-/ by
  have b := (hp.view hs).pilot
  exact (hp.view hs).rayLimit hs ((b.segment_iff hs).mp (b.flight hs le_rfl))
    hu hv eq hi (lo := 0) (fun h => (hp.tail h).elim)

end Sight

lemma Lineup.isolate_limit {N : ℕ} {p : Fin N → Port} (hp : s.Lineup p) (hs : s.Good)
    {i j : Fin N} {n : ℋ ℤ} {z : ℋ Pt}
    (hi : s.RayLimit (s.rimArc (p i)) (s.record (p i)) z)
    (hj : s.RayLimit (s.rimArc (p j)) (s.record (p j)) (s.step n z)) :
    Ev (i = j ∧ n = 0) := /-impl-/ by
  obtain ⟨m, e, h⟩ := hi.delay hs hj
  evt [e] with e
  rw [e]
  rcases h with ⟨a, ha, hb⟩ | h
  · exact hp.miss i j m a ha hb
  · exact hp.distinct i j m (((hp.sight i).record_echo hs m).trans h)

/-! ## Tile for a singleton -/

set_option linter.unusedSectionVars false in -- preserve uniform [Ready] API
lemma step_neg (s : Station c) (z) (n : ℤ) : s.step (-n) (s.step n z) = z := /-impl-/ by
  simp [step, add_assoc, ← X.cons_add]

-- begin internal

omit [c.Ready] in
private lemma step_tile_here (s : Station c) (k : ℤ) (n : ℕ) (x) :
    (s.tile n).step k x = s.step (k * n) x := by
  have : (s.tile n).L = n * s.L := rfl
  simp [step, this, mul_assoc]

-- end internal

lemma Good.phi_step (hs : s.Good) (k : ℤ) (x) :
    s.orbit.phi (s.step k x) = s.step k (s.orbit.phi x) := /-impl-/
  hs.phi_echo_int k x

lemma Quiet.tile_clear {x : Pt} (h : s.Quiet x) (hs : s.Good) (n : ℕ) : (s.tile n).Quiet x := /-impl-/ by
  obtain ⟨u, hu, d, hd, g⟩ := h
  refine ⟨u, hu, d, hd, g.tiled ?_⟩
  rintro i _ y hy ⟨z, hz, rfl⟩
  obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.mp hz
  refine hy ⟨_, mem_iUnion.mpr ⟨k * n - i, w, hw, rfl⟩, ?_⟩
  change s.orbit.phi _ = s.orbit.phi _ + X.cons (-(i * s.L)) 0
  rw [step_tile_here, hs.phi_step, hs.phi_step]
  simp [step, sub_eq_add_neg, add_mul, add_assoc, ← X.cons_add]

lemma Sight.tile_clear {p : Port} (hp : s.Sight p) (hs : s.Good)
    {n : ℕ} (hn : 0 < n) : (s.tile n).Sight p := /-impl-/ by
  refine ⟨hp.unit, hp.inside, hp.quiet.tile_clear hs n, ?_, hp.cross, hp.rank, hp.past⟩
  rw [hs.poles_tile n hn]; exact hp.tail

lemma InView.zero_delay (hx : s.InView x) (hy : s.InView y) (hs : s.Good) (lo : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ w in 𝓝 (x, y), ∀ (k : ℤ) (z : Pt),
      s.Reaches w.1 z → s.Reaches w.2 ((s.tile n).step k z) →
      (s.airLabel x.1 x.2 ∈ s.poles → lo ≤ z 0) →
      (s.airLabel y.1 y.2 ∈ s.poles → lo ≤ (s.tile n).step k z 0) →
      k = 0 := /-impl-/ by
  obtain ⟨N, h⟩ := hx.bounded_delay hy hs lo
  filter_upwards [eventually_gt_atTop N] with n hn
  filter_upwards [h] with w hw
  intro k z
  rw [step_tile_here]
  intro ha hb la lb
  have hi := hw _ z ha hb la lb
  by_contra hk
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n)] at hi
  exact (Int.ofNat_lt.mpr hn).not_ge
    ((le_mul_of_one_le_left (Int.natCast_nonneg _) (Int.one_le_abs hk)).trans hi)

/-- A singleton probe can use any sufficiently large period multiple. -/
theorem Sight.tile_one {p : Port} (hp : s.Sight p) (hs : s.Good) :
    ∀ᶠ n : ℕ in atTop, (s.tile n).Lineup (fun _ : Fin 1 => p) := /-impl-/ by
  filter_upwards [eventually_gt_atTop 0, (hp.view hs).zero_delay (hp.view hs) hs 0] with n hn h
  have p' := hp.tile_clear hs hn
  refine ⟨fun _ => p', ?_, fun i j k e =>
    ⟨Subsingleton.elim _ _, p'.record_unique (hs.tile hn) k e⟩⟩
  intro i j k x hx hy
  exact ⟨Subsingleton.elim .., h.self_of_nhds _ x (hp.rim_reaches hs hx) (hp.rim_reaches hs hy)
    (fun a => (hp.tail a).elim) (fun a => (hp.tail a).elim)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
