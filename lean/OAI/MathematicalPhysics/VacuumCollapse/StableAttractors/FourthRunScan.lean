module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RunChart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.RunBoard
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Bin.RunLink
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Scanning for a possible crossing

For a candidate input node, we will choose a *single* would-be crossing
line/spot by looking out the full time window, then classifying the
candidate steps according to whether the crossing actually occurs and is
central enough in the screen.

Here we handle the geometry for that procedure, for eligible inputs:
a near ruling encounter ensures a well-centered hit;
any hit is quantitatively transverse. Even for arbitrary inputs,
if there's a transverse hit it's the only hit. We also give the alternative
free-step geometry: a common dummy deck for a whole group of nearby nodes.

Then we handle the geometry in a single bin (see `Arm`).
All entry markers and possible exit markers (according to `Moves`)
have good geometry for a common section (same optical chart `w`).
This allows us to use full strength of resection. See `Marker` for
the API used in ESplice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance EvRW Price

section
namespace Fourth.Run

open Scan Seam
open Ep (K)

variable [Epoch]

section
variable [Cur]

/-- Pose and marker for entering this deck. -/
structure Entry (R : Region) (c : Clock) (x : Node) (w : Deck) (p : Spot) : Prop where
  cut : p.x 0 = -3*w.w
  neg : p.τ < 0
  trace : w.host.traceBack R.geo x.t p.x p.ξ = x.z
  small : ‖p.x‖ ≤ c.d ^ (0.8 : ℝ)
  time : p.time w.host ∈ Set.Icc x.t (x.t + 2*c.d)

/-- Valid for the crossing deck at s. -/
structure LineAt (R : Region) (c : Clock) (l : Ruling) (s : ℝ) : Prop where
  member : l ∈ R.rulings
  time : s ∈ l.times
  safe : R.safeAt (0.95*c.δ) (l.pt s)

/-- We see a possible crossing. -/
def Hit (R : Region) (c : Clock) (a : Atlas) (x : Node) (l : Ruling)
    (p : Spot) : Prop :=
  LineAt R c l x.t ∧ Entry R c x (a.cross l x.t) p

/-- Central entry witness, with buffers in [x.t, t]. -/
structure Inside (R : Region) (c : Clock) (x : Node) (w : Deck) (p : Spot)
    (t : ℝ) : Prop extends Entry R c x w p where
  screen : ‖screen p.x‖ ≤ Ep.shutter ^ (0.1 : ℝ)
  within : p.time w.host ∈ Set.Icc (x.t + c.d^10) (t - c.d^5)

/-- End of would-be step trimmed away from rulings. -/
def Clear (R : Region) (c : Clock) (x : Node) (t : ℝ) : Prop :=
  Away R.rulings (c.d^4) (flow R.geo t x).pt

end

structure Vista (R : Region) (c : Clock) (a : ℋ Atlas) : Prop where
  good : c.Good R
  atlas : Atlas.Good R c.δ c.S a

variable {R : Region} {c : Clock} {a : ℋ Atlas} {x : ℋ Node}
    {t : ℋ ℝ} {p : ℋ Spot}

variable {s u : ℋ ℝ} {w : ℋ Deck} {f : ℋ Bool}
variable {q : ℋ Spot} {y : ℋ Node} {b : ℝ}

omit [Epoch] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd.run_chain {L : Scale} {E : Type} [NormedAddCommGroup E] {x y z : ℋ E}
    (h : L.Bd b (x-y)) (g : L.Bd b (y-z)) : L.Bd b (x-z) := by
  simpa only [sub_add_sub_cancel] using h.add g

omit [Epoch] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd.run_flip {L : Scale} {E : Type} [NormedAddCommGroup E] {x y : ℋ E}
    (h : L.Bd b (x-y)) : L.Bd b (y-x) := by
  simpa only [neg_sub] using h.neg

theorem shutter_good : Ev (0 < Ep.shutter) := .all shutter_pos

section
omit [Epoch]
abbrev Around (c : Clock) (s t : ℋ ℝ) := Ev (|s-t| ≤ 2*c.d)

namespace Around

theorem refl : Around c t t :=
  .all (by intro; rw [sub_self, abs_zero]; exact mul_nonneg (by norm_num) c.pos.le)

theorem flip (h : Around c s t) : Around c t s :=
  h.mono fun e => (abs_sub_comm t s).trans_le e

theorem both (h : Around c s t) (g : Around c u t) :
    Ev (|s-u| ≤ 8*c.d) := by
  evt [h, g]
  price only [h, g]

theorem between (h : Ev (Sep c.d s t)) (g : Ev (u ∈ Set.Icc s t)) :
    Around c u s := by
  evt [h, g]
  price only [h.1, h.2, g.1, g.2]

theorem sep (h : Ev (Sep c.d s t)) : Around c t s :=
  between h (h.mono fun h => ⟨by linarith only [h.1, h.2], le_rfl⟩)

end Around
end

theorem Cylinder.drift {v : ℋ (X 4)} (h : Cylinder R c c.d v)
    (hx : OpenNode (R.slab c.d v) x) (ht : Ev (t ∈ (R.slab c.d v).I)) :
    Aligned c.D (-1) (flow R.geo t x) x :=
  hx.stays h.rich.toShort h.good.s_le (by norm_num) ht
    ((h.dur_small ht).run_chain (h.dur_small hx.time).run_flip)

theorem Cylinder.node {v : ℋ (X 4)} (h : Cylinder R c c.d v)
    (hx : Ev x.ok) (ht : Ev (x.t ∈ (R.slab c.d v).I))
    (hd : c.D.Bd (-1) (x.pt-v)) :
    OpenNode (R.slab c.d v) x :=
  ⟨ht, by simpa only [Node.pt, Ray.event, X.tail_cons] using
    (h.core ht (hd.mono (by norm_num))).2, hx⟩

namespace Eye
variable (h : Eye R c f w)
include h

theorem during (hs : Around c (pole w 0) s) (ht : Around c t s) :
    Ev (t ∈ (stage R c w).I) := h.cylinder.within (by norm_num) (ht.both hs)

theorem width : K.Mag (-slope) w.w := by
  simpa only [neg_mul, slope] using h.ready.width

theorem cut : K.Bd (-slope) (-3*w.w) := by dominance only [h.width]

theorem entry (ht : Around c (pole w 0) x.t)
    (hp : Ev (Entry R c x w p)) :
    Match (stage R c w) w.host x p := by
  have d : c.D.Bd (-0.6) p.x := by
    dominance only [hp.mono (·.small), c.mag, c.eventual]
  refine ⟨⟨h.optical d (h.during ht ?_), hp.mono (·.neg)⟩, h.during ht .refl, hp.mono (·.trace)⟩
  evt [hp]
  obtain ⟨l, r⟩ := hp.time
  change |p.time w.host-x.t| ≤ _
  price only [l, r]

end Eye

/-! ### Transversality -/

abbrev Facing (c : Clock) (w : ℋ Deck) (x : ℋ Node) :=
  c.D.Lo 0 (x.dir - w.host.genDir 0)

section
omit [Epoch]
variable {E : Type} [NormedAddCommGroup E] {z z' v v' : ℋ E}

private theorem steady (h : c.D.Lo 0 (z-v))
    (d : c.D.Bd (-0.5) (z'-z)) (d' : c.D.Bd (-0.5) (v'-v)) :
    c.D.Lo 0 (z'-v') := by
  have a := (d.sub d').congr (.all (sub_sub_sub_comm ..))
  dominance only [a, h]

theorem Facing.steadyDir (h : Facing c w x) (d : Aligned c.D (-1) y x) :
    Facing c w y :=
  steady h (d.dir.mono (by norm_num)) (by simp only [sub_self]; exact .zero)
end

namespace Eye
variable (h : Eye R c f w)
include h

theorem angle {v : ℋ (X 4)} (hv : Optical (stage R c w) w.host v)
    (hx : Facing c w x) :
    c.D.Lo 0 (w.host.angle v x.p) := by
  simp only [Box.angle, dist_eq_norm]
  change c.D.Lo 0 ‖x.dir - w.host.genDir v‖
  have a : c.D.Lo 0 (x.dir - w.host.genDir v) :=
    steady hx (by simp only [sub_self]; exact .zero) (h.gen_near hv)
  dominance only [a]

theorem sharp (hm : Match (stage R c w) w.host x p) (hx : Facing c w x) :
    Sharp c.D p := by
  have d := h.cylinder.drift (hm.state h.sec) hm.time
  evrw [show Ev (flow R.geo x.t (p.state w.host) = x) from hm.back] at d
  exact (hm.sharp_iff h.sec h.good.s_le).mpr (h.angle hm.optical (hx.steadyDir d.symm))

theorem observe (hx : OpenNode (stage R c w) x) (hf : Facing c w x)
    (ht : Ev (t ∈ (stage R c w).I)) :
    Match (stage R c w) w.host x (Spot.observe w.host (flow R.geo t x)) ∧
    Ev ((Spot.observe w.host (flow R.geo t x)).time w.host = t) := by
  apply hx.observe h.sec ht
  have a := h.angle (h.sec.inv_optical (hx.move h.sec.toShort ht).core).1
    (hf.steadyDir (h.cylinder.drift hx ht))
  exact a.ne_zero

end Eye

variable {l : ℋ Ruling}

namespace Axis
variable (h : Axis R c w l s)
include h

theorem line_gap (hx : OpenNode (stage R c w) x) :
    c.D.Bd (-0.5) (x.pt - l.pt s) :=
  (h.eye.cylinder.zone (core_zone h.eye.sec.toShort hx.core)).run_chain
    ((h.line h.at_s).run_flip.mono (by norm_num))

theorem mem : Ev (s ∈ l.times) :=
  (h.covers.and h.at_s).mono fun p => p.1 p.2

theorem around : Around c (pole w 0) s := by
  unfold Around
  evrw [h.time]
  exact Around.refl

theorem facing (hx : OpenNode (stage R c w) x) (hs : SetUp R c x) :
    Facing c w x := by
  have e : Ev (0 < c.η) := h.eye.good.gap.pos
  have d : Ev (c.η ≤ ‖x.pt - l.pt s‖ + ‖x.dir - l.dir s‖) := by
    evt [hs.gap, h.rule, h.mem] with g r m
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact g _ r _ m
  have a : c.D.Lo 0 (x.dir - l.dir s) := by
    dominance only [e, h.eye.good.eta, d, h.line_gap hx]
  exact steady a (by simp only [sub_self]; exact .zero)
    (h.eye.good.drop h.base.2 (neg_neg_of_pos slope_pos) _)

end Axis

namespace Vista
variable (h : Vista R c a)
include h

theorem axis {s : ℋ ℝ} (hl : Ev (LineAt R c l s)) :
    Axis R c (a.cross l s) l s :=
  axis_at h.good h.atlas (hl.mono (·.member)) (hl.mono (·.time)) (hl.mono (·.safe))

theorem sees (hp : Ev (Hit R c a x l p)) :
    Axis R c (a.cross l x.t) l x.t ∧
    Match (stage R c (a.cross l x.t)) (a.cross l x.t).host x p :=
  have w := h.axis (hp.mono (·.1))
  ⟨w, w.eye.entry w.around (hp.mono (·.2))⟩

theorem unique {k : ℋ Ruling} {q : ℋ Spot}
    (hp : Ev (Hit R c a x l p)) (sp : Sharp K p)
    (hq : Ev (Hit R c a x k q)) :
    Ev (l = k ∧ p = q) := by
  obtain ⟨w, m⟩ := h.sees hp
  obtain ⟨w', m'⟩ := h.sees hq
  have e := w.unique w'.rule w'.mem
    ((w'.line_gap (m'.node w'.eye.sec)).run_flip.run_chain
      (w.eye.cylinder.zone (core_zone w.eye.sec.toShort (m.node w.eye.sec).core))) (by norm_num)
  evrw [←e] at hq
  refine e.and (m.unique w.eye.sec h.good.sk_le sp (h.sees hq).2 ?_)
  evt [hp, hq]
  exact hp.2.cut.trans hq.2.cut.symm

theorem near (hp : Ev (Hit R c a x l p)) :
    Ev (¬Away R.rulings (c.d ^ (0.2 : ℝ)) x.pt) := by
  obtain ⟨w, m⟩ := h.sees hp
  have d : Ev (‖x.pt-l.pt x.t‖ < c.d ^ (0.2 : ℝ)) := by
    dominance only [w.line_gap (m.node w.eye.sec), c.mag, c.eventual]
  evt [d, w.rule, w.mem] with d r u
  rw [← dist_eq_norm] at d
  exact fun a => not_lt_of_ge (a l r _ u) d

variable (hx : SetUp R c x)
include hx

theorem sharp (hp : Ev (Hit R c a x l p)) :
    Sharp c.D p := by
  obtain ⟨w, m⟩ := h.sees hp
  exact w.eye.sharp m (w.facing (m.node w.eye.sec) hx)

end Vista

namespace SetUp
variable (hx : SetUp R c x)
include hx

theorem full : Ev (R.safeAt (1*c.δ) x.pt) := by simpa only [one_mul] using hx.safe

theorem cylinder : Cylinder R c c.d x.pt :=
  ⟨hx.good, c.eventual, c.mag, hx.good.mono hx.full (by norm_num)⟩

theorem drift (ht : Around c t x.t) :
    Ev (flow R.geo t x).ok ∧ Aligned c.D (-1) (flow R.geo t x) x :=
  have u := hx.cylinder.within (by norm_num) ht
  have v := hx.cylinder.host_center hx.ok
  ⟨(v.move hx.cylinder.rich.toShort u).ok, hx.cylinder.drift v u⟩

end SetUp

/-! ### Locating an axis from a nearby ruling -/

variable {r : ℋ ℝ}

theorem Vista.find_axis (h : Vista R c a) (hx : SetUp R c x) (ht : Around c t x.t)
    (hr : c.D.Bd (-2) r)
    (hd : Ev (¬Away R.rulings r (flow R.geo t x).pt)) :
    ∃ l : ℋ Ruling, Ev (LineAt R c l x.t) ∧ OpenNode (stage R c (a.cross l x.t)) x := by
  obtain ⟨l, s, hl, hs, d⟩ := witness hd
  have b : c.D.Bd (-1) ((flow R.geo t x).pt - l.pt s) := by dominance only [d, hr]
  have e := b.run_flip.run_chain (hx.drift ht).2.pt
  -- Get one Axis based at the potential encounter (s on the line);
  -- use it to get the Axis at x.t that we wanted all along.
  have a₁ := axis_at h.good h.atlas hl hs (h.good.shift hx.full (by norm_num) e (by norm_num))
  have g : Around c s t := by
    have j : Ev (r ≤ 2*c.d) := by dominance only [hr, c.mag, c.eventual]
    evt [d, j]
    rw [abs_sub_comm]
    exact (norm_le_pi_norm ((flow R.geo t x).pt-l.pt s) 0).trans (d.trans j)
  have tx : Ev (x.t ∈ (stage R c (a.cross l s)).I) :=
    a₁.eye.during (by unfold Around; evrw [a₁.time]; exact g) ht.flip
  have e' := (a₁.line tx).run_chain ((a₁.line a₁.at_s).run_flip.run_chain e)
  have safe : Ev (R.safeAt (0.95*c.δ) (l.pt x.t)) :=
    h.good.shift hx.full (by norm_num) e' (by norm_num)
  have line : Ev (LineAt R c l x.t) := by
    evt [hl, safe, a₁.covers, tx] with hl safe cover tx
    exact ⟨hl, cover tx, safe⟩
  have b := h.axis line
  exact ⟨l, line, b.eye.cylinder.node hx.ok b.at_s (e'.run_flip.run_chain (b.line b.at_s))⟩

theorem shutter_root_mag : K.Mag (-0.5*slope) √Ep.shutter := by
  dominance only [slope_mag, shutter_good]

namespace Axis
variable (h : Axis R c w l s)
include h

theorem snap_node (hx : OpenNode (stage R c w) x)
    (ht : Around c x.t s) (hr : c.D.Bd (-2) r)
    (hd : Ev (¬Away R.rulings r x.pt)) :
    c.S.g.Dom (w.host.inv x.pt 0) (|r|+√Ep.shutter) ∧
    c.S.g.Dom (screen (w.host.inv x.pt)) (|r|+√Ep.shutter) := by
  obtain ⟨o, e⟩ := h.eye.sec.inv_optical hx.core
  refine h.snap o ?_ hr ?_ <;> evrw [e]
  · exact ht.both .refl
  · exact hd

theorem snap_bd (hx : OpenNode (stage R c w) x)
    (ht : Around c x.t s) (hb : b ≤ -2) (hr : c.D.Bd b r)
    (hd : Ev (¬Away R.rulings r x.pt)) :
    c.D.Bd b (w.host.inv x.pt 0) := by
  have d := h.eye.good.sd.dom (h.snap_node hx ht (hr.mono hb) hd).1
  have e := h.eye.good.drop shutter_root_mag.bd (by price only [slope_pos]) b
  dominance only [d, e, hr]

end Axis

namespace Vista
variable (h : Vista R c a) (hx : SetUp R c x)
include h hx

/-- The ray cannot be near rulings at two candidate seam times. -/
theorem clear_sep (ht : Ev (Sep c.d x.t t)) {u : ℋ ℝ} (hu : Ev (Sep c.d x.t u))
    (hsep : Ev (c.d^3/10 ≤ |t - u|)) :
    Ev (Clear R c x t ∨ Clear R c x u) := by
  rw [Ev.or_iff]
  by_contra! n
  obtain ⟨nt, nu⟩ := n
  rw [← Ev.not_iff] at nt nu
  have st := Around.sep ht
  have su := Around.sep hu
  have r : c.D.Bd (-4) (c.d^4) := by dominance only [c.mag]
  obtain ⟨l, line, o⟩ := h.find_axis hx st (r.mono (by norm_num)) nt
  -- Mark at one candidate t; then apply span to that candidate
  -- and the other one u. Snap guarantees small U at both times.
  have w := h.axis line
  have ft := w.eye.during w.around st
  have fu := w.eye.during w.around su
  have f := w.facing o hx
  obtain ⟨m, e⟩ := w.eye.observe o f ft
  have d := m.span w.eye.sec h.good.s_le (w.eye.sharp m f) fu
  evrw [e] at d
  have t₁ := w.snap_bd (o.move w.eye.sec.toShort ft) st (by norm_num) r nt
  have t₂ := w.snap_bd (o.move w.eye.sec.toShort fu) su (by norm_num) r nu
  have b := (Scale.Bd.of_dom (d.trans (t₂.sub t₁).dom)).run_flip
  dominance only [b, hsep, c.mag, c.eventual]

end Vista

/-! ### Buffers and centrality -/

/-- Time margins in units d^10 (left) and d^5 (right). -/
abbrev Buffered (c : Clock) (b : ℝ) (s t u : ℋ ℝ) :=
  Ev (u ∈ Set.Icc (s+b*c.d^10) (t-b*c.d^5))

namespace Buffered
omit [Epoch]

theorem window (h : Buffered c b s t u) (hb : 0 < b) :
    Ev (u ∈ Set.Icc s t) := by
  evt [h, c.eventual] with h p
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans h.1,
    h.2.trans (sub_le_self _ (by positivity))⟩

theorem move {v : ℋ ℝ} {b' : ℝ} (h : Buffered c b s t u)
    (d : c.D.Bd (-11) (u-v)) (hb : b' < b) :
    Buffered c b' s t v := by
  have p : 0 < b-b' := sub_pos.mpr hb
  have d₁ : Ev (|u-v| ≤ (b-b')*c.d^10) := by
    dominance only [d, c.mag, c.eventual, p]
  have d₂ : Ev (|u-v| ≤ (b-b')*c.d^5) := by
    dominance only [d, c.mag, c.eventual, p]
  evt [h, d₁, d₂]
  constructor
  · linarith only [h.1, le_of_abs_le d₁]
  · linarith only [h.2, (abs_le.mp d₂).1]

theorem midpoint (h : Ev (Sep c.d s t)) :
    Buffered c 2 s t ((s+t)/2) := by
  have l : Ev (2*c.d^10 ≤ c.d/4) := by dominance only [c.mag, c.eventual]
  have r : Ev (2*c.d^5 ≤ c.d/4) := by dominance only [c.mag, c.eventual]
  evt [h, l, r]
  constructor <;> price only [l, r, h.1]

end Buffered

/-- Near the central ruling coordinates, with K exponent b. -/
structure Central (b : ℝ) (v : ℋ (X 4)) : Prop where
  u : K.Bd b (v 0)
  y : K.Bd b (screen v)

variable {v z : ℋ (X 4)}

namespace Central

omit [Epoch]
theorem mono {b' : ℝ} (h : Central b v) (hb : b ≤ b') : Central b' v :=
  ⟨h.u.mono hb, h.y.mono hb⟩

theorem move (h : Central b v) (d : K.Bd b (v-z)) : Central b z := by
  have u : K.Bd b (v 0-z 0) := d.coord 0
  have y : K.Bd b (screen v-screen z) := by
    simpa only [screen, X.tail_sub] using d.tail.tail
  exact ⟨by dominance only [u, h.u], by dominance only [y, h.y]⟩

end Central

namespace Eye
variable (h : Eye R c f w)
include h

theorem time_gap {v z : ℋ (X 4)} (hv : Ev (v ∈ w.host.dom))
    (hz : Ev (z ∈ w.host.dom)) (d : K.Bd b (v-z)) :
    K.Bd b (w.host.y v 0 - w.host.y z 0) :=
  .of_dom (((h.good.sk.dom (h.sec.y_lip hv hz)).trans d.norm.dom).coord 0)

theorem tight (hv : Optical (stage R c w) w.host v)
    (hc : Central b v) (hb : b < 0) :
    c.D.Bd (-1) v := by
  have u := h.good.drop hc.u hb (-1)
  have y := h.good.drop hc.y hb (-1)
  have g : c.D.Bd (-1) (v 1) := by
    refine (h.cylinder.dur_small hv.core.1).congr ?_
    evt [h.time hv.dom] with e
    rw [e, add_sub_cancel_left]
  intro r hr
  evt [u r hr, y r hr, g r hr] with u y g
  rw [x_size]
  exact max_le u (max_le g y)

/-- Perturb a buffered central spot to an entry spot.
`b` is the perturbation exponent, `j` the centrality exponent.
We need the longitudinal coordinate controlled at exponent `b`
in order to control the change to the entry section. -/
theorem seek {j m m' : ℝ}
    (hb : -slope ≤ b) (le : b ≤ j) (hj : j < 0)
    (hp : Match (stage R c w) w.host x p) (sp : Sharp K p)
    (hc : Central j p.x) (hu : K.Bd b (p.x 0))
    (ht : Ev (Sep c.d x.t t)) (hs : Around c (pole w 0) x.t)
    (hbuf : Buffered c m x.t t (p.time w.host))
    (hm : 0 < m') (hm' : m' < m)
    (hy : Ev y.ok) (e : Ev (x.t = y.t)) (d : Aligned K b x y) :
    ∃ q : ℋ Spot, Ev (Entry R c y w q) ∧ Like K b p q ∧
      Buffered c m' y.t t (q.time w.host) ∧ Central j q.x ∧ Sharp K q := by
  have hr := h.room ((Around.between ht (hbuf.window (hm.trans hm'))).both hs)
  have n := lt_of_le_of_lt le hj
  obtain ⟨q, mq, cut, like, sq⟩ := hp.seek h.sec h.good.sk_le sp hr n hy e d
    ((h.cut.mono hb).sub hu)
  have buf := hbuf.move (h.good.drop
    (h.time_gap hp.optical.dom mq.optical.dom like.pos) n _) hm'
  change Buffered c m' x.t t (q.time w.host) at buf
  have center := hc.move (like.pos.mono le)
  refine ⟨q, ?_, like, by evrw [←e]; exact buf, center, sq⟩
  have small : Ev (‖q.x‖ ≤ c.d ^ (0.8 : ℝ)) := by
    dominance only [h.tight mq.optical center hj, c.mag, c.eventual]
  evt [cut, mq.neg, mq.trace, small, e, ht, buf.window hm] with cut neg tr small e ht i
  refine ⟨cut, neg, tr, small, ?_⟩
  rw [←e]
  exact ⟨i.1, i.2.trans (by linarith only [ht.1, ht.2])⟩

end Eye

theorem make_inside (hp : Ev (Entry R c x w p)) (hc : Central (-0.13*slope) p.x)
    (hb : Buffered c 1 x.t t (p.time w.host)) :
    Ev (Inside R c x w p t) := by
  have d : Ev (‖screen p.x‖ ≤ Ep.shutter ^ (0.1 : ℝ)) := by
    dominance only [hc.y, slope_mag, slope_pos, shutter_good]
  simp only [Buffered, one_mul] at hb
  evt [hp, hb, d]
  exact ⟨hp, d, hb⟩

namespace Axis
variable (h : Axis R c w l s) (hp : Match (stage R c w) w.host x p)
    (hc : Central (-0.1*slope) p.x)
include h hp hc

theorem apart (hb : b < 0) (hr : Ev (0 ≤ r)) (hr' : ¬ c.D.Bd b r)
    (ht : Ev (t ∈ (stage R c w).I)) (hd : Ev (Away R.rulings r (flow R.geo t x).pt)) :
    ¬ c.D.Bd b (t-p.time w.host) := by
  intro d
  have st := hp.state h.eye.sec
  have g := st.stays h.eye.sec.toShort h.eye.good.s_le hb ht d
  have eq : Ev (flow (stage R c w).g t (p.state w.host) = flow R.geo t x) :=
    (hp.change h.eye.sec ht).back
  evrw [eq] at g
  have q := g.pt
  simp only [Spot.state, Node.pt_mk] at q
  have j : c.D.Bd b ((flow R.geo t x).pt - l.pt (p.time w.host)) :=
    q.run_chain (h.eye.good.drop (h.cone hp.optical hc.u hc.y).1
      (by price only [slope_pos]) _)
  have e : Ev (r ≤ ‖(flow R.geo t x).pt - l.pt (p.time w.host)‖) := by
    evt [hd, h.rule, h.covers, st.time] with hd rule cover time
    rw [← dist_eq_norm]
    exact hd _ rule _ (cover time)
  dominance only [e, j, hr, hr']

end Axis

/-- If a marker centrally located in a true deck occurs
during the step, it gains a double temporal buffer, from
clearance of the initial and final positions. -/
theorem Axis.buffer (h : Axis R c w l x.t) (hx : SetUp R c x)
    (hp : Match (stage R c w) w.host x p) (hc : Central (-0.1*slope) p.x)
    (ht : Ev (Sep c.d x.t t)) (hk : Ev (Clear R c x t))
    (hs : Ev (p.time w.host ∈ Set.Icc x.t t)) :
    Buffered c 2 x.t t (p.time w.host) := by
  have left := h.apart hp hc (b := -10) (by norm_num)
    (.all (pow_nonneg c.pos.le 8)) (by dominance only [c.mag]) hp.time
    (by simpa only [flow_refl] using hx.away)
  have right := h.apart hp hc (b := -5) (by norm_num)
    (.all (pow_nonneg c.pos.le 4)) (by dominance only [c.mag])
    (h.eye.during h.around (Around.sep ht)) hk
  have d : Ev (2*c.d^10 ≤ |x.t-p.time w.host|) := by dominance only [left, c.mag]
  have g : Ev (2*c.d^5 ≤ |t-p.time w.host|) := by dominance only [right, c.mag]
  evt [d, g, hs]
  rw [abs_of_nonpos (sub_nonpos.mpr hs.1)] at d
  rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at g
  exact ⟨by linarith only [d], by linarith only [g]⟩

omit [Epoch] in
theorem Aligned.refl : Aligned K b x x :=
  aligned_log.mpr (by simp only [sub_self]; exact .zero)

namespace Vista
variable (h : Vista R c a) (hx : SetUp R c x) (ht : Ev (Sep c.d x.t t))
include h hx ht

variable (hc : Ev (Clear R c x t))
include hc

/-- Unless the ray is free, we see a central hit in time. -/
theorem encounter {u : ℋ ℝ} (hu : Ev (u ∈ Set.Icc x.t t))
    (hd : Ev (¬Away R.rulings (Ep.shutter ^ (0.2 : ℝ)) (flow R.geo u x).pt)) :
    ∃ (l : ℋ Ruling) (p : ℋ Spot), Ev (Hit R c a x l p) ∧
      K.Bd (-0.2*slope) (screen p.x) ∧
      Ev (p.time (a.cross l x.t).host ≤ t) := by
  have su := Around.between ht hu
  have rb : K.Bd (-0.2*slope) (Ep.shutter ^ (0.2 : ℝ)) := by
    dominance only [slope_mag, shutter_good]
  have hr := h.good.drop rb (by price only [slope_pos]) (-2)
  obtain ⟨l, line, o⟩ := h.find_axis hx su hr hd
  let w : ℋ Deck := a.cross l x.t
  let p : ℋ Spot := Spot.observe w.host (flow R.geo u x)
  have g : Axis R c w l x.t := h.axis line
  have tu := g.eye.during g.around su
  have f := g.facing o hx
  obtain ⟨m, e⟩ := g.eye.observe o f tu
  have r : K.Bd (-0.2*slope) (|Ep.shutter ^ (0.2 : ℝ)| + √Ep.shutter) := by
    dominance only [rb, shutter_root_mag, slope_pos]
  obtain ⟨a₁, a₂⟩ := g.snap_node (o.move g.eye.sec.toShort tu) su hr hd
  have cent : Central (-0.2*slope) p.x :=
    ⟨.of_dom ((h.good.sk.dom a₁).trans r.dom), .of_dom ((h.good.sk.dom a₂).trans r.dom)⟩
  have buf := g.buffer hx m (cent.mono (by price only [slope_pos])) ht hc
    (by evrw [e]; exact hu)
  obtain ⟨q, en, _, qb, qc, _⟩ := g.eye.seek (by price only [slope_pos]) le_rfl
    (by price only [slope_pos]) m (h.good.dk.dom (g.eye.sharp m f))
    cent cent.u ht g.around buf one_pos (by norm_num) hx.ok (.all rfl) .refl
  exact ⟨l, q, line.and en, qc.y, (qb.window one_pos).mono (·.2)⟩

theorem inside (hp : Ev (Hit R c a x l p))
    (hs : K.Bd (-0.13*slope) (screen p.x))
    (ht' : Ev (p.time (a.cross l x.t).host ≤ t)) :
    Ev (Inside R c x (a.cross l x.t) p t) := by
  obtain ⟨w, m⟩ := h.sees hp
  have en := hp.mono (·.2)
  have cent : Central (-0.13*slope) p.x :=
    ⟨(w.eye.cut.mono (by price only [slope_pos])).congr (en.mono fun e => e.cut.symm), hs⟩
  have buf := w.buffer hx m (cent.mono (by price only [slope_pos])) ht hc
    ((en.mono (·.time.1)).and ht')
  exact make_inside en cent (buf.move (by simp only [sub_self]; exact .zero) (by norm_num))

end Vista

/-! ### Free decks -/

/-- Free deck opposite to a given ray around midpoint. -/
def dummy [Cur] (R : Region) (a : Atlas) (x : Node) (t : ℝ) : Deck :=
  let y := flow R.geo ((x.t + t)/2) x
  a.plain y.pt (-y.dir)

/-- Entry marker in that deck. -/
def dummySpot [Cur] (R : Region) (c : Clock) (w : Deck) (x : Node) : Spot :=
  Classical.epsilon (Entry R c x w)

theorem Eye.dummy_marker (h : Eye R c f w) (hs : Around c (pole w 0) x.t)
    (hp : Ev (Entry R c x w p)) (sp : Sharp K p) :
    Ev (p = dummySpot R c w x) :=
  have q : Ev (Entry R c x w (dummySpot R c w x)) :=
    hp.mono fun h => Classical.epsilon_spec ⟨_, h⟩
  (h.entry hs hp).unique h.sec h.good.sk_le sp (h.entry hs q)
    ((hp.and q).mono fun z => z.1.cut.trans z.2.cut.symm)

theorem Vista.preset (h : Vista R c a) (hx : SetUp R c x) (ht : Ev (Sep c.d x.t t)) :
    let w : ℋ Deck := dummy R a x t
    Eye R c true w ∧ Around c (pole w 0) x.t ∧ Facing c w x ∧
      ∃ p : ℋ Spot, Match (stage R c w) w.host x p ∧
        Central (-0.13*slope) p.x ∧ Buffered c 2 x.t t (p.time w.host) := by
  intro w
  let u : ℋ ℝ := (x.t+t)/2
  let y : ℋ Node := flow R.geo u x
  have bu := Buffered.midpoint ht
  have su := Around.between ht (bu.window (by norm_num))
  obtain ⟨ok, d⟩ := hx.drift su
  have dir : Ev (len (-y.dir) = 1) := by
    change Ev y.ok at ok
    evt [ok]
    rw [← neg_one_smul ℝ y.dir, len_smul, Node.len_dir ok]
    norm_num
  have safe : Ev (R.safeAt (0.9*c.δ) y.pt) := h.good.shift hx.full (by norm_num) d.pt (by norm_num)
  obtain ⟨stage, eq⟩ := h.atlas.plain y.pt (-y.dir) (h.good.mono safe (by norm_num)) dir
  have e : Ev (pole w = y.pt) := eq.mono (·.1)
  have g : Ev (w.host.genDir 0 = -y.dir) := eq.mono (·.2)
  have eye : Eye R c true w := ⟨h.good, by evrw [e]; exact safe, stage⟩
  have hw : Around c (pole w 0) x.t := by evrw [e]; exact su
  have a : Facing c w y := by
    have z : Ev (len (y.dir - w.host.genDir 0) = 2) := by
      change Ev y.ok at ok
      evt [ok, g]
      rw [g, sub_neg_eq_add, ← two_smul ℝ y.dir, len_smul, Node.len_dir ok]
      norm_num
    exact .of_len (by dominance only [z])
  have f := a.steadyDir d.symm
  have o := eye.cylinder.node hx.ok (eye.during hw .refl) (by evrw [e]; exact d.symm.pt)
  obtain ⟨m, r⟩ := eye.observe o f (eye.during hw su)
  refine ⟨eye, hw, f, _, m, ?_, by evrw [r]; exact bu⟩
  change Central _ (w.host.inv y.pt)
  have z : Ev (w.host.inv y.pt = 0) := by
    evt [e, eye.valid, eye.optical_zero.dom] with e v dom
    rw [← e]; exact v.host.inv_y dom
  refine ⟨?_, ?_⟩ <;> evrw [z] <;> exact Scale.Bd.zero

/-- Dummy markers for a family close in log coordinates. -/
theorem Vista.free (h : Vista R c a) (hx : SetUp R c x)
    (ht : Ev (Sep c.d x.t t)) :
    let w : ℋ Deck := dummy R a x t
    Eye R c true w ∧ Ev (|pole w 0 - x.t| ≤ 2*c.d) ∧
    ∀ y : ℋ Node, Ev y.ok → Ev (x.t = y.t) → Aligned K (-0.13*slope) x y →
      let p : ℋ Spot := dummySpot R c w y
      Ev (Inside R c y w p t) ∧ Sharp c.D p ∧
      Like K (-0.13*slope) (dummySpot R c w x) p := by
  intro w
  obtain ⟨eye, s, f, p, m, cent, buf⟩ := h.preset hx ht
  have claim (y : ℋ Node) (hy : Ev y.ok) (e : Ev (x.t = y.t))
      (d : Aligned K (-0.13*slope) x y) :
      Ev (Inside R c y w (dummySpot R c w y) t) ∧ Sharp c.D (dummySpot R c w y) ∧
      Like K (-0.13*slope) p (dummySpot R c w y) := by
    have n : -0.13*slope < 0 := by price only [slope_pos]
    obtain ⟨q, en, like, qb, qc, sq⟩ := eye.seek (by price only [slope_pos]) le_rfl n m
      (h.good.dk.dom (eye.sharp m f)) cent cent.u ht s buf one_pos (by norm_num) hy e d
    have sy : Around c (pole w 0) y.t := by evrw [← e]; exact s
    have eq : Ev (q = dummySpot R c w y) := eye.dummy_marker sy en sq
    evrw [← eq]
    exact ⟨make_inside en qc qb, eye.sharp (eye.entry sy en)
      (f.steadyDir (h.good.drop d.symm n _)), like⟩
  refine ⟨eye, s, fun y hy e d => ?_⟩
  obtain ⟨i, sp, l⟩ := claim y hy e d
  exact ⟨i, sp, (claim x hx.ok (.all rfl) .refl).2.2.symm.trans l⟩

end Fourth.Run
end

/-!
# Geometry of bin arms

Case of input or output marker for a valid bin. Use both scales:
D to check angle bounds and leg temporal buffers; K for steering errors.
Applies to markers for a general move in a valid bin, not necessarily
one built using a line hit or a free preset. This lets us use a
lightweight local interface.
-/

namespace Fourth.Run.Bin

open Scan Seam
open Ep (K)

variable [Epoch] {R : Region} {c : Clock} {b : ℋ (Bin R)}

/-- Arm of a step: input or allowed output. The node and marker
match, with estimates for gluing when they share a bin. -/
structure Arm (c : Clock) (b : ℋ (Bin R)) (x : ℋ Node) (p : ℋ Spot) : Prop where
  follows : Match (b.slab c.d) b.deck.host x p
  inner : Inner b p.x
  ratio : c.D.Mag 0 (p.τ / b.M)
  sharp : Sharp c.D p
  center : Central (-0.1*slope) p.x
  cut : K.Bd (-slope) (p.x 0)

theorem error_mag : K.Mag (-0.27*slope) Spot.error := by
  unfold Spot.error
  dominance only [shutter_good, slope_mag]

namespace Valid
variable {m : ℝ} (h : Valid c m b)
include h

theorem eye : Eye R c b.free b.deck :=
  ⟨h.clock, h.setup.mono (·.safe), h.stage⟩

theorem sep : Ev (Sep c.d b.s b.t) := h.setup.mono (·.sep)
theorem home : Around c (pole b.deck 0) b.s := h.setup.mono (·.home)

theorem left_run : Ev (b.s ∈ (b.slab c.d).I) :=
  h.eye.during h.home .refl

theorem right_run : Ev (b.t ∈ (b.slab c.d).I) :=
  h.eye.during h.home (.sep h.sep)

variable {i j : ℋ R.Tile} {x : ℋ (X 4)}

private theorem rep_tight : c.D.Bd (-0.8) (b.spot b.rep).x := by
  dominance only [h.setup.mono (fun g => g.small _ g.rep), c.mag, c.eventual]

theorem tight_run (hx : Inner b x) : c.D.Bd (-0.8) x := by
  obtain ⟨a, n, d⟩ := Scale.not_lo_iff.mp hx
  dominance only [h.clock.drop d n (-0.8), h.rep_tight]

theorem buffer (hx : Inner b x) :
    Buffered c (1/2) b.s b.t (b.deck.host.y x 0) := by
  obtain ⟨a, n, d⟩ := Scale.not_lo_iff.mp hx
  have buf : Buffered c 1 b.s b.t (b.deck.host.y (b.spot b.rep).x 0) := by
    simpa only [Buffered, one_mul] using h.setup.mono fun g => g.time _ g.rep
  have gap := h.eye.time_gap (h.eye.dom (h.rep_tight.mono (by norm_num)))
    (h.eye.dom ((h.tight_run hx).mono (by norm_num))) d.run_flip
  exact buf.move (h.clock.drop gap n _) (by norm_num)

theorem window (hx : Inner b x) :
    Ev (b.deck.host.y x 0 ∈ Set.Icc b.s b.t) :=
  (h.buffer hx).window (by norm_num)

theorem optical_run (hx : Inner b x) : Optical (b.slab c.d) b.deck.host x :=
  h.eye.optical ((h.tight_run hx).mono (by norm_num))
    (h.eye.during h.home (.between h.sep (h.window hx)))

variable {p q : ℋ Spot} {e : ℋ Bool}

def Nearby (b : ℋ (Bin R)) (p : ℋ Spot) :=
  Like K (-0.1*slope) (b.spot b.rep) p

theorem near_in (hi : Ev (i ∈ b.tiles)) : Nearby b (b.spot i) := by
  apply Like.of_close (by price only [slope_pos]) (h.setup.mono fun g => (g.mark _ g.rep).neg)
    _ ((h.setup.and hi).mono (fun g => g.1.bin _ g.2))
  dominance only [slope_mag, shutter_good]

theorem like_out (hi : Ev (i ∈ b.tiles)) (hq : Ev (b.Exit c.S e i j q)) :
    Like K (-0.27*slope) (b.spot i) q :=
  Like.of_close (by price only [slope_pos])
    ((h.setup.and hi).mono (fun g => (g.1.mark _ g.2).neg)) error_mag.bd
    (hq.mono fun g => g.2.close)

theorem near_out (hi : Ev (i ∈ b.tiles)) (hq : Ev (b.Exit c.S e i j q)) : Nearby b q :=
  Like.trans (h.near_in hi) ((h.like_out hi hq).mono (by price only [slope_pos]))

omit h in
theorem inner (hp : Nearby b p) : Inner b p.x :=
  Scale.not_lo_iff.mpr ⟨_, by price only [slope_pos], (Like.pos hp).run_flip⟩

theorem center (hp : Nearby b p) : Central (-0.1*slope) p.x := by
  refine Central.move ⟨?_, ?_⟩ (Like.pos hp)
  · exact (h.eye.cut.mono (by price only [slope_pos])).congr
      (h.setup.mono fun g => (g.mark _ g.rep).section_eq.symm)
  · have a : Ev (‖screen (b.spot b.rep).x‖ ≤ Ep.shutter ^ (0.1 : ℝ)) :=
      h.setup.mono fun g => g.center _ g.rep
    dominance only [a, slope_mag, shutter_good]

theorem ratio (hp : Nearby b p) (neg : Ev (p.τ < 0)) :
    c.D.Mag 0 (p.τ / b.M) := by
  have r := h.setup.mono fun g => (g.mark _ g.rep).neg
  have d : Like c.D (-1) (b.spot b.rep) p :=
    h.clock.drop hp (by price only [slope_pos]) _
  have t := ((Like.iff (by norm_num) r neg).mp d).2
  unfold M
  dominance only [r.mono LT.lt.ne, t]

theorem mark {u s : ℋ ℝ} (hi : Inner b p.x) (hs : Ev (s ∈ (b.slab c.d).I))
    (hp : Ev (p.Marks b.deck.host u s i)) :
    Match (b.slab c.d) b.deck.host (pose s i) p :=
  ⟨⟨h.optical_run hi, hp.mono (·.neg)⟩, hs, hp.mono (·.trace)⟩

theorem arm {u s : ℋ ℝ} (near : Nearby b p) (hs : Ev (s ∈ (b.slab c.d).I))
    (hp : Ev (p.Marks b.deck.host u s i)) (hu : K.Bd (-slope) u)
    (bd : c.D.g.Dom p.ξ b.M) :
    Arm c b (pose s i) p := by
  have r := h.ratio near (hp.mono (·.neg))
  refine ⟨h.mark (inner near) hs hp, inner near, r, ?_, h.center near,
    hu.congr (hp.mono (fun g => g.section_eq.symm))⟩
  unfold Sharp
  dominance only [bd, r]

theorem here (hi : Ev (i ∈ b.tiles)) :
    Arm c b (pose b.s i) (b.spot i) :=
  h.arm (h.near_in hi) h.left_run ((h.setup.and hi).mono (fun g => g.1.mark _ g.2))
    h.eye.cut (h.trans i hi)

theorem there (hi : Ev (i ∈ b.tiles)) (hq : Ev (b.Exit c.S e i j q)) :
    Arm c b (pose b.t j) q := by
  apply h.arm (h.near_out hi hq) h.right_run (hq.mono (·.1))
  · have d : Ev (|b.exit| = 3 * |b.deck.w|) := .all (by
      intro; unfold exit entry; split <;> norm_num [abs_mul])
    dominance only [d, h.eye.width]
  · dominance only [h.trans i hi, hq.mono (fun g => g.2.ratio), h.clock.domS,
      show Ev (0 < c.S.val) from .all c.S.pos]

variable {t : ℋ ℝ}

theorem back {z : ℋ Node} (g : Match (b.slab c.d) b.deck.host z p)
    (ht : Ev (t ∈ (b.slab c.d).I)) :
    Ev (flow R.geo t (p.state b.deck.host) = flow R.geo t z) :=
  (g.change h.eye.sec ht).back

theorem straight (hi : Ev (i ∈ b.tiles)) (hq : Ev (b.Exit c.S e i j q))
    (hd : Ev (dist q.ξ (b.spot i).ξ ≤ Spot.error * |(b.spot i).τ|))
    (ht : Ev (t ∈ (b.slab c.d).I)) :
    Aligned K (-0.27*slope) (flow R.geo t (pose b.s i)) (flow R.geo t (pose b.t j)) := by
  have p := (h.here hi).follows
  have g := (h.there hi hq).follows
  have n : -0.27*slope < 0 := by price only [slope_pos]
  evrw [← h.back p ht, ← h.back g ht]
  refine (p.state h.eye.sec).follows h.eye.sec.toShort h.clock.sk_le n
    (g.state h.eye.sec) ht ht ?_ (by simp only [sub_self]; exact .zero)
  apply p.aligned h.eye.sec h.clock.sk_le n (h.clock.dk.dom (h.here hi).sharp) g.toHead
    (h.like_out hi hq).pos
  have e : Ev (‖(b.spot i).ξ-q.ξ‖ ≤ Spot.error * |(b.spot i).τ|) :=
    hd.mono fun g => by rwa [← dist_eq_norm, dist_comm]
  dominance only [e, error_mag]

theorem free_aligned (hf : Ev b.free) (hi : Ev (i ∈ b.tiles)) (hq : Ev (b.Exit c.S e i j q))
    (ht : Ev (t ∈ (b.slab c.d).I)) :
    Aligned K (-0.27*slope) (flow R.geo t (pose b.s i)) (flow R.geo t (pose b.t j)) := by
  refine h.straight hi hq ?_ ht
  evt [hq, hf]
  exact hq.2.turn.resolve_right fun g => Bool.noConfusion (hf.symm.trans g.1)

omit h in
theorem shift_away {s : ℋ ℝ} {y : ℋ (X 4)} (hx : Ev (Away R.rulings s x))
    (d : Ev (‖x-y‖ + t ≤ s)) :
    Ev (Away R.rulings t y) := by
  evt [hx, d]
  intro l hl u hu
  rw [← dist_eq_norm] at d
  linarith only [d, dist_triangle x y (l.pt u), hx l hl u hu]

end Valid
end Fourth.Run.Bin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
