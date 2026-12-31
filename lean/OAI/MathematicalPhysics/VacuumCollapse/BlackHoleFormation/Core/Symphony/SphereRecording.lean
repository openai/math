module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Finale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing.Proof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryEdgeScan
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Symphony.SphereCycles
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereRaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Extension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.SphereChamber
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereEncore

/-!
# Building the first raw site, including access to a capped station

Here is a variant of SmoothBranching's `Sphere.Finale` for
two scales of effective cycles and also a stochastic objective.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Symphony

set_option autoImplicit false
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set SmoothBranching.Ultra SmoothBranching.Geometry SmoothBranching.Sphere SmoothBranching.Cyl SmoothBranching.World SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

section Waves

open SmoothBranching.Sphere.Rowing

/-!
## Waves

Strict edge persistence along the construction of one vacuum cycle.
To also hear the stochastic melody on this edge, we allow the seed geometry
to be periodic rather than stationary, needing only seam window comparisons.
We record assumptions in the language of Sphere.Rowing. Here is just the API.
-/

local notation "T" => Cyl.shift

structure Wave (n J : ℕ) (s : Hy Kernel.Scale) (M : Hy ℝ)
    (p : Hy ℕ) (f g : Hy Fabric) (q : ℕ) (v : ℝ → Fabric) : Prop
    extends Ticket n s M p f g where
  big : Near atTop (T p)
  level : 24 ≤ J
  room : J + 10 ≤ n
  pos : 0 < q
  dvd : Ev (q ∣ p)
  periodic : Function.Periodic v 1
  base (u) : Base (v u)
  echo (u) : Echo q (v u)
  stage {a : Hy ℝ} {u : ℝ} : Near (𝓝 u) a → Local n (v a) (v u)
  strict (u) : StrictEdge (ge (v u)) rim stop J
  seam (i : Hy ℤ) {u} : Tick (T p) (i * T q) u →
    Local n (zoom (i * T q) f) (v u)

def Boxed (g : Fabric) := ∀ t x, (edge (ge g) rim stop).r t x ∈ Ioo 0.14 0.18

class WaveAPI : Prop where
  hear {n J} {s : Hy Kernel.Scale} {M : Hy ℝ} {p : Hy ℕ} {f g : Hy Fabric} {q : ℕ} {v}
      (w : Wave n J s M p f g q v) :
    Ev (StrictEdge (ge g) rim stop J) ∧
    ((∀ u, Boxed (v u)) → Ev (Boxed g)) ∧
    (∀ {Q} {χ : Challenge} {z₀ : Tune} (_ : χ.chases z₀.L z₀.j) (_ : z₀.Valid (T q))
      {d} (_hd : d ∈ Ioo 0 (1/2)) {b} (_hb : b ∈ Ioo (-1) (-1/2)),
      (∀ u, Hit Q z₀.β (z₀.χ * T q) d b (ge (v u)) (edge (ge (v u)) rim stop) 0 (-T q)) →
      Ev (Etude Q χ (ge g) (T p)))

namespace Wave
export WaveAPI (hear)
end Wave

/-!
## Hearing the wave

Implementation of WaveAPI.

* From seam convergence in physical coordinates we recover limits at all
  zooms for the auxiliary field, which enables the statistical weak
  convergence tools. A Scan sees a suitable seed at each seam.
* The seeds now evolve periodically (fixed short period), dependent also
  on a slow phase. We guide edge persistence using a sheet which evaluates
  each edge at the two relevant clocks. Seed edge continuity follows by
  strong transfer.
* Once we have located the actual edge (`Scan.strict`), corrected tracking
  allows us to transfer angular tests.
-/

namespace Wave

variable {n J : ℕ} {s : Hy Kernel.Scale} {M : Hy ℝ}
    {p : Hy ℕ} {f g : Hy Fabric} {q : ℕ} {v : ℝ → Fabric}
    (w : Wave n J s M p f g q v)

include w

lemma large_period : Ev (0 < T p) :=
  w.big.ev (eventually_gt_atTop _)

lemma positive : 0 < T q :=
  shift_pos (by exact_mod_cast w.pos)

lemma mult : Ev (∃ n : ℕ, n * T q = T p) := by
  refine w.dvd.mono ?_
  rintro i ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, mul_comm q, Nat.cast_mul, shift_mul, Int.cast_natCast]

lemma two : (2 : ℕ∞ω) ≤ n := by
  exact_mod_cast le_trans (by decide) w.high

lemma order : J + 5 ≤ n :=
  le_trans (Nat.add_le_add_left (by decide) J) w.room

lemma attempt : Attempt n s M p f g := by
  refine ⟨w.toTicket, fun a => ?_⟩
  obtain ⟨i, t, ha⟩ := EdgePass.seam w.positive a
  obtain ⟨u, hu⟩ := exists_tick (T p) (i * T q)
  refine ⟨zoom t (v u), (w.base u).dilate (Real.exp_pos _), ?_⟩
  refine ((w.seam i hu).move ha).replace (Ev.of_forall ?_)
  intro; funext z
  simp only [zoom, dilate, smul_smul, ← Real.exp_add, add_sub_cancel]

omit w in
lemma sub : shell rim stop ⊆ {z | 0.112 < rad (sp z)} :=
  fun _ hz => lt_of_lt_of_le (by norm_num [rim]) hz.1

lemma template (u) : EdgeSetup (ge (v u)) (T q) rim stop J :=
  edgeSetup (w.base u) w.positive (w.echo u)
    (fun _ hz => ((w.stage (.const u)).drop w.order _ hz).contDiffAt.contDiffWithinAt)
    w.level

lemma convergence [EdgeTransfer] {a : Hy ℝ} {u} (h : Near (𝓝 u) a) :
    EdgeConvergence uf (fun _ => ge (v a)) (ge (v u)) rim stop J := by
  have hc : TendsCOn (J+5 : ℕ) (𝓝 u) v (v u) X :=
    fun _ hz => .of_near ((w.stage h).drop w.order _ hz).contDiffAt
      (fun _ hy => (w.stage hy).drop w.order _ hz)
  have hl : EdgeLimit (𝓝 u) (fun y => ge (v y)) (ge (v u)) (T q) rim stop J :=
    ⟨w.template u, Eventually.of_forall fun _ => w.template _,
     _, isOpen_lt continuous_const (continuous_rad.comp continuous_sp), sub,
     fun _ _ => tendsCOn_back (WithTop.coe_le_coe.mpr le_top) hc .e _ (mem_univ _),
     fun _ hz => (w.base u).sliced_e (le_of_lt hz),
     Eventually.of_forall fun _ _ hz => (w.base _).sliced_e (le_of_lt hz)⟩
  exact fun _ hz => ((hl.stability.strict (w.strict u)).2 _ hz).reindex h

/-! ### The edge guide -/

local notation "edgeAt" => (fun u => edge (ge (v u)) rim stop)

lemma edgePeriodic [EdgeFacts] (u) : (edgeAt u).Periodic (ge (v u)) (T q) :=
  (w.strict u).periodic w.positive (w.template u).period

lemma phase_period (x : ℝ) (i : ℤ) : edgeAt (x-i) = edgeAt x :=
  congrArg (fun g => edge (ge g) rim stop) (by
    simpa only [zsmul_eq_mul, mul_one] using w.periodic.sub_zsmul_eq (x := x) i)

lemma time_period [EdgeFacts] (u t : ℝ) (i : ℤ) (y) :
    (edgeAt u).state (t + i * T q, y) = (edgeAt u).state (t, y) := by
  have h : Function.Periodic (fun t => (edgeAt u).state (t, y)) (T q) :=
    fun t => (w.edgePeriodic u).state_period t y
  simpa only [zsmul_eq_mul] using h.zsmul i t

def guide (_ : Wave n J s M p f g q v) : Hy Sheet :=
  ⟨fun x => (edgeAt (x.1 / T p)).state x⟩

lemma guide_period [EdgeFacts] : Ev (w.guide.shift (T p) = w.guide) := by
  refine (w.large_period.and w.mult).mono ?_
  rintro i ⟨hp, k, hk⟩
  apply Sheet.ext
  funext ⟨t, y⟩
  change (edgeAt ((t + T p) / T p)).state (t + T p, y) = _
  have e : edgeAt (t / T p + 1) = edgeAt (t / T p) :=
    congrArg (fun g => edge (ge g) rim stop) (w.periodic _)
  rw [add_div, div_self hp.ne', e]
  simpa only [Int.cast_natCast, hk] using! w.time_period (t / T p) t k y

lemma guide_locates [EdgeFacts] [EdgeTransfer] (i : Hy ℤ) {u}
    (ht : Tick (T p) (i * T q) u) :
    Sheet.Locates w.guide (i * T q) (edgeAt u) := by
  intro t₀ t h y hy
  have ht' : Tick (T p) (t + i * T q) u :=
    ht.shift_small (by
      simpa only [add_sub_cancel_right] using! h.tendsto.div_atTop w.big)
  obtain ⟨j, hj⟩ := ht'
  have low : (1 : ℕ∞ω) ≤ J := by
    exact_mod_cast le_trans (by decide) w.level
  have c := (w.convergence hj (t₀, y) hy).of_le low
  refine (((tendsCAt_const h).prodMk tendsCAt_id).andThen c).uf_congr ?_
  intro z _
  refine Ev.of_forall ?_
  intro
  change (edgeAt ((t + i * T q) / T p - j)).state (t, z) =
    (edgeAt ((t + i * T q) / T p)).state (t + i * T q, z)
  rw [w.phase_period, w.time_period]

/-! ### Weak comparison setup -/

omit w in
lemma cdX {x : Fabric} (h : IsCd n x) : ContDiffOn ℝ n x X :=
  fun _ hz => (h.contDiffAt hz).contDiffWithinAt

local notation "d" => backCorr Ch.e f g (corr s f g)

lemma corr_period : Ev ((d).shift (T p) = d) :=
  w.proper.mono fun hi => by
    have e : (corr s f g).dilate (Real.exp (T p)) = corr s f g := by
      rw [corr_zoom, zoom_shift, zoom_shift]
      exact congrArg₂ (corr s) (funext hi.echo_aux) (funext hi.echo)
    rw [exp_shift] at e
    exact backCorr_period _ hi.echo_aux hi.echo
      (fun x => congrArg (fun c => c.fwd x) e)
      (fun x => congrArg (fun c => c.bwd x) e)

variable [Kernel.API]

lemma setup : Ev (EdgeSetup (ge g) (T p) rim stop J) :=
  ((w.attempt.base.and w.large_period).and w.proper).mono fun ⟨⟨b, t⟩, h⟩ =>
    edgeSetup b t h.echo ((cdX h.cd).of_le (by exact_mod_cast w.order)) w.level

variable [ChangeAPI]

lemma corr_reg : Ev (∀ x ∈ shell rim stop, (d).Regular (J+4 : ℕ) x) := by
  have low : ((J+4 : ℕ) : ℕ∞ω) ≤ n := by
    exact_mod_cast le_trans (Nat.add_le_add_left (by decide) J) w.order
  refine (((w.attempt.aux.and w.attempt.base).and w.proper).and
    (w.attempt.regular (k := J+4) w.room)).mono ?_
  rintro i ⟨⟨⟨bf, bg⟩, h⟩, hr⟩ x hx
  have r : 0.112 ≤ rad (sp x) := le_of_lt (sub hx)
  exact regular_backCorr (WithTop.coe_le_coe.mpr le_top)
    (bf.good.live ((cdX h.aux).of_le w.two)) (bg.good.live ((cdX h.cd).of_le w.two))
    ((cdX h.aux).of_le low) ((cdX h.cd).of_le low)
    (bf.face_e r) (bg.face_e r) (hr _ (place_ne .e x))

lemma weak (i : Hy ℤ) {u} (ht : Tick (T p) (i * T q) u) :
    Weak uf (fun _ => Bichar.shift (i * T q) (ge g))
      (fun _ => (d).shift (i * T q)) (ge (v u)) (face .e (v u)) := by
  have L := w.seam i ht
  have hp : Plus uf (fun _ => met (zoom (i * T q) g))
      (fun _ => (corr s f g).dilate (Real.exp (i * T q))) (met (v u)) X := by
    simp only [corr_zoom]
    exact (w.attempt.stat (w.base u) L).plus
  unfold ge Bichar.shift
  simp only [backCorr_shift, back_shift, Ch.sgn, one_mul]
  exact (plus_back hp (fun z hz => (L z hz).of_le w.two) .e).toWeak

end Wave

/-! ### Transfer -/

lemma waveAPI [Kernel.API] [ChangeAPI] [EdgeFacts] [EdgeTransfer] [Lor.PathTheory]
    [ReachAPI] [Sheet.RayAPI] [Sheet.TransferAPI] [Sheet.BridgeAPI] :
    WaveAPI := by
  constructor
  intro n J s M p f g q v w
  choose u hu using fun i : Hy ℤ => exists_tick (T p) (i * T q)
  let z : Scan := {
    a := rim
    b := stop
    J := J
    L := T q
    g := ge g
    c := backCorr .e f g (corr s f g)
    P := T p
    high := False
    seed i := ge (v (u i))
    template i := w.template _
    setup := w.setup
    periods := w.mult
    corr_period := w.corr_period
    corr_reg := w.corr_reg
    weak i := ⟨_, fun _ hx => (w.base (u i)).face_e (le_of_lt (Wave.sub hx)),
      w.weak i (hu i)⟩
    higher _ := False.elim
  }
  have loc : z.Located :=
    ⟨w.guide, w.guide_period, fun i => w.guide_locates i (hu i)⟩
  obtain ⟨he, D⟩ := Scan.strict (fun i => w.strict (u i)) loc
  refine ⟨he, fun h => D.bounds (fun i => h (u i)), ?_⟩
  intro Q χ z₀ chase valid d hd b hb hit
  have H : Ev (∀ i : ℤ, Hit Q z₀.β (z₀.χ * T q) d b z.g z.actual (-(i * T q))
      (-(((i+1 : ℤ) : ℝ) * T q))) := by
    refine ev_forall.mpr fun i => ?_
    obtain ⟨_, hp⟩ := D.pane (-i)
    refine ((hit (u (-i))).ev hp.toTracksWindow (.const _) (.const _) hd).mono ?_
    intro j hh
    change Hit Q z₀.β (z₀.χ * T q) d b z.g z.actual (0 + ((-i : ℤ) : ℝ) * T q)
      (-T q + ((-i : ℤ) : ℝ) * T q) at hh
    rw [zero_add, Int.cast_neg, neg_mul] at hh
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, neg_add_rev]
    exact hh
  refine ((H.and w.large_period).and w.mult).mono ?_
  rintro i ⟨⟨hh, hp⟩, k, hk⟩
  refine ⟨z₀, d, b, _, chase, ⟨k, ?_, hk.symm⟩, hd, hb, w.positive, valid, hh⟩
  exact Nat.pos_of_ne_zero fun he => hp.ne (by rw [← hk, he, Nat.cast_zero, zero_mul])

end Waves

open SmoothBranching.Cal SmoothBranching.Render
open scoped SmoothBranching.Render.ModuleShortcut

/-!
## Concert

Here is what we need to get from realizing the effective cycles: a
vacuum playback of the stationary cycles, together with some additional
properties we got to keep through realization (including the anchorage
and the fast turn objective). This is a companion of
`Sphere.Recorded` in SmoothBranching.
-/

def zone (Q : Stat.Target) (χ : Challenge) (θ : Turf) : Zone :=
  { θ, crease := false, pinned := false, K := ∅, objective := Etude Q χ }

structure Setlist (Q : Stat.Target) (χ : Challenge) (θ : Turf) (p : ℕ) (g : ℝ → Fabric) : Prop where
  anchor : Attach.Anchored (zone Q χ θ) ⟨g (-4), center⟩
  strict : ∀ t ∈ Icc ((-4) : ℝ) 0, StrictEdge (ge (g t)) rim stop θ.G
  auto : (zone Q χ θ).Automatic (ge (g 0)) (Cyl.shift p)

structure Concert (Q : Stat.Target) (χ : Challenge) (θ : Turf) (c : Cycles) (L : ℕ)
    (p : Hy ℕ) (g : Hy (ℝ → Fabric)) : Prop extends Playback L p g c where
  setlist : Ev (Setlist Q χ θ p g)

class ConcertAPI : Prop where
  record (L : ℕ) (h : 60 ≤ L) :
    ∃ k ≥ L, ∀ {Q χ c} {θ : Turf}, Performs Q χ c k θ.G θ.a θ.S →
      θ.Valid → θ.G + 5 ≤ L → θ.W + 1 ≤ L →
      ∃ p g, Concert Q χ θ c L p g

namespace Performs

variable {Q : Stat.Target} {χ : Challenge} {c : Cycles} {k J a S : ℕ} (h : Performs Q χ c k J a S)
include h

lemma gentle (r u) : Damping.Gentle k (c.g r u) :=
  let ⟨_, s⟩ := h.sound r u
  s.gentle

lemma equipped (r u) : Equipped (c.g r u) :=
  .of_cd ((by omega : 3 ≤ J + 5).trans h.budget)
    (h.gentle r u).base (h.smooth r u).fst.isCd

end Performs

/-!
## Recording a concert

Two passes of transfer:
* Inner: with an accent (periodic gas approximation) fixed, arbitrary accuracy
  vacuum statistics. We do **not** yet ensure a successful rowing path through the
  stations. We just anticipate what it can preserve: the anchorage, and
  (by listening now!) strict edges and a stochastic objective.
* Outer: as accents improve, with sufficiently high accuracy realizations,
  we can indeed row---and get the preservation and also ordinary playback
  of the slow cycles. So there is a concert.
-/

section Record

open SmoothBranching.Sphere.Rowing SmoothBranching.Stat SmoothBranching.DeckStat

/-- Input and orders. `k` at gas level, `j` at station level, `n` for paths,
`L` for playback. -/
structure Tempo (Q : Stat.Target) (χ : Challenge) (θ : Turf) (c : Cycles) (L k j n : ℕ) : Prop where
  performs : Performs Q χ c k θ.G θ.a θ.S
  valid : θ.Valid
  high : 60 ≤ L
  graph : θ.G + 5 ≤ L
  cap : θ.W + 1 ≤ L
  seed : j ≤ k
  core : coreLevel + loss 1 ≤ j
  path : n = j - loss 1
  row : L + 6 ≤ n

namespace Tempo

variable {Q : Stat.Target} {χ : Challenge} {θ : Turf} {c : Cycles} {L k j n : ℕ}
  (h : Tempo Q χ θ c L k j n) {μ : Album} {ε : ℝ}

include h

lemma hj : n ≤ j := h.path ▸ Nat.sub_le ..

lemma high' : 60 ≤ n := h.high.trans ((Nat.le_add_right ..).trans h.row)

lemma room : θ.G + 10 ≤ n := by have := h.graph; have := h.row; omega

def loop (a : Accent Q χ c k θ.G ε μ) : Loop μ where
  f := c.setting
  cont := h.performs.continuous
  mem r u := a.compact.symm ▸ ⟨(r, u), rfl⟩
  per := h.performs.periodic
  even := h.performs.even
  anchor u := (h.performs.const u).trans a.anchor.symm

def preserve (a : Accent Q χ c k θ.G ε μ) (M : ℝ) (v : Vacuum) : Prop :=
  ∀ p f g, Rowing.Path n (h.loop a) M v p f g →
    Setlist Q χ θ p (g ∘ trim M)

lemma route (a : Accent Q χ c k θ.G ε μ) : Route j μ :=
  ⟨a.good.of_le h.seed, a.angle⟩

section Inner

variable {M : Hy ℝ} {v : Hy Vacuum} {p : Hy ℕ} {f g : Hy (ℝ → Fabric)}
  (a : Accent Q χ c k θ.G ε μ)
  (big : Near atTop M)
  (vac : Ev (v.Good j Kernel.order μ M))
  (path : Ev (Rowing.Path n (h.loop a) M v p f g))
include big vac path

omit vac in
lemma course (t : ℝ) : Ev (Course n (h.loop a) M v p f g t) :=
  (path.and (near_atTop.mp big |t|)).mono fun hi => hi.1.2 t (abs_le.mp hi.2)

omit vac in
lemma long : Near atTop (Cyl.shift p) :=
  tendsto_atTop_mono' _ ((h.course a big path 0).mono fun hi => hi.long) big

omit path in
lemma ticket {t : Hy ℝ} (ht : Ev (Course n (h.loop a) M v p f g t)) :
    Ticket n v.s M p (f t) (g t) :=
  ⟨h.high', vac.mono (fun hi => ⟨hi.scale, hi.large⟩), big, ht.mono fun hi => hi.toProper⟩

lemma wave {t : Hy ℝ} {s} (ht : Near (𝓝 s) t) :
    Wave n θ.G v.s M p (f (trim M t)) (g (trim M t)) μ.p (fun u => μ.g (c.setting s u)) := by
  let l := h.loop a
  have route := h.route a
  have course := here big path t
  have echo s u := route.echo (l.mem s u)
  refine ⟨h.ticket a big vac course, h.long a big path, h.performs.large, h.room, route.hp,
    course.mono (fun hi => hi.dvd), fun u => congrArg μ.g (l.per s u),
    fun u => (route.gentle (l.mem ..)).base, echo s, ?_, a.strict s, ?_⟩
  · intro r u hr
    exact (route.local_g (l.mem ..) (.of_forall (l.mem ..))
      ((l.cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hr.tendsto))).drop h.hj
  · intro i u tick
    refine track (.of_forall route) big h.hj course _ ?_
    refine (route.local_g (l.mem ..) (.of_forall (l.mem ..)) (l.arrival (trim_near big ht) tick)).replace ?_
    filter_upwards with index
    show μ.g (l.f (trim M t) _) = zoom _ (μ.g (l.f (trim M t) _))
    rw [← zoom_sub (echo _ _) _ i, Cyl.shift_mul, sub_self]
    funext z
    simp [zoom, Bichar.dilate]

lemma loud [WaveAPI] (anchor : Ev (Attach.Anchored (zone Q χ θ) ⟨g (-4), center⟩)) :
    Ev (Setlist Q χ θ p (g ∘ trim M)) := by
  have strict : Ev (∀ t ∈ Icc ((-4) : ℝ) 0, StrictEdge (ge (g (trim M t))) rim stop θ.G) :=
    forall_compact isCompact_Icc fun _ _ _ ht => (h.wave a big vac path ht).hear.1
  obtain ⟨z, chase, valid, d, hd, b, hb, hit⟩ := a.loud
  have zero := (h.wave a big vac path (.const 0)).hear
  filter_upwards [near_atTop.mp big 4, anchor, strict, zero.1, zero.2.1 a.bounds, zero.2.2 chase valid hd hb hit]
    with i hm ha hs h0 hb he
  refine ⟨?_, hs, h0, hb, he⟩
  rw [Function.comp_apply, trim_fix (abs_le.mp (by simpa using hm) : -4 ∈ Icc (-M) M)]
  exact ha

variable [Kernel.API] [ChangeAPI] [EdgeFacts] [EdgeTransfer] [ClearanceAPI]

lemma shadow : AnchorShadow θ.G (g (-4)) (c.seed c.start).1 := by
  let l := h.loop a
  have eq := h.performs.equipped (-4) 0
  have sm := h.performs.smooth (-4) 0
  have steady := steady_back .e sm.fst.css
  have tr : Trial n v.s M p p (f (-4)) (g (-4)) (fun _ => (c.seed c.start).1) := by
    refine ⟨.once (h.long a big path), h.ticket a big vac (h.course a big path _),
      fun _ => eq.base, fun _ => rfl, ?_⟩
    intro τ u tick
    have route := h.route a
    refine track (.of_forall route) big h.hj (h.course a big path _) τ ?_
    have he (r : ℝ) : μ.g (l.f (-4) r) = (c.seed c.start).1 := by
      rw [Album.g, l.anchor, a.anchor, a.fixed]
    rw [← he u]
    refine (route.local_g (l.mem ..) (.of_forall (l.mem ..)) (l.arrival tendsto_const_nhds tick)).replace ?_
    filter_upwards with i
    show μ.g (l.f (-4) _) = zoom τ (μ.g (l.f (-4) _))
    rw [he]
    exact (zoom_fixed sm.fst.css τ).symm
  have ride := (tr.ride h.row).of_le h.graph
  refine anchorTrack (ride.swim_e (by omega)) ride.plus_zero.toLite
    ((ride.equipped (by omega)).mono fun e => e.e) ?_ steady h.performs.anchor
  refine ⟨Real.log_pos (by norm_num), steady _, by norm_num [rim], eq.e, h.performs.large, ?_⟩
  have cd := (sm.of_le h.performs.budget).fst.isCd
  exact fun _ _ => (contDiff_back (WithTop.coe_le_coe.mpr le_top)
    (fun _ hx => (cd.contDiffAt hx).contDiffWithinAt) .e).contDiffAt

end Inner

local notation "m₀" => max CornerAPI.order Kernel.order

omit h in
def Recipe (k j : ℕ) : Prop :=
  ∀ μ : Album, μ.Good k →
    ∃ B : ℝ, ∀ P : Plan,
      P.Ready k (region μ.α) (met (μ.g μ.a₀)) (μ.b μ.a₀) → B ≤ P.B →
      ∃ U, P.Collar U ∧ ∀ M : ℝ, 2 ≤ M →
        ∃ v : Vacuum, v.Good j m₀ μ M ∧
          ∃ (s' : Kernel.Scale) (D : Draw), s'.Good m₀ ∧ M < s'.K ∧
            D.Valid j P U (met (v.h μ.a₀)) M s'

section Inner
variable [Kernel.API] [ChangeAPI] [EdgeFacts] [EdgeTransfer] [ClearanceAPI]
  [EAlg.GeometryAPI] [CornerAPI] [WaveAPI]

lemma inner (r : Recipe k j) (a : Accent Q χ c k θ.G ε μ) (Bmin : ℝ) :
    ∃ M ≥ Bmin, ∃ v : Vacuum, v.Good j Kernel.order μ M ∧ h.preserve a M v := by
  obtain ⟨B, hb⟩ := r μ a.good
  obtain ⟨_, ⟨P, ready, eq, plate⟩, large⟩ :=
    ((h.performs.anchor.caps _ subset_rfl).and (eventually_ge_atTop B)).exists
  obtain ⟨U, collar, hu⟩ := hb P (by
    rw [a.angle, Album.b, Album.g, a.anchor, a.fixed]
    exact ready) (eq.symm ▸ large)

  -- High accuracy at fixed accent; anticipate all paths.
  let M : Hy ℝ := UIdx.index
  have big : Near atTop M := tendsto_natCast_atTop_atTop.comp (near_atTop.mpr ev_index).tendsto
  obtain ⟨v, hv⟩ := ev_exists.mp ((near_atTop.mp big 2).mono fun hi => hu _ hi)
  have vac : Ev (v.Good j Kernel.order μ M) :=
    hv.mono fun hi => hi.1.of_le le_rfl (le_max_right ..)
  obtain ⟨s, hd⟩ := ev_exists.mp ((ev_and.mp hv).2)
  obtain ⟨d, hd⟩ := ev_exists.mp hd

  have hj := h.hj
  have hL : L ≤ n := (Nat.le_add_right ..).trans h.row
  have keep : Ev (h.preserve a M v) := by
    refine ev_forall.mpr fun p => ev_forall.mpr fun f => ev_forall.mpr fun g =>
      ev_imp.mpr fun path => h.loud a big vac path ?_
    let cover : Covers L (g (-4)) (c.seed c.start) :=
      ⟨P, ready.of_le (h.high.trans (hL.trans (hj.trans h.seed))), plate, U, collar,
        M, big, s, d, by
          filter_upwards [path, hd] with i hi dd
          rw [hi.1]
          exact ⟨dd.1.mono (le_max_left ..), dd.2.1, dd.2.2.of_le (hL.trans hj)⟩,
        by
          filter_upwards [path, vac] with i hi vv
          rw [hi.1, ← a.angle]
          exact vv.vac a.good.anchor⟩
    exact cover.preserved h.high h.cap h.valid h.performs.anchor (h.shadow a big vac path)
      ((h.course a big path _).mono fun hi => ⟨hi.good, hi.cd.of_le (Nat.cast_le.mpr hL), hi.safe⟩)
  obtain ⟨i, hi, both⟩ := ((near_atTop.mp big Bmin).and (vac.and keep)).exists
  exact ⟨M, hi, v, both⟩
end Inner

/-! ### Outer transfer -/

lemma around {x : Hy SmoothBranching.Stat.Par} {s u}
    (hx : Near (𝓝 (c.setting s u)) x) :
    Local k (c.seed x).1 (c.g s u) :=
  have reg := (h.performs.smooth s u).fst
  of_cdGauge_tendsto reg.isCd fun δ hd => hx.tendsto.eventually (reg.tendsto δ hd)

section

variable {μ : Hy Album} {ε : Hy ℝ} (a : [UIdx] → Accent Q χ c k θ.G ε μ)
  (small : Near (𝓝 0) ε)
include a small

lemma near {x : Hy SmoothBranching.Stat.Par} {s u}
    (mem : Ev (x ∈ μ.K)) (hx : Near (𝓝 (c.setting s u)) x)
    (t : Hy ℝ) :
    Local j (zoom t (μ.g x)) (c.g s u) := by
  have bound : Ev (IsCd k (c.seed x).1 ∧ CdBall k (zoom t (μ.g x) - (c.seed x).1) ε) := by
    filter_upwards [mem] with i hi
    rw [a.compact] at hi
    obtain ⟨⟨r, v⟩, he⟩ := hi
    change c.setting r v = x at he
    rw [← he]
    have reg := (h.performs.smooth r v).fst
    refine ⟨reg.isCd, ?_⟩
    rw [← zoom_fixed reg.css t]
    exact cdBall_dilate (Real.exp_pos t) (a.close r v)
  refine Local.drop ((h.around hx).shadow (ev_and.mp bound).1
    (mem.mono fun hi => zoom_cd (a.good.cd hi) t) ?_) h.seed
  intro z hz
  exact squeeze_zero' (.of_forall fun _ => cnorm_nonneg ..)
    ((bound.and (inX hz)).mono fun hi => hi.1.2.bound hi.2) small.tendsto

lemma steady : Steady j μ := by
  refine ⟨h.high'.trans h.hj, (Nat.le_add_right ..).trans h.core,
    .of_forall (h.route a), ?_⟩
  intro x hx
  obtain ⟨b, hb, near⟩ := h.performs.compact.ultrafilter_le_nhds' (ultra.map (@x))
    (hx.mono fun hi => a.compact ▸ hi)
  obtain ⟨⟨s, u⟩, rfl⟩ := hb
  obtain ⟨_, tune⟩ := h.performs.sound s u
  refine ⟨_, tune.gentle.of_le h.seed, ((h.performs.smooth s u).of_le h.seed).fst.isCd,
    ?_, h.near a small hx near⟩
  rintro _ ⟨z, hz, rfl⟩
  exact tune.gleams z hz

lemma imprint : Imprint j (m := μ) (h.loop a) c.g := by
  refine ⟨fun s u => (h.performs.gentle s u).base,
    fun s u => congrArg (fun x => (c.seed x).1) (h.performs.even s u), ?_⟩
  intro t s ht τ P u tick
  obtain ⟨_, a'⟩ := h.performs.accent 1 zero_lt_one
  exact h.near a small (.of_forall ((h.loop a).mem ..)) ((h.loop a').arrival ht tick) τ

lemma outer [Kernel.API] [ChangeAPI] [Damping.CycleAPI] [Ward.API] [PaceAPI]
    {M : Hy ℝ} {v : Hy Vacuum}
    (big : Near atTop M) (hv : Ev (v.Good j Kernel.order μ M ∧ h.preserve a M v)) :
    ∃ p g, Concert Q χ θ c L p g := by
  have rend : Rendered j μ M v := ⟨h.steady a small, big, hv.mono fun hi => hi.1⟩
  have path : Ev (∃ p f g, Rowing.Path n (h.loop a) M v p f g) := by
    filter_upwards [rend.ready] with i hi
    exact h.path.symm ▸ hi.path (h.loop a) h.core (h.path ▸ h.high')
  obtain ⟨p, hp⟩ := ev_exists.mp path
  obtain ⟨f, hf⟩ := ev_exists.mp hp
  obtain ⟨g, path⟩ := ev_exists.mp hf

  have trial {r : ℝ} {t : Hy ℝ} := diagonal h.hj h.high' rend (h.imprint a small) path (s := r) (t := t)
  have four := near_atTop.mp big 4
  have keep := (path.and hv).mono fun hi => hi.2.2 p f g hi.1
  refine ⟨p, fun t => g (trim M t), ⟨?_, fun _ _ ht => ⟨_, _, (trial ht).ride h.row⟩⟩, keep⟩
  filter_upwards [path, four] with i hi hm
  exact tape_of_gauge (hi.tape hm ((Nat.le_add_right ..).trans h.row)).2.2

end
end Tempo

variable [Kernel.API] [ChangeAPI] [Damping.CycleAPI] [Ward.API] [PaceAPI] [WaveAPI]
  [EdgeFacts] [EdgeTransfer] [ClearanceAPI] [EAlg.GeometryAPI] [CornerAPI] [SmoothBranching.Stat.End]

theorem makeConcertAPI : ConcertAPI where
  record L high := by
    let j := coreLevel + loss 1 + L + 6
    obtain ⟨k₀, realize⟩ := SmoothBranching.Stat.End.realize j (max CornerAPI.order Kernel.order)
    let k := max k₀ j
    refine ⟨k, by omega, ?_⟩
    intro Q χ c θ v valid graph cap
    have h : Tempo Q χ θ c L k j (j - loss 1) :=
      ⟨v, valid, high, graph, cap, le_max_right .., by omega, rfl, by omega⟩
    have r : Tempo.Recipe k j := realize _ (le_max_left ..)

    let B : Hy ℝ := UIdx.index + (1 : ℝ)
    have big : Near atTop B :=
      tendsto_atTop_add_const_right uf 1 (tendsto_natCast_atTop_atTop.comp (near_atTop.mpr ev_index).tendsto)
    have pos [UIdx] : B⁻¹ > 0 := by unfold B; positivity
    let μ : Hy Album := (v.accent _ pos).choose
    have a [UIdx] : Accent Q χ c k θ.G B⁻¹ μ := (v.accent _ pos).choose_spec
    obtain ⟨M, hM⟩ := ev_exists.mp (.of_forall (h.inner r a B))
    obtain ⟨large, vac⟩ := ev_and.mp hM
    obtain ⟨_, hv⟩ := ev_exists.mp vac
    exact h.outer a big.tendsto.inv_tendsto_atTop (tendsto_atTop_mono' uf large big.tendsto) hv

end Record

/-!
## Extraction from the concert

A variant of Sphere.Playback and Finale. Here the raw "crossing" can be
a constant path, but we still must have access to the anchor. We hold
onto this access using strict-edge transfer along the cycle path.
-/

variable {Q : Stat.Target} {χ : Challenge} {θ : Turf}

lemma proper (hv : θ.Valid) : (zone Q χ θ).Proper :=
  ⟨hv, isCompact_empty, empty_subset _, (by intro h; cases h), fun _ => ⟨rfl, rfl⟩⟩

lemma stable [Sheet.RayAPI] : (zone Q χ θ).Stable where
  «repeat» := by
    rintro g P _ _ ⟨z, d, b, T, chase, ⟨k, hk, hP⟩, h⟩ n hn
    exact ⟨z, d, b, T, chase, ⟨n*k, Nat.mul_pos hn hk, by rw [hP, Nat.cast_mul, mul_assoc]⟩, h⟩
  transfer := by
    rintro g P c g₀ r tracking s₀ s ⟨z, d, b, T, chase, div, h⟩
    have hw (j : Hy ℤ) :
        Sheet.TracksWindow g c (edge g rim stop) (j * P)
          g₀ (edge g₀ rim stop) (interior (shell rim stop)) := by
      obtain ⟨_, hu, w⟩ := r.weak j
      exact ⟨⟨s₀.toValid, fun _ _ _ => s₀.pt_interior s₀.toValid ..,
        w.mono isOpen_interior (interior_subset.trans hu)⟩,
        s.mono (fun hi => hi.raw), tracking.tracks j⟩
    exact (h.ev div hw).mono fun hi => ⟨z, d, b, T, chase, div, hi⟩

def farm (Q : Stat.Target) (χ : Challenge) (θ : Turf) (H : Hall) (g : Fabric) : Farm :=
  ⟨zone Q χ θ, ⟨g, center⟩, H.ρ, H.rule, H.locus⟩

/-- Assemble one ordinary tape into the desired path (cf.
`Sphere.Tape.crossing` — here the path can be constant). -/
lemma crossing [SiteCore] [SiteBridge] [HeaderIntro]
    [Sheet.RayAPI] [Damping.TransferAPI] {H : Hall}
    {N p : ℕ} {g : ℝ → Fabric} (h : Tape N p g)
    (hl : 101 * θ.M ≤ N) (v : θ.Valid) (valid : H.Valid)
    (hw : ∀ t ∈ Icc ((-4):ℝ) 0, Walkable N (g t))
    (s : ∀ t ∈ Icc ((-4):ℝ) 0, StrictEdge (ge (g t)) rim stop θ.G)
    (a : (zone Q χ θ).Automatic (ge (g 0)) (Cyl.shift p))
    (ho : Home H θ p (g 0)) :
    Crossing N (farm Q χ θ H (g (-4))) := by
  have hh (t) (ht : t ∈ Icc ((-4):ℝ) 0) (x) : Handle (zone Q χ θ) p ⟨g t, x⟩ :=
    ⟨h.floor hl (hw t ht), fun _ => s t ht, by intro he; cases he⟩
  have le : (-4:ℝ) ≤ 0 := by norm_num
  have h₀ := hh 0 (right_mem_Icc.mpr le)
  have walk : Walk (zone Q χ θ) p ⟨g 0, 0⟩ ⟨g (-4), center⟩ :=
    .trans (.jump (h₀ _) (h₀ center) (by rfl) (by intro he; cases he))
      (walk_interval (h.of_le (by change θ.M ≤ N; omega)).cont le
        continuousOn_const (fun t ht => hh t ht _))
  have hv : (farm Q χ θ H (g (-4))).Valid := Farm.of_proper (proper v) valid
  have header : Header (farm Q χ θ H (g (-4))) 0.202 ⟨p, g 0, g 0⟩ := by
    obtain ⟨sheet, src, sink, κ, β, k, voice, hall⟩ := ho.front
    have floor := (h₀ 0).floor
    have rear := ho.rear.freq_e (h.base 0) (fun _ hx =>
      floor.cd₂.contDiffAt (isOpen_X.mem_nhds hx)) 0.202
    have cd := (h.of_le hl).cd 0
    have echo := (h.reg 0).echo
    exact Header.of_front hv (by norm_num) le_rfl h.hp
      ⟨echo, echo, cd, cd, by rw [Shell.dirty_empty (by rfl)]; exact empty_subset _⟩
      (h.base 0) (h.base 0) ⟨ho.ma, rear, h.wards 0, floor.flash, floor.room, hall.release,
        EGood_empty, fun _ => a, fun _ => stable⟩
      ⟨voice.arena.setting, voice.arena.only, voice.band, voice.reg, voice.pole, voice.planned,
       hall.wide, hall.wide, hall.round, hall.round, hall.sectors, hall.cone, hall.pin⟩
  refine ⟨p, fun _ => h.play 0, continuous_const, fun _ => ?_, ?_, clear_empty⟩
  · rw [h.play_val]
    exact Dwells.of_reg header (h.reg 0)
  · rw [h.play_val]
    exact (PlusAccess.iff_walk rfl).mpr walk

variable [ChangeAPI] [TubeAPI] [Signal.FlashAPI] [Damping.CycleAPI]

namespace Concert

variable {c : Cycles} {L k : ℕ} {p : Hy ℕ} {g : Hy (ℝ → Fabric)}
    (h : Concert Q χ θ c L p g) (v : Performs Q χ c k θ.G θ.a θ.S)
    (hl : θ.G + 5 ≤ L)
include h v hl

lemma walkable {N : ℕ} (hk : N ≤ k) :
    Ev (∀ r ∈ Icc ((-4):ℝ) 0, Walkable N (g r)) := by
  refine forall_compact isCompact_Icc fun a r _ hr => ?_
  obtain ⟨_, _, ride⟩ := h.rides a r hr
  have f := ride.flash (by omega) (v.equipped a) (v.flash a)
  have d := ride.damped (by omega) fun u => (v.gentle a u).damped
  have rm := ride.room (by omega) (v.room a)
  exact (d.and (f.and rm)).mono fun ⟨hd, hf, hm⟩ => ⟨hd.of_le hk, hf, hm⟩

lemma home [Sector.API] [Sheet.PoleAPI] [Sheet.TransferAPI] [Sheet.GentleTransferAPI] :
    Ev (Home c.hall θ p (g 0)) := by
  obtain ⟨_, _, ride⟩ := h.rides 0 0 (.const _)
  obtain ⟨s, src, sink, κ, β, k', voice, tracks⟩ := v.stave.transfer ride (by omega)
  have op := ride.openings (by omega) v.hall (v.equipped 0)
    (fun u => ⟨_, _, v.stave.arena u⟩) v.openings
    (voice.mono fun h => ⟨h.band, κ, h.arena⟩) tracks
  have d := Cadence.damping v.stave.cycle (fun u => (v.rates u).softI.freq)
    (fun u => (v.rates u).softD.freq) ride (by omega)
  exact ((d.and voice).and op).mono fun ⟨⟨⟨hm, hf⟩, hv⟩, ho⟩ =>
    ⟨hm, hf, s, src, sink, κ, β, k', hv, ho⟩

end Concert

variable [Sector.API] [Sheet.PoleAPI] [Sheet.TransferAPI] [Sheet.GentleTransferAPI]
    [SiteCore] [SiteBridge] [HeaderIntro] [Sheet.RayAPI] [Damping.TransferAPI]

lemma timing [CyclesAPI] [ConcertAPI] (Q : Stat.Target) (χ : Challenge) :
    Timing fun θ N => ∃ φ : Farm, φ.θ = θ ∧ φ.zone.crease = false ∧
      φ.zone.pinned = false ∧ φ.zone.objective = Etude Q χ ∧ Crossing N φ ∧
      Attach.Anchored φ.zone φ.anchor := by
  intro N J large jn
  let L := N + 60
  obtain ⟨k, hk, record⟩ := ConcertAPI.record L (by omega)
  filter_upwards [CyclesAPI.exists_cycles Q χ k J large (by omega)] with a ha
  filter_upwards [ha] with S hs θ ahead ea eS
  cases ahead.graph
  cases ea
  cases eS
  obtain ⟨c, v⟩ := hs
  have hl : θ.G + 5 ≤ L := by omega
  obtain ⟨p, g, h⟩ := record v ahead.valid hl (by have := ahead.W; omega)
  have hn : N ≤ L := by omega
  have C : Ev (Crossing N (farm Q χ θ c.hall (g (-4)))) := by
    filter_upwards [h.tape, h.walkable v hl (hn.trans hk), h.setlist, h.home v hl] with i t w e home
    exact crossing (t.of_le hn) ahead.enough ahead.valid v.hall w e.strict e.auto home
  obtain ⟨i, cr, an⟩ := (C.and h.setlist).exists
  exact ⟨_, rfl, rfl, rfl, rfl, cr, an.anchor⟩

public theorem makeCoreSphereAPI [CyclesAPI]
    [Kernel.API] [EdgeFacts] [EdgeTransfer] [Lor.PathTheory] [ReachAPI] [Sheet.BridgeAPI]
    [Ward.API] [PaceAPI] [ClearanceAPI] [EAlg.GeometryAPI] [DeckStat.CornerAPI] [SmoothBranching.Stat.End] :
    CoreSphereAPI where
  raw Q χ :=
    letI := waveAPI
    letI := makeConcertAPI
    (timing Q χ).ev

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.Symphony.makeCoreSphereAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Symphony
