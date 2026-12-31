module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRInfinityLands
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicEnd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# The landing map: openness and regularity engines

See `Lands` for the setting; this file analyzes specifically the flight
geometry behind V R3.1 (transverse arrival). Aim: transfer openness and
full-measure conditions from points on the horizon to launches in the initial
data. The actual transfer, and reception of light during the flight, are in
`Reception`.

* `Match` is the landing correspondence, tagging observer launches by their
  **final** unit states.
* Key lemma `match_of_tail`: to construct flights, it's enough to construct
  short tails ending on the horizon. Once inside, we can go backwards
  to base in S as a proxy for going backwards to the foot.
* Near each match we can realize this construction for entire families.
  Work in a `Dock` — a coordinate neighborhood prolonged through the
  horizon, with the negative side mapped into S.
* Tools: `Move` calculus (in S, bridge or dock), and smooth dependence
  of hits on transverse sections (`cross`).
* Engines: `Dock.plot_match` produces launches smoothly from final states;
  `Dock.open_match` is the converse direction for openness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Fall

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Accelerate

variable {S T : ST}

/-! ## Unit geodesic state moves -/

section
variable {a b c : S.TanPt} {s t : ℝ}

/-- Unit future. -/
def Aim (S : ST) (a : S.TanPt) : Prop :=
  S.Timelike a.base a.vec ∧ (S.g a.base).bil a.vec a.vec = -1

/-- The geodesic flow connects a to b in signed proper time t. -/
structure Move (S : ST) (a : S.TanPt) (t : ℝ) (b : S.TanPt) : Prop where
  time : t ∈ S.times a.base a.vec
  end_at : S.shot a t = b
  aim : Aim S a

namespace Move

lemma left (m : Move S a t b) : a.base ∈ S.pts := ST.mem_of_time m.time

lemma right (m : Move S a t b) : b.base ∈ S.pts := m.end_at ▸ ST.shoot_mem m.time

lemma shot_zero (h : a.base ∈ S.pts) : S.shot a 0 = a :=
  Atlas.TanPt.ext (ST.shoot_zero h _) (ST.shootVel_zero h _)

variable (r : S.Regular 2)
include r

lemma along {x v I} (g : S.Geodesic x v I) (i : OrdConnected I) (l : s ∈ I) (h : t ∈ I) :
    Aim S ⟨x s, v s⟩ → Move S ⟨x s, v s⟩ (t - s) ⟨x t, v t⟩ :=
  fun aim => ⟨g.mem_times i l h, Atlas.TanPt.ext (g.shoot r i l h) (g.shootVel r i l h), aim⟩

lemma aim_end (m : Move S a t b) : Aim S b := by
  rw [← m.end_at]
  exact ⟨r.shoot_timelike m.time m.aim.1, (r.shoot_bil m.time).trans m.aim.2⟩

lemma symm (m : Move S a t b) : Move S b (-t) a := by
  have d : Aim S (S.shot a t) → Move S (S.shot a t) (0 - t) (S.shot a 0) :=
    along r (r.geodesic_shoot ..) ST.ordConnected_times m.time (ST.zero_mem_times.mpr m.left)
  rw [m.end_at, zero_sub, shot_zero m.left] at d
  exact d (m.aim_end r)

lemma trans (m : Move S a s b) (n : Move S b t c) : Move S a (s + t) c := by
  obtain ⟨hs, rfl, aim⟩ := m
  have ht := (r.times_add hs).mpr n.time
  have add : S.shot a (s + t) = S.shot (S.shot a s) t :=
    Atlas.TanPt.ext (r.shoot_add hs ht) (r.shootVel_add hs ht)
  exact ⟨ht, add.trans n.end_at, aim⟩

lemma lt (m : Move S a t b) (l : 0 < t) : S.Lt a.base b.base := by
  rw [← m.end_at]
  exact r.lt_shoot m.aim.1 m.time l

end Move

/-- Hit the base section by flowing (either direction) from a. -/
def Hit (S : ST) (base : Set S) (a b : S.TanPt) : Prop :=
  b.base ∈ base ∧ ∃ t, Move S a t b

lemma Hit.aim {base} (h : Hit S base a b) : Aim S a :=
  h.2.choose_spec.aim

lemma Hit.unique {base} (r : S.Regular 2) (anti : ∀ p ∈ base, ∀ q ∈ base, ¬ S.Lt p q)
    (h : Hit S base a b) (k : Hit S base a c) : b = c := by
  obtain ⟨hb, t, m⟩ := h
  obtain ⟨hc, s, n⟩ := k
  rcases lt_trichotomy t s with l | rfl | l
  · exact (anti _ hb _ hc (((m.symm r).trans r n).lt r (by rwa [neg_add_eq_sub, sub_pos]))).elim
  · exact m.end_at.symm.trans n.end_at
  · exact (anti _ hc _ hb (((n.symm r).trans r m).lt r (by rwa [neg_add_eq_sub, sub_pos]))).elim

lemma aim_iso {f : S → T} (r : S.Regular 1) (q : T.Regular 1)
    (i : S.IsoAt T f a.base) (p : a.base ∈ S.pts) :
    Aim T (S.tanMap T.toAtlas f a) ↔ Aim S a :=
  and_congr (i.timelike_iff r q p) (by simp [Atlas.tanMap, i.bil p])

end

/-! ## Landing correspondence -/

variable {base : Set S} {Λ : ℝ} {J : ℕ}
variable {B : Bridge S} {u : S.TanPt}

/-- Cast an inside state into S. -/
def cast (B : Bridge S) (j : B.world.TanPt) : S.TanPt :=
  B.pre.tanMap S.toAtlas B.into ⟨j.base, j.vec⟩

/-- Match a state e in the bridge to its launch u: flow back to
the foot of the bridge, then cast the result into S. -/
def Match (B : Bridge S) (e : B.world.TanPt) (u : S.TanPt) : Prop :=
  ∃ j, Hit B.world B.foot e j ∧ cast B j = u

/-- The launch in the matching relation, when it exists. -/
def matched (B : Bridge S) (e : B.world.TanPt) : S.TanPt :=
  have : Nonempty S.TanPt := ⟨cast B e⟩
  Classical.epsilon (Match B e)

section
variable {i e : B.world.TanPt} {D : Set B.world}
  (stage : S.Stage base Λ J) (h : B.Portal base Λ J)

lemma Match.aim (l : Match B e u) : Aim B.world e :=
  l.choose_spec.1.aim

include stage h

lemma Match.unique {v} (l : Match B e u) (k : Match B e v) : u = v := by
  obtain ⟨j, p, rfl⟩ := l
  obtain ⟨i, q, rfl⟩ := k
  refine congrArg _ (p.unique h.reg.rTwo ?_ q)
  intro x hx y hy lt
  have a := h.foot_inside hx
  have b := h.foot_inside hy
  exact stage.cauchy.acausal.not_lt stage.regular.rOne
    ((h.initial x a).mpr hx) ((h.initial y b).mpr hy)
    (h.lt stage.regular lt b)

lemma Match.matched_eq (l : Match B e u) : matched B e = u :=
  Match.unique stage h (Classical.epsilon_spec ⟨u, l⟩) l

omit stage in
lemma thick : B.world.ThickSub B.edgeᶜ := Atlas.thickSub_of_relOpen h.panel.offEdge

lemma aim_cast (hi : i.base ∈ B.inside) : Aim S (cast B i) ↔ Aim B.world i :=
  aim_iso (a := (⟨i.base, i.vec⟩ : B.pre.TanPt)) h.preReg.rOne stage.regular.rOne
    (h.isoEmb.isoAt hi) hi

lemma of_lands (l : u ∈ B.landings base D) :
    ∃ e, Match B e u ∧ e.base ∈ B.edge ∩ D := by
  obtain ⟨l, t, x, v, g, d⟩ := l
  let j : B.world.TanPt := ⟨x 0, v 0⟩
  have c : cast B j = u := Atlas.TanPt.ext g.base g.vel
  have aj := (aim_cast stage h (i := j) (h.foot_inside g.foot)).mp (by rw [c]; exact l.2.2)
  have m := Move.along h.reg.rTwo g.geo ordConnected_Icc
    (left_mem_Icc.mpr g.pos.le) (right_mem_Icc.mpr g.pos.le) aj
  exact ⟨_, ⟨j, ⟨g.foot, _, m.symm h.reg.rTwo⟩, c⟩, g.edge, d⟩

lemma Match.lands (l : Match B e u) (edge : e.base ∈ B.edge) (d : e.base ∈ D) :
    u ∈ B.landings base D := by
  obtain ⟨j, ⟨hj, t, p⟩, rfl⟩ := l
  have r := h.reg.rTwo
  have m := p.symm r
  -- The move from foot to edge takes strictly positive time.
  have pos : 0 < -t := by
    rcases lt_trichotomy t 0 with n | rfl | n
    · exact neg_pos.mpr n
    · obtain rfl := (Move.shot_zero p.left).symm.trans p.end_at
      exact ((h.foot_inside hj).2 edge).elim
    · exact (h.noLt edge (p.lt r n)).elim
  have b := (h.initial _ (h.foot_inside hj)).mpr hj
  have st := ST.shoot_zero m.left j.vec
  have eq : B.world.shoot j.base j.vec (-t) = e.base :=
    congrArg (fun z => z.base) m.end_at
  have sub := ST.time_mono m.time
  rw [uIcc_of_le pos.le] at sub
  refine ⟨⟨stage.cauchy.sub b, b, (aim_cast stage h (h.foot_inside hj)).mpr m.aim⟩,
    -t, _, _, ⟨pos, (r.geodesic_shoot ..).mono sub,
    by rwa [st], by rw [st]; rfl, by rw [st, ST.shootVel_zero m.left]; rfl,
    ?_, by rwa [eq]⟩, by rwa [eq]⟩
  -- No earlier edge visits.
  intro s hs
  have k := sub ⟨hs.1, hs.2.le⟩
  have lt := (r.shoot_arc m.left m.aim.1).lt hs.2 (ST.ordConnected_times.out k m.time)
  exact ⟨ST.shoot_mem k, fun edge => h.noLt edge lt⟩

/-- If you can get from e to any inside state, hitting base from there
in S gives a match. Indeed you can keep going in the bridge all the way
to the foot (`Based`), and must be seeing the same segment in S. -/
lemma match_of_tail {t : ℝ} (hi : i.base ∈ B.inside) (m : Move B.world e t i)
    (f : Hit S base (cast B i) u) : Match B e u := by
  have r := h.preReg.rTwo
  have aim := m.aim_end h.reg.rTwo
  have z : 0 ∈ B.pre.times i.base i.vec := ST.zero_mem_times.mpr hi
  have oc := ST.ordConnected_times (S := B.pre) (p := i.base) (v := i.vec)
  let j (s) : B.world.TanPt := ⟨B.pre.shoot i.base i.vec s, B.pre.shootVel i.base i.vec s⟩
  have zero : j 0 = i :=
    Atlas.TanPt.ext (ST.shoot_zero (S := B.pre) hi _) (ST.shootVel_zero (S := B.pre) hi _)

  -- In the pre-edge part, shoot back to the foot.
  obtain ⟨s, hs⟩ := (r.ends_shoot_bot hi aim.1.ne).mp
    (h.based.ends_botOf (r.shoot_causal hi aim.1.future) oc ⟨0, z⟩)
  have mem := ST.shoot_mem hs.1
  have foot := (h.base.mem_iff h.preReg.rOne mem).mpr (r.shoot_bot_boundary hs)
  have geo := r.geodesic_shoot i.base i.vec
  have move := Move.along h.reg.rTwo
    ((ST.geodesic_sub h.reg.rOne (thick h)).mp geo).1 oc z hs.1
  change Aim _ (j 0) → Move _ (j 0) (s - 0) (j s) at move
  rw [zero] at move
  refine ⟨j s, ⟨foot, _, m.trans h.reg.rTwo (move aim)⟩, ?_⟩

  -- Thus in S it's a base hit.
  have castMove := Move.along stage.regular.rTwo
    (geo.iso h.preReg.rOne stage.regular.rOne h.isoEmb.iso) oc z hs.1
  change Aim S (cast B (j 0)) → Move S (cast B (j 0)) (s - 0) (cast B (j s)) at castMove
  rw [zero] at castMove
  exact Hit.unique stage.regular.rTwo
    (fun _ p _ q => stage.cauchy.acausal.not_lt stage.regular.rOne p q)
    ⟨(h.initial _ mem).mpr foot, _, castMove f.aim⟩ f

end

/-! ## Smooth dependence of hits -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {x : E} {t : ℝ}

section

variable {d : ℕ} {M : Atlas d} {f : E → M}

lemma tends (p : M.PlotAt 1 f univ x) : Tendsto f (𝓝 x) (𝓝[M.pts] (f x)) := by
  simpa using p.tendsto

lemma cont (p : M.PlotAt 1 f univ x) : ContinuousAt f x :=
  (tends p).mono_right nhdsWithin_le_nhds

end

lemma good2 (r : S.Regular 2) : S.Good 2 := r.good.of_le (by decide)

lemma goodTan (r : S.Regular 2) : S.tan.Good 1 :=
  (good2 r).tan le_rfl

variable {f : E → S.TanPt}

lemma shot_plot (r : S.Regular 2) (o : S.Open) {g : E → ℝ}
    (p : S.tan.PlotAt 1 f univ x) (c : CAt 1 g x)
    (ht : g x ∈ S.times (f x).base (f x).vec) :
    S.tan.PlotAt 1 (fun y => S.shot (f y) (g y)) univ x ∧
      ∀ᶠ y in 𝓝 x, Aim S (f y) → Move S (f y) (g y) (S.shot (f y) (g y)) := by
  have shot := ST.Shot.of_open r o ht
  have q : (Atlas.real univ).PlotAt 1 g univ x :=
    (Atlas.plotAt_real (mem_univ _)).mpr ⟨Eventually.of_forall fun _ => mem_univ _,
      .of_cAt c (by decide)⟩
  refine ⟨(shot.mapAt (k := 1) r le_rfl).comp_plot (u := fun y => (f y, g y)) (p.prodMk q)
    ((goodTan r).prod (Atlas.good_real (thick_of_isOpen isOpen_univ))) (goodTan r)
    (mem_univ _), ?_⟩
  filter_upwards [((cont p).prodMk_nhds c.continuousAt).eventually (shot.eventually r)]
    with y s a using ⟨s.1, rfl, a⟩

/-- The hit of a transverse section is stable, even smoothly:
a plot (parametrized family) of starting states leads locally
to a plot of ending states on the section. -/
lemma cross [CompleteSpace E] (r : S.Regular 2) (o : S.Open) {b} {d : S → ℝ} {D : Set S}
    (p : S.tan.PlotAt 1 f univ x) (m : Move S (f x) t b)
    (reg : S.FuncAt 1 d b.base) (trans : S.deriv d b.base b.vec ≠ 0)
    (target : ∀ᶠ z in 𝓝[S.pts] b.base, d z = d b.base → z ∈ D) :
    ∃ g, S.tan.PlotAt 1 g univ x ∧
      ∀ᶠ y in 𝓝 x, Aim S (f y) →
        (g y).base ∈ D ∧ ∃ s, Move S (f y) s (g y) ∧ (0 < t → 0 < s) := by
  obtain ⟨ht, rfl, -⟩ := m
  let F (q : E × ℝ) := (S.shot (f q.1) q.2).base
  have p' : S.tan.PlotAt 1 (f ∘ Prod.fst) univ (x, t) :=
    p.comp (v := Prod.fst) (.of_cAt contDiffAt_fst (by decide)) (mem_univ _)
      (Eventually.of_forall fun _ => mem_univ _)
  have pp : S.PlotAt 1 F univ (x, t) :=
    (shot_plot r o p' contDiffAt_snd ht).1.base (good2 r) (mem_univ _)
  change S.FuncAt 1 d (F (x, t)) at reg
  have c := (reg.comp_plot pp r.good (mem_univ _)).cAt univ_mem
  have der := (reg.comp_tangent (t := t) (z := S.shoot _ _)
    ((r.geodesic_shoot ..).tangent _ ht) r.good ht).hasDerivAt ((r.isOpen_times o).mem_nhds ht)
  obtain ⟨g, cg, eq, e, -⟩ := CAt.implicit_solution_real c le_rfl der trans
  obtain ⟨q, step⟩ := shot_plot r o p cg (by rwa [eq])
  have pos : ∀ᶠ y in 𝓝 x, 0 < t → 0 < g y := by
    by_cases h : 0 < t
    · exact (cg.continuousAt.eventually (lt_mem_nhds (eq.symm ▸ h))).mono
        (fun _ hp _ => hp)
    exact .of_forall fun _ hp => (h hp).elim
  have tx : Tendsto (fun y => (y, g y)) (𝓝 x) (𝓝 (x, t)) :=
    tendsto_id.prodMk_nhds (eq ▸ cg.continuousAt)
  refine ⟨_, q, ?_⟩
  filter_upwards [e, tx.eventually ((tends pp).eventually target), step, pos]
    with y ey ok move pos aim
  exact ⟨ok ey, _, move aim, pos⟩

end

/-! ## Base section in S -/

section

variable (stage : S.Stage base Λ J) {a : S.TanPt}
include stage

lemma Aim.exists_hit (h : Aim S a) (p : a.base ∈ S.pts) :
    ∃ u, Hit S base a u := by
  obtain ⟨t, ht, e⟩ := stage.cauchy.shoot_hits stage.regular.rTwo stage.open_ p h.1.future h.1.ne
  exact ⟨S.shot a t, e, t, ht, rfl, h⟩

lemma launch_plot [CompleteSpace E] {f : E → S.TanPt} {x : E}
    (p : S.tan.PlotAt 1 f univ x) (aim : ∀ᶠ y in 𝓝 x, Aim S (f y)) :
    ∃ g, S.tan.PlotAt 1 g univ x ∧ ∀ᶠ y in 𝓝 x, Hit S base (f y) (g y) := by
  have r := stage.regular.rTwo
  obtain ⟨b, hb, t, m⟩ := aim.self_of_nhds.exists_hit stage
    (p.mem.self_of_nhdsWithin (mem_univ x))
  obtain ⟨d, tempo, hd⟩ := stage.slice.defines b.base hb
  have d0 := (hd.self_of_nhdsWithin m.right).mp hb
  have timelike := (m.aim_end r).1
  obtain ⟨g, q, hit⟩ := cross r stage.open_ p m tempo.reg
    (tempo.pos _ timelike.future timelike.ne).ne'
    (hd.mono (fun _ e h => e.mpr (h.trans d0)))
  refine ⟨g, q, ?_⟩
  filter_upwards [aim, hit] with y a h
  obtain ⟨e, s, m, -⟩ := h a
  exact ⟨e, s, m⟩

/-- Hits on base from an open set of states cover a neighborhood in launches. -/
lemma launch_open (hit : Hit S base a u) {U : Set S.TanPt}
    (stable : ∀ᶠ z in 𝓝[S.tan.pts] a, ∀ v, Hit S base z v → v ∈ U) :
    U ∈ 𝓝[S.launch base] u := by
  obtain ⟨-, s, k⟩ := hit
  have r := stage.regular.rTwo
  obtain ⟨time, rfl, -⟩ := k.symm r
  have shot := ST.Shot.of_open r stage.open_ time
  have pair : Tendsto (fun w => (w, -s)) (𝓝 u) (𝓝 (u, -s)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have moves := pair.eventually (shot.eventually r)
  have c := (shot.cont r).tendsto.comp pair
  have cont : Tendsto (fun w => S.shot w (-s)) (𝓝 u) (𝓝[S.tan.pts] (S.shot u (-s))) :=
    tendsto_nhdsWithin_iff.mpr ⟨c, moves.mono fun _ m => ST.shoot_mem m.1⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [moves, cont.eventually stable] with w p q l
  have m : Move S w (-s) _ := ⟨p.1, rfl, l.2.2⟩
  exact q w ⟨l.2.1, _, m.symm r⟩

end

/-!
## Through an edge chart

The chart metric extends across the edge. On its negative side it maps to
the bridge and to S. In particular, its tangent map to S there is locally
open. This lets us pull back not only flights but open conditions on flights.
-/

lemma transverse {foot edge} {U G d place}
    (c : S.EdgeChart foot edge Λ J U G d place)
    {x} (hx : x ∈ U) (hz : d x = 0) {v} (tim : StableAttractors.Timelike (G x) dtCov v) :
    0 < fderiv ℝ d x v := by
  have n := c.null x hx hz
  have o := c.temporal x hx
  have k := o.bil_neg tim n.future n.ne
  rw [Mat.bil_neg_right, o.isMetric.bil_inv_mv_right, neg_neg_iff_pos] at k
  rw [fderiv_eq_sum]
  exact k

/-- An edge chart in our setting. -/
structure Dock {S : ST} (B : Bridge S) (base : Set S) (Λ : ℝ) (J : ℕ) where
  stage : S.Stage base Λ J
  h : B.Portal base Λ J
  U : Set (X 4)
  G : X 4 → Mat 4
  d : X 4 → ℝ
  place : X 4 → B.world
  chart : B.world.EdgeChart B.foot B.edge Λ J U G d place

namespace Dock

variable (d : Dock B base Λ J) {x : X 4}

def closed := {x ∈ d.U | d.d x ≤ 0}
def neg := {x ∈ d.U | d.d x < 0}
def edge := {x ∈ d.U | d.d x = 0}
abbrev wall := ST.coord d.closed d.G
abbrev full := ST.coord d.U d.G

/-- Change bookkeeping to wall (same position and velocity). -/
def lower (a : d.full.TanPt) : d.wall.TanPt := ⟨a.base, a.vec⟩

/-- Put a state in the bridge (nonpositive side, including edge). -/
def put (a : d.full.TanPt) :=
  d.wall.tanMap B.world.toAtlas d.place (d.lower a)

/-- Put a state in S (strict side). -/
def send :=
  d.wall.tanMap S.toAtlas (B.into ∘ d.place)

lemma reg : d.full.Regular 40 :=
  ST.regular_coord_temporal (thick_of_isOpen d.chart.isOpen) fun _ => d.chart.temporalAt

lemma wall_reg : d.wall.Regular 40 := d.chart.coord_reg

lemma op : d.full.Open := Atlas.open_euclid d.chart.isOpen

lemma open_neg : IsOpen d.neg :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (d.chart.isOpen.mem_nhds hx.1)
      ((d.chart.reg _ hx.1).continuousAt (gt_mem_nhds hx.2))

lemma of_neg : d.neg ⊆ d.closed := fun _ h => ⟨h.1, h.2.le⟩
lemma of_edge : d.edge ⊆ d.closed := fun _ h => ⟨h.1, h.2.le⟩

lemma on_edge (hx : x ∈ d.edge) : d.place x ∈ B.edge :=
  (d.chart.edge_at _ hx.1 hx.2.le).mpr hx.2

lemma inside (hx : x ∈ d.neg) : d.place x ∈ B.inside :=
  ⟨d.chart.piece.toIsoEmb.emb.maps (d.of_neg hx),
    fun e => hx.2.ne ((d.chart.edge_at _ hx.1 hx.2.le).mp e)⟩

lemma place_iso (hx : x ∈ d.closed) : d.wall.IsoAt B.world d.place x :=
  d.chart.piece.toIsoEmb.isoAt hx

/-! Comparing tangent maps through

    wall → bridge (inside) → S.
-/

lemma pre_place (hx : x ∈ d.neg) : d.wall.IsoAt B.pre d.place x :=
  (d.place_iso (d.of_neg hx)).sub_cod d.wall_reg d.h.reg (d.of_neg hx)
    (mem_nhdsWithin_of_mem_nhds (mem_of_superset (d.open_neg.mem_nhds hx)
      (fun _ hy => (d.inside hy).2)))

lemma into (hx : x ∈ d.neg) : d.wall.IsoAt S (B.into ∘ d.place) x :=
  (d.h.isoEmb.isoAt (d.inside hx)).comp (T := B.pre) (d.pre_place hx)
    d.wall_reg d.h.preReg d.stage.regular (d.of_neg hx)

variable {a b : d.full.TanPt} {t : ℝ} {p : d.wall.TanPt}

lemma send_eq (hx : a.base ∈ d.neg) : d.send (d.lower a) = cast B (d.put a) := by
  have l : (1:ℕ∞) ≤ 2 := by decide
  have w := d.of_neg hx
  have diff := ((d.place_iso w).map.of_le l).diff_sub_cod
    d.wall_reg.good d.h.reg.good w (V := B.edgeᶜ) (d.inside hx).2
  have comp := ((d.h.isoEmb.isoAt (d.inside hx)).map.of_le l).tanMap_comp
    (M := d.wall.toAtlas) (N := B.pre.toAtlas) (z := d.lower a) (f := d.place)
    ((d.pre_place hx).map.of_le l) d.wall_reg.good d.h.preReg.good d.stage.regular.good w
  refine comp.trans (congrArg _ (Atlas.TanPt.ext (M := B.pre.toAtlas) rfl ?_))
  change (d.wall.diff (B.world.sub B.edgeᶜ).toAtlas d.place a.base).mv _ = _
  rw [diff]
  rfl

lemma send_map (hx : p.base ∈ d.neg) : d.wall.tan.MapAt S.tan 1 d.send p :=
  (d.into hx).map.tan (good2 d.wall_reg.rTwo) (good2 d.stage.regular.rTwo) (d.of_neg hx)

lemma onto (hx : p.base ∈ d.neg) :
    𝓝[S.tan.pts] (d.send p) ≤ map d.send (𝓝 p) := by
  have r := d.wall_reg.rTwo
  have w := d.of_neg hx
  have i : d.wall.Interior p.base :=
    Atlas.interior_euclid.mpr (d.open_neg.subset_interior_iff.mpr d.of_neg hx)
  refine le_trans ?_ (map_mono (nhdsWithin_le_nhds (s := d.wall.tan.pts)))
  refine (d.send_map hx).onto (goodTan r) (goodTan d.stage.regular.rTwo)
    ((Atlas.interior_tan_iff (good2 r)).mpr i) (Mat.det_ne_iff.mpr ?_)
  exact (d.into hx).map.tan_immersion (good2 r) (good2 d.stage.regular.rTwo) w
    (Mat.mv_injective ((d.into hx).det d.wall_reg w))

lemma send_aim (hx : a.base ∈ d.neg) : Aim S (d.send (d.lower a)) ↔ Aim d.full a :=
  aim_iso (a := d.lower a) d.wall_reg.rOne d.stage.regular.rOne (d.into hx) (d.of_neg hx)

lemma put_aim (hx : a.base ∈ d.closed) : Aim B.world (d.put a) ↔ Aim d.full a :=
  aim_iso (a := d.lower a) d.wall_reg.rOne d.h.reg.rOne (d.place_iso hx) hx

lemma put_surj (hx : x ∈ d.closed) {e : B.world.TanPt} (p : d.place x = e.base) :
    ∃ a : d.full.TanPt, a.base = x ∧ d.put a = e := by
  refine ⟨⟨x, (d.wall.diff B.world.toAtlas d.place x).inv.mv e.vec⟩, rfl,
    Atlas.TanPt.ext p (Mat.mv_inv_mv ((d.place_iso hx).det d.wall_reg hx) _)⟩

/-! ## Negative-time moves from the edge -/

lemma reg_d (hx : x ∈ d.U) : CAt 1 d.d x :=
  (d.chart.reg _ hx).of_le (by decide)

lemma func_d (hx : x ∈ d.U) : d.full.FuncAt 1 d.d x :=
  (Atlas.funcAt_euclid hx).mpr (.of_cAt (d.reg_d hx) (by decide))

lemma transv (hx : x ∈ d.edge) {v} (tim : d.full.Timelike x v) :
    0 < d.full.deriv d.d x v := by
  rw [Atlas.deriv_euclid hx.1,
    eDeriv_of_cAt (thick_of_isOpen d.chart.isOpen) hx.1 (d.reg_d hx.1)]
  exact transverse d.chart hx.1 hx.2 tim

/-- Strict fence argument: a zero at t forces negativity earlier. -/
lemma fence {F V : ℝ → ℝ} {s : ℝ} (lt : s < t)
    (der : ∀ u ∈ Icc s t, HasDerivAt F (V u) u)
    (pos : ∀ u ∈ Icc s t, F u = 0 → 0 < V u) (z : F t = 0) :
    F s < 0 := by
  by_contra! h
  have nonneg : ∀ ⦃u⦄, u ∈ Icc s t → 0 ≤ F u :=
    image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => 0) continuousOn_const
      (fun _ _ => (hasDerivAt_const ..).hasDerivWithinAt) h
      (fun _ hu => (der _ hu).continuousAt.continuousWithinAt)
      (fun _ hu => (der _ (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (fun _ hu e => pos _ (Ico_subset_Icc_self hu) e.symm)
  have ht := right_mem_Icc.mpr lt.le
  apply (pos t ht z).not_ge
  apply le_of_tendsto ((der t ht).tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ico_mem_nhdsLT lt] with u hu
  rw [slope_def_field, z, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (nonneg (Ico_subset_Icc_self hu)) (sub_nonpos.mpr hu.2.le)

lemma before (m : Move d.full b t a) (hb : b.base ∈ d.edge) (n : t < 0) :
    a.base ∈ d.neg := by
  have r := d.reg.rTwo
  have sub := ST.time_mono m.time
  rw [uIcc_of_ge n.le] at sub
  let x := d.full.shoot b.base b.vec
  let v := d.full.shootVel b.base b.vec
  refine ⟨m.right, ?_⟩
  rw [← m.end_at]
  refine fence (F := d.d ∘ x) (V := fun u => d.full.deriv d.d (x u) (v u)) n ?_ ?_ ?_
  · intro u hu
    have p := sub hu
    exact ((d.func_d (ST.shoot_mem p)).comp_tangent (z := x)
      ((r.geodesic_shoot ..).tangent u p) r.good p).hasDerivAt ((r.isOpen_times d.op).mem_nhds p)
  · exact fun _ hu z => d.transv ⟨ST.shoot_mem (sub hu), z⟩ (r.shoot_timelike (sub hu) m.aim.1)
  · simpa only [Function.comp_apply, x, ST.shoot_zero m.left] using hb.2

lemma move_put (m : Move d.full b t a) (hb : b.base ∈ d.edge) (n : t < 0) :
    Move B.world (d.put b) t (d.put a) := by
  have sub := ST.time_mono m.time
  rw [uIcc_of_ge n.le] at sub
  have g := (d.reg.rTwo.geodesic_shoot ..).mono sub
  -- Stay on the nonpositive side.
  have wall : MapsTo (d.full.shoot b.base b.vec) (Icc t 0) d.closed := by
    intro s hs
    rcases hs.2.lt_or_eq with l | e
    · exact d.of_neg (d.before (a := d.full.shot b s) ⟨sub hs, rfl, m.aim⟩ hb l)
    · rw [e, ST.shoot_zero m.left]
      exact d.of_edge hb
  -- Hence a geodesic there, hence a geodesic in the bridge.
  have met y (hy : y ∈ d.U) : MetricAt 1 d.G y :=
    (d.chart.regular _ hy).lower (by decide)
  have w := (ST.geodesic_coord d.wall_reg.rOne (fun y hy => met y hy.1) wall).mpr
    ((ST.geodesic_coord d.reg.rOne met g.maps).mp g)
  have g' := w.iso d.wall_reg.rOne d.h.reg.rOne d.chart.piece.toIsoEmb.iso
  have p := Move.along d.h.reg.rTwo g' ordConnected_Icc
    (right_mem_Icc.mpr n.le) (left_mem_Icc.mpr n.le)
  change Aim _ (d.put (d.full.shot b 0)) →
    Move _ (d.put (d.full.shot b 0)) _ (d.put (d.full.shot b t)) at p
  rw [Move.shot_zero m.left, sub_zero, m.end_at] at p
  exact p ((d.put_aim (d.of_edge hb)).mpr m.aim)

lemma match_of_hit (m : Move d.full b t a) (hb : b.base ∈ d.edge) (n : t < 0)
    (hit : Hit S base (d.send (d.lower a)) u) :
    Match B (d.put b) u := by
  have neg := d.before m hb n
  rw [d.send_eq neg] at hit
  exact match_of_tail d.stage d.h (d.inside neg) (d.move_put m hb n) hit

lemma earlier (hb : b.base ∈ d.edge) :
    ∃ t < 0, t ∈ d.full.times b.base b.vec := by
  have z : 0 ∈ d.full.times b.base b.vec := ST.zero_mem_times.mpr hb.1
  exact (eventually_mem_nhdsWithin (s := Iio 0) |>.and
    (((d.reg.rTwo.isOpen_times d.op).eventually_mem z).filter_mono nhdsWithin_le_nhds)).exists

/-! ## Two engines -/

/-- For plots of final states, matched launch varies smoothly. -/
lemma plot_match [CompleteSpace E] {f : E → d.full.TanPt} {y}
    (p : d.full.tan.PlotAt 1 f univ y)
    (edge : ∀ᶠ x in 𝓝 y, (f x).base ∈ d.edge ∧ Aim d.full (f x)) :
    S.tan.PlotAt 1 (matched B ∘ d.put ∘ f) univ y := by
  -- A short step back in dock coordinates lands in the negative side.
  obtain ⟨t, n, ht⟩ := d.earlier edge.self_of_nhds.1
  have r := d.reg.rTwo
  let a x := d.full.shot (f x) t
  obtain ⟨q, step⟩ := shot_plot r d.op p (g := fun _ => t) contDiffAt_const ht
  have neg : ∀ᶠ x in 𝓝 y, (a x).base ∈ d.neg ∧ Aim S (d.send (d.lower (a x))) := by
    filter_upwards [edge, step] with x e m
    have nx := d.before (m e.2) e.1 n
    exact ⟨nx, (d.send_aim nx).mpr ((m e.2).aim_end r)⟩
  -- Thus a plot in the closed part too.
  have wall : d.wall.tan.PlotAt 1 (d.lower ∘ a) univ y :=
    (Atlas.plotAt_tan_euclid d.chart.thick (mem_univ _)).mpr
      ⟨(neg.mono (fun _ h => d.of_neg h.1)).filter_mono nhdsWithin_le_nhds,
        ((Atlas.plotAt_tan_euclid
          (thick_of_isOpen d.chart.isOpen) (mem_univ _)).mp q).2⟩
  -- Now project to launches in S.
  have ps := (d.send_map (p := d.lower (a y)) neg.self_of_nhds.1).comp_plot
    (u := d.lower ∘ a) wall (goodTan d.wall_reg.rTwo) (goodTan d.stage.regular.rTwo) (mem_univ _)
  obtain ⟨g, plot, hits⟩ := launch_plot d.stage ps (neg.mono fun _ h => h.2)
  apply plot.congr (mem_univ _)
  rw [nhdsWithin_univ]
  filter_upwards [edge, step, hits] with x e m hit
  exact (d.match_of_hit (m e.2) e.1 n hit).matched_eq d.stage d.h

variable {D : Set B.world}

lemma place_near (hx : x ∈ d.edge)
    (hd : D ∈ 𝓝[B.edge] (d.place x)) :
    ∀ᶠ y in 𝓝 x, y ∈ d.edge → d.place y ∈ D := by
  apply eventually_nhdsWithin_iff.mp
  have t := (d.place_iso (d.of_edge hx)).map.tendsto
  exact (tendsto_nhdsWithin_iff.mpr ⟨(t.mono_left (nhdsWithin_mono _ d.of_edge)).mono_right
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ hy => d.on_edge hy⟩) hd

/-- Openness locally: states in S hitting D. -/
lemma stable (m : Move d.full b t a) (hb : b.base ∈ d.edge) (n : t < 0)
    (neigh : D ∈ 𝓝[B.edge] (d.place b.base)) :
    ∀ᶠ z in 𝓝[S.tan.pts] (d.send (d.lower a)), ∀ u, Hit S base z u → u ∈ B.landings base D := by
  have neg := d.before m hb n
  have r := d.reg.rTwo

  -- Pull back to states near a, in plain Euclidean coordinates.
  apply d.onto (p := d.lower a) neg
  let x := (a.base, a.vec)
  have params : Tendsto (fun v : d.wall.TanPt => (v.base, v.vec)) (𝓝 (d.lower a)) (𝓝 x) := by
    have g := good2 d.wall_reg.rTwo
    obtain ⟨tb, tv⟩ := (Atlas.tendsto_tan_iff (z := d.lower a) g
      (g.isChart Atlas.euclid_mem) (d.of_neg neg)).mp tendsto_id
    exact (tb.mono_right nhdsWithin_le_nhds).prodMk_nhds (by simpa [Chart.euclid, lower] using tv)
  let z (y : X 4 × X 4) : d.full.TanPt := ⟨y.1, y.2⟩
  apply params.eventually (p := fun y => ∀ u, Hit S base (d.send (d.lower (z y))) u →
    u ∈ B.landings base D)
  have neg' : ∀ᶠ y in 𝓝 x, y.1 ∈ d.neg :=
    continuous_fst.continuousAt (d.open_neg.mem_nhds neg)
  have plot : d.full.tan.PlotAt 1 z univ x :=
    (Atlas.plotAt_tan_euclid (thick_of_isOpen d.chart.isOpen) (mem_univ _)).mpr
      ⟨(neg'.filter_mono nhdsWithin_le_nhds).mono (fun _ hx => hx.1),
        .of_cAt contDiffAt_fst (by decide), .of_cAt contDiffAt_snd (by decide)⟩

  -- Flow forward from there to the edge in D.
  have target : ∀ᶠ p in 𝓝[d.U] b.base, d.d p = d.d b.base → p ∈ d.edge ∩ d.place ⁻¹' D := by
    filter_upwards [eventually_mem_nhdsWithin,
      (d.place_near hb neigh).filter_mono nhdsWithin_le_nhds] with p hp h eq
    have he : p ∈ d.edge := ⟨hp, eq.trans hb.2⟩
    exact ⟨he, h he⟩
  obtain ⟨g, -, arrives⟩ := cross r d.op plot (m.symm r)
    (d.func_d hb.1) (d.transv hb m.aim.1).ne' target

  -- The corresponding launches therefore land in D.
  filter_upwards [arrives, neg'] with y cross neg u hit
  obtain ⟨⟨edge, ok⟩, s, k, pos⟩ := cross ((d.send_aim neg).mp hit.aim)
  have step := neg_neg_of_pos (pos (neg_pos.mpr n))
  exact (d.match_of_hit (k.symm r) edge step hit).lands d.stage d.h (d.on_edge edge) ok

/-- Every final state admits a match. For any neighborhood on the edge,
launches landing in it contain a neighborhood of this launch. -/
lemma open_match (hb : b.base ∈ d.edge) (aim : Aim d.full b) :
    ∃ u, Match B (d.put b) u ∧ ∀ D ∈ 𝓝[B.edge] (d.place b.base),
      B.landings base D ∈ 𝓝[S.launch base] u := by
  obtain ⟨t, n, ht⟩ := d.earlier hb
  have m : Move d.full b t (d.full.shot b t) := ⟨ht, rfl, aim⟩
  have neg := d.before m hb n
  obtain ⟨u, hit⟩ := ((d.send_aim neg).mpr (m.aim_end d.reg.rTwo)).exists_hit d.stage
    ((d.send_map (p := d.lower (d.full.shot b t)) neg).mem_pts (d.of_neg neg))
  exact ⟨u, d.match_of_hit m hb n hit, fun D neigh =>
    launch_open d.stage hit (d.stable m hb n neigh)⟩

end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Fall
