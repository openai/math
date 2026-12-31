module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.SkyCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.Lens -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTopAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCompareAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

-- internal

/-!
# Cone foliation and optical coordinates (V B3)

Any timelike line in the eligible tube gives foliation and
coordinates for each of the three legs. Inverse smoothness is
also ambient at the rims; at vertices only emission-time continuity
is asserted. Interior events in the tube, even if not known to lie
on the same timelike line, satisfy cone separation and contact for
chronologically related pairs.

See `Lens` for the global foliation and monotonicity proofs. Here
we prove separation and contact.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive -- internal

open scoped Est

open Set Filter Topology Ray Cone

variable {g : Pair} {h : Side → Horizon} {a : ℝ → X 3}
  {R : ℝ} {l : Leg} {x y : X 4} {d : X 3} {u t : ℝ} {k : ℕ∞}

public lemma ConeTube.achronal (hc : ConeTube g h R) {z : Phase 3}
    (hx : event u z ∈ tube R) (ht : u ≤ t) (s : Segment (g .inner) u t z (tube 1)) :
    ¬ Ch (g .inner) (event u z) (event t (flow (g .inner) 0 u t z)) := /-impl-/ by
  obtain ⟨_, _, _, p, he⟩ := target_segment hc (tube_mem_cons.mp hx) s (.inr ⟨rfl, ht⟩)
  have n := (p.not_ch rfl).1
  rw [hit, he] at n
  exact n

/-- If the two ends read the same emission time the ray has to be aligned. -/
public lemma ConeTube.emit_rigid (hc : ConeTube g h R) (ha : IsLine 1 g R a)
    (hd : d ∈ shell 3) (ht : t ∈ times g l a u d) (hf : l.Away u t)
    {r : ℝ} {w : Phase 3} (s : Segment (g l.side) t r w (tube 1))
    (eq : event t w = hit g l a u d t)
    (hy : event r (flow (g l.side) 0 t r w) ∈ l.region h)
    (end_level : emit g l a (event r (flow (g l.side) 0 t r w)) = u) (ne : t ≠ r) :
    ang (ride g l a u d t).2 = ang w.2 := /-impl-/ by
  have p := Target.mk (Lens.mk hc ha) hd ht
  have b := p.charts
  let f := track (g l.side) t w
  let F (x) := emit g l a (f x)
  have start : f t = hit g l a u d t := by simpa [f, track, flow_self] using eq
  have ft : F t = u := by unfold F; rw [start]; exact b.emit_hit p
  change F r = u at end_level
  have mono : MonotoneOn F (uIcc t r) := by
    refine b.emit_mono s ?_
    rcases max_choice t r with h|h
    · change f _ ∈ _
      rw [h, start]
      exact p.region
    · rw [h]
      exact hy
  have zero : HasDerivWithinAt F 0 (uIcc t r) t := by
    refine (hasDerivWithinAt_const t _ u).congr ?_ ft
    intro x hx
    have h := mono.mapsTo_uIcc hx
    rw [ft, end_level, uIcc_self] at h
    exact h

  by_contra h
  have df := track_deriv (s.mono left_mem_uIcc).flows
  rw [flow_self] at df
  obtain ⟨v, vp, der⟩ := (b.chart p hf).rises p start df
    (strict_blade p.good s.flows.start eq.symm h)
  exact vp.ne ((uniqueDiffOn_uIcc ne t left_mem_uIcc).eq_deriv _ zero der.hasDerivWithinAt)

-- begin internal

namespace Cone

open Function

/-! ## Broadcasting and separation -/

lemma Target.le_hit (p : Target g h R .future a u d t) :
    (spacetime (g .inner)).Le (vertex a u) (hit g .future a u d t) := by
  rw [← event_start g a u d]
  exact le_segment (p.cone.side₁ .inner).regular p.time.1 (p.inside_segment rfl)

/-- Can wait between the emissions. -/
lemma Lens.broadcast (b : Lens g h R a) (hx : x ∈ Leg.past.region h) :
    ∀ᶠ t in atTop, ∀ y ∈ tube 1, y 0 = t → Ch (g .inner) x y := by
  obtain ⟨C, hC⟩ := b.end_bound
  filter_upwards [eventually_gt_atTop (emit g .past a x + C)] with t h y hy rfl
  have s := b.charts.shot hx
  have r := b.charts.shot (l := .future) hy
  have q := b.target r
  have hg := b.cone.side₁ .inner
  rw [← s.2.2, ← r.2.2]
  refine le_trans_ch hg le_rfl (b.target s).le_vertex ((b.ch ?_).trans_le hg le_rfl q.le_hit)
  exact lt_of_add_lt_add_right (h.trans_le (q.time.2.trans (hC b _ _ q.unit)))

variable {a' : ℝ → X 3} {v : ℝ} {d' : X 3}

lemma Target.le_outer (p : Target g h R .outer a u d t) (b : Charted g h R a') :
    emit g .future a' (vertex a u) ≤ emit g .outer a' (hit g .outer a u d t) := by
  have c := p.run.bottom
  have s := b.emit_le (l := .future) c.lt.le c.seg c.seg.mem
  rw [event_start] at s
  have w := b.emit_le (l := .outer) p.time (p.run.outer p.time) p.region
  rw [p.run.newborn_event, emit, b.decode_cross c.over] at w
  exact s.trans w

lemma Target.separate (p : Target g h R l a u d t) (q : Target g h R l a' v d' t)
    (ch : Ch (g .inner) (vertex a u) (vertex a' v)) :
    hit g l a u d t ≠ hit g l a' v d' t := by
  have hg := p.cone.side₁ .inner
  intro eq
  cases l with
  | past =>
    apply (q.not_ch rfl).2
    rw [← eq]
    exact le_trans_ch hg le_rfl p.le_vertex ch
  | future =>
    apply (p.not_ch rfl).1
    rw [eq]
    exact ch.trans_le hg le_rfl q.le_hit
  | outer =>
    have h := p.charts.emit_lt (q.vertex_region (l := .future) rfl v) ch
    have le := q.le_outer p.charts
    rw [← eq, p.charts.emit_hit p] at le
    exact (h.trans_le le).ne (p.charts.vertex_emit rfl u)

/-! ## Meetings of opposite cones -/

/-- Event split into time and space; for using the column through it. -/
structure Node where
  t : ℝ
  pos : X 3

abbrev Node.col (e : Node) (_ : ℝ) := e.pos
abbrev Node.here (e : Node) := vertex e.col e.t

lemma as_node (x : X 4) : ∃ e : Node, e.here = x :=
  ⟨⟨x 0, X.tail x⟩, X.cons_tail x⟩

lemma Node.lens (e : Node) (hc : ConeTube g h R) (he : e.here ∈ tube R) :
    Lens g h R e.col :=
  (column hc _ (tube_mem_cons.mp he)).toLens

structure Span (g : Pair) (h : Side → Horizon) (R : ℝ) (e f : Node) : Prop where
  cone : ConeTube g h R
  first : e.here ∈ tube R
  stop : f.here ∈ tube R
  ch : Ch (g .inner) e.here f.here

/-- A span and one meeting as in `Meet`. -/
structure Kiss (g : Pair) (h : Side → Horizon) (R : ℝ) (e f : Node)
    (d d' : X 3) (t : ℝ) : Prop extends Span g h R e f where
  meet : Meet g e.here f.here d d' t

variable {e f : Node}

lemma Span.left (s : Span g h R e f) : Lens g h R e.col := e.lens s.cone s.first
lemma Span.right (s : Span g h R e f) : Lens g h R f.col := f.lens s.cone s.stop

local notation "path₁" => hit g Leg.future e.col e.t d
local notation "path₂" => hit g Leg.past f.col f.t d'
local notation "read₂" => emit g Leg.past f.col
local notation "z₁" => ride g Leg.future e.col e.t d t
local notation "z₂" => ride g Leg.past f.col f.t d' t

namespace Kiss

variable (m : Kiss g h R e f d d' t)
include m

lemma eq : path₁ t = path₂ t := m.meet.2.2.2.2

lemma one : Target g h R .future e.col e.t d t := ⟨m.left, m.meet.1, m.meet.2.2.1⟩
lemma two : Target g h R .past f.col f.t d' t := ⟨m.right, m.meet.2.1, m.meet.2.2.2.1⟩

lemma lt : e.t < t := by
  refine lt_of_le_of_ne m.one.time.1 ?_
  rintro rfl
  apply (m.two.not_ch rfl).2
  rw [← m.eq, hit_self rfl]
  exact m.ch

lemma gt : t < f.t := by
  refine lt_of_le_of_ne m.two.time ?_
  rintro rfl
  apply (m.one.not_ch rfl).1
  rw [m.eq, hit_self rfl]
  exact m.ch

lemma inside : path₁ t ∈ Leg.past.region h := by rw [m.eq]; exact m.two.region

lemma transverse : ang z₁.2 ≠ ang z₂.2 := by
  intro hangle
  have glued := backward (m.one.inside_segment rfl) (m.two.inside_segment rfl) m.eq hangle
  have p : Target g h R .past f.col f.t d' e.t := ⟨m.right, m.two.unit, m.ch.time.le⟩
  apply (p.not_ch rfl).2
  have v : path₂ e.t = event e.t (start g e.col e.t d) :=
    by have hv := congrArg (event e.t) glued; exact hv
  rw [v, event_start]
  exact m.ch

lemma dot₁ : conormal (g .inner) t z₁ ⬝ᵥ blade (g .inner) t z₂ < 0 :=
  strict_blade m.one.good m.two.good m.eq m.transverse

lemma dot₂ : conormal (g .inner) t z₂ ⬝ᵥ blade (g .inner) t z₁ < 0 :=
  strict_blade m.two.good m.one.good m.eq.symm m.transverse.symm

variable {d'' : X 3}

lemma decode : Cone.decode g .past f.col (path₁ t) = (f.t, d') := by
  rw [m.eq]; exact m.right.charts.decode_hit m.two (.inr m.gt.ne)

lemma unique (n : Kiss g h R e f d d'' u) : (t, d') = (u, d'') := by
  have hu : t = u := by
    have s := m.one.inside_segment rfl
    have s' := n.one.inside_segment rfl
    have he : event u (flow (g Leg.past.side) 0 t u z₁) = path₁ u :=
      congrArg (event u) (s.flows.flow_change s'.flows)
    by_contra ne
    exact m.transverse.symm (m.cone.emit_rigid m.two.line m.two.unit m.two.time
      (.inr m.gt.ne) (s.change s') m.eq (he ▸ n.inside) (he ▸ congrArg Prod.fst n.decode) ne)
  subst u
  have he := congrArg Prod.snd (m.decode.symm.trans n.decode)
  exact Prod.ext rfl he

end Kiss

/-- Past emission diverges to +∞ at boundary. -/
lemma Charted.past_closed (b : Charted g h R a) (c : ℝ) :
    IsClosed {x ∈ Leg.past.region h | emit g .past a x ≤ c} := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  obtain ⟨y, hy, he⟩ := exists_follows hx
  let q : ℋ Emission := decode g .past a y
  have r : Ev (root g .past a y q) := he.mono fun h => b.shot h.1
  have mem : Ev (q ∈ Icc (x 0 - 1) c ×ˢ shell 3) := by
    evt [(cv_time hy).ev (lt_mem_nhds (sub_one_lt _)), he, r] with low he r
    exact ⟨⟨low.le.trans r.2.1, he.2⟩, r.1⟩
  obtain ⟨p, hp, cv⟩ := exists_cv_mem (isCompact_Icc.prod (isCompact_shell _)) mem
  have s := b.closed hy cv r
  have reg := (b.target s).region
  rw [s.2.2] at reg
  exact ⟨reg, (b.emit_eq reg s).trans_le hp.1.2⟩

lemma Charted.past_open (b : Charted g h R a) (c : ℝ) :
    IsOpen {x ∈ Leg.past.region h | emit g .past a x < c} :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    ((b.cone.hor _).open_gap_neg.eventually_mem hx.1).and
      ((b.continuous_emit hx.1).eventually (gt_mem_nhds hx.2))

lemma Span.exists_meet (s : Span g h R e f) (hd : d ∈ shell 3) :
    ∃ t d', Meet g e.here f.here d d' t := by
  let u := endTime g e.t (start g e.col e.t d)
  have r := (s.left.start_ride e.t hd).exits
  have conn : IsPreconnected (path₁ '' Icc e.t u) := by
    refine isPreconnected_Icc.image _ fun t ht => ?_
    have p : Target g h R .future e.col e.t d t := ⟨s.left, hd, ht⟩
    exact (p.trace_deriv rfl).continuousAt.continuousWithinAt
  have b := s.right.charts
  -- Two closed sets: past emission ≤ f.t ; ≥ f.t or undefined
  obtain ⟨_, ⟨t, ht, rfl⟩, ⟨mem, le⟩, h⟩ := isPreconnected_closed_iff.mp conn _ _
    (b.past_closed f.t) (b.past_open f.t).isClosed_compl
    (fun x _ => or_iff_not_imp_left.mpr fun h hx => h ⟨hx.1, hx.2.le⟩)
    ⟨e.here, ⟨e.t, left_mem_Icc.mpr r.lt.le, hit_self rfl⟩,
      s.left.vertex_region rfl _,
      (b.emit_lt (l := .past) (b.vertex_region rfl _) s.ch).le.trans_eq (b.vertex_emit rfl _)⟩
    ⟨path₁ u, ⟨u, right_mem_Icc.mpr r.lt.le, rfl⟩, fun hx =>
      ((s.cone.hor _).rad_lt_of_gap (le_of_lt hx.1)).ne r.rim⟩
  have level : read₂ (path₁ t) = f.t :=
    le.antisymm (le_of_not_gt fun lt => h ⟨mem, lt⟩)
  have shot := b.shot mem
  rw [level, Shot, hit_time] at shot
  exact ⟨t, _, hd, shot.1, ht, shot.2.1, shot.2.2.symm⟩

lemma Span.meeting_ang (s : Span g h R e f) (hd : d ≠ 0) :
    Kiss g h R e f (ang d) (meeting g e.here f.here d).2 (meeting g e.here f.here d).1 := by
  obtain ⟨t, b, m⟩ := s.exists_meet (ang_mem hd)
  refine ⟨s, ?_⟩
  exact Classical.epsilon_spec
    (p := fun q : ℝ × X 3 => Meet g e.here f.here (ang d) q.2 q.1) ⟨(t, b), m⟩

lemma Span.meets (s : Span g h R e f) (hd : d ∈ shell 3) :
    Kiss g h R e f d (meeting g e.here f.here d).2 (meeting g e.here f.here d).1 := by
  simpa only [ang_of_mem hd] using s.meeting_ang (ne_zero_of_mem_shell hd)

lemma Kiss.value (m : Kiss g h R e f d d' t) :
    meeting g e.here f.here d = (t, d') := (m.meets m.one.unit).unique m

lemma as_span (hc : ConeTube g h R) (hx : x ∈ tube R) (hy : y ∈ tube R)
    (ch : Ch (g .inner) x y) :
    ∃ e f : Node, e.here = x ∧ f.here = y ∧ Span g h R e f := by
  obtain ⟨e, rfl⟩ := as_node x
  obtain ⟨f, rfl⟩ := as_node y
  exact ⟨e, f, rfl, rfl, hc, hx, hy, ch⟩

lemma Span.around (s : Span g h R e f) {x y : ℋ (X 4)} (hx : Cv x e.here) (hy : Cv y f.here) :
    Ev (∃ R', ∃ e f : Node, e.here = x ∧ f.here = y ∧ Span g h R' e f) := by
  obtain ⟨R', lt, c⟩ := s.cone.enlarge ((rad_nonneg _).trans s.first)
  have hn {z} (hz : z ∈ tube R) : tube R' ∈ 𝓝 z := by
    rw [← mem_interior_iff_mem_nhds, tube_interior]
    exact lt_of_le_of_lt hz lt
  have ne {z} (hz : z ∈ tube R) : 𝓝[tube 1] z = 𝓝 z :=
    nhdsWithin_eq_nhds.mpr (mem_of_superset (hn hz) (fun _ h => c.standard h))
  obtain ⟨U, hU, V, hV, ch⟩ := s.ch.near
    (fun z h => (((c.side₁ _).good z h).smooth.continuousAt).continuousWithinAt)
  rw [ne s.first] at hU
  rw [ne s.stop] at hV
  evt [hx.ev (hn s.first), hy.ev (hn s.stop), hx.ev hU, hy.ev hV] with he hf hu hv
  exact ⟨R', as_span c he hf (ch _ hu _ hv)⟩

/-! ## Contact regularity and rank -/

/-- Fixed emission event: pencil tangent in space-time. -/
abbrev spread (g : Pair) (l : Leg) (a : ℝ → X 3) (u : ℝ) (d : X 3) (t : ℝ) (v : X 3 × ℝ) :=
  fderiv ℝ (point g l a) (u, d, t) (0, v)

namespace Target

variable (p : Target g h R l a u d t)
include p

lemma moves (v : X 3 × ℝ) :
    Moves (fun q => hit g l a u q.1 q.2) (d, t) v (hit g l a u d t) (spread g l a u d t v) :=
  ((Moves.const (d, t) v u).pair (.id ..)).trans (.of_diff p.point_diff)

lemma tip (hs : l.side = .inner) (b : ℝ) :
    spread g l a u d t (0, b) = b • blade (g l.side) t (ride g l a u d t) :=
  (((Moves.const t b d).pair (.id ..)).trans (p.moves _)).eq
    ((Moves.id ..).deriv (p.trace_deriv hs)) (EventuallyEq.refl ..)

/-- The pencil map, augmented by a transverse direction, has full rank. -/
lemma rigidity (hf : l.Away u t) {v : X 3 × ℝ} {b : ℝ} {w : X 4}
    (hn : conormal (g l.side) t (ride g l a u d t) ⬝ᵥ w ≠ 0)
    (ht : d ⬝ᵥ v.1 = 0)
    (eq : spread g l a u d t v = b • w) : b = 0 ∧ v = 0 := by
  have null : conormal (g l.side) t (ride g l a u d t) ⬝ᵥ spread g l a u d t v = 0 :=
    (p.tangent_pair (0, v)).trans (mul_zero _)
  rw [eq, dotProduct_smul, smul_eq_mul] at null
  obtain rfl := (mul_eq_zero.mp null).resolve_right hn
  rw [zero_smul] at eq
  have ker := p.kernel hf (v := (0, v)) ht eq
  exact ⟨rfl, congrArg Prod.snd ker⟩

lemma column_reg (hs : l.side = .inner) :
    CAt 9 (fun q => Sky.hit (g .inner) q.1 q.2.1 q.2.2) (vertex a u, d, t) := by
  have s := p.inside_segment hs
  exact Sky.hit_reg s.flows fun _ hv =>
    ((p.cone.good.side _).good _ (s.mono hv).mem).smooth

end Target

namespace Kiss

abbrev Param := X 4 × X 4 × X 3
abbrev Unknown := ℝ × X 3 × ℝ

/-- Parameters: vertices and (unnormalized) future direction.
Unknowns: slice time for future; direction and slice time for past.
Equations: hit same event; past direction unit. -/
def residual (G : GField) (p : Param × Unknown) :=
  (Sky.hit G p.1.2.1 p.2.2.1 p.2.2.2 - Sky.hit G p.1.1 (ang p.1.2.2) p.2.1, len p.2.2.1)

variable (m : Kiss g h R e f d d' t)
include m

local notation "cfg" => (e.here, f.here, d)
local notation "G" => g Side.inner

lemma residual_eq : residual G (cfg, (t, d', t)) = (0, 1) := by
  rw [residual, ang_of_mem m.one.unit]
  exact Prod.ext (sub_eq_zero.mpr m.eq.symm) m.two.unit

lemma residual_reg : CAt 9 (residual G) (cfg, (t, d', t)) := by
  have a : CAt 9 (fun p => (p.1.1, ang p.1.2.2, p.2.1)) (cfg, (t, d', t)) := by
    est
    exact contDiffAt_ang (ne_zero_of_mem_shell m.one.unit)
  have b : CAt 9 (fun p => (p.1.2.1, p.2.2)) (cfg, (t, d', t)) := by est
  have r := m.one.column_reg rfl
  rw [← ang_of_mem m.one.unit] at r
  refine ((CAt.thenPost b (m.two.column_reg rfl)).sub
    (CAt.thenPost a r)).prodMk ?_
  change CAt 9 _ _
  est
  exact ne_zero_of_mem_shell m.two.unit

lemma residual_kernel (v : Unknown)
    (h : fderiv ℝ (fun y => residual G (cfg, y)) (t, d', t) v = 0) : v = 0 := by
  simp only [residual, ang_of_mem m.one.unit] at h
  have id := Moves.id (t, d', t) v
  have m₁ := id.fst.deriv (m.one.trace_deriv rfl)
  have m₂ := id.snd.trans (m.two.moves v.2)
  have he := ((m₂.sub m₁).pair (id.snd.fst.len (ne_zero_of_mem_shell m.two.unit))).velocity
  have hp := he.symm.trans h
  change (_, (d' ⬝ᵥ v.2.1) / len d') = 0 at hp
  rw [show len d' = 1 from m.two.unit, div_one, Prod.mk_eq_zero, sub_eq_zero] at hp
  obtain ⟨h₁, h₂⟩ := m.two.rigidity (.inr m.gt.ne) m.dot₂.ne hp.2 hp.1
  exact Prod.ext h₁ h₂

lemma before_end : t < endTime g (e.here 0) (Sky.phase G e.here d) := by
  change t < endTime g e.t (start g e.col e.t d)
  refine lt_of_le_of_ne m.one.time.2 ?_
  intro eq
  have low := (m.cone.hor _).rad_lt_of_gap (le_of_lt m.inside)
  rw [eq] at low
  exact low.ne m.one.run.exits.rim

/-- Nearby residual solutions are genuine meetings (and hence unique). -/
lemma locate {x y : ℋ (X 4)} {w v : ℋ (X 3)} {a b : ℋ ℝ}
    (hx : Cv x e.here) (hy : Cv y f.here) (hw : Cv w d) (ha : Cv a t)
    (he : Ev (residual G ((x, y, w), (a, v, b)) = (0, 1))) :
    Ev (meeting g x y w = (a, v)) := by
  have n := ne_zero_of_mem_shell m.one.unit
  have ca := hw.post (continuousAt_ang n)
  rw [ang_of_mem m.one.unit] at ca
  have first := cv_time hx
  have init := (m.cone.side₁ .inner).good _ (m.cone.standard m.first)
  have ph := Cv.post (hx.prodMk_nhds ca) (Sky.phase_reg init d).continuousAt
  have end_cv := Cv.post (first.prodMk_nhds ph) m.one.run.end_cont
  evt [m.around hx hy, hw.ev (eventually_ne_nhds n),
    first.eventually_lt ha m.lt, ha.eventually_lt (cv_time hy) m.gt,
    ha.eventually_lt end_cv m.before_end, he] with span hn lo hi stop eq
  obtain ⟨_, e', f', x', y', s⟩ := span
  rw [← x'] at lo stop
  rw [← y'] at hi
  rw [← x', ← y'] at eq ⊢
  obtain ⟨diff, len⟩ := Prod.mk.inj eq
  have h := (sub_eq_zero.mp diff).symm
  have time : a = b := by have z := congrFun h 0; exact z
  rw [← time] at h
  exact (s.meeting_ang hn).unique
    ⟨s, ang_mem hn, len, ⟨lo.le, stop.le⟩, hi.le, h⟩

lemma smooth : CAt 9 (fun p => meeting g p.1 p.2.1 p.2.2) cfg := by
  obtain ⟨φ, r, v, eq, -⟩ := m.residual_reg.implicit_solution (by decide)
    (invertible_kernel (by simp [Unknown, X]) m.residual_kernel)
  rw [m.residual_eq] at eq
  apply (r.fst.prodMk r.snd.fst).congr_of_eventuallyEq
  apply eventually_of_follows
  intro p hp
  have cv := Cv.post hp r.continuousAt
  rw [v] at cv
  exact m.locate hp.fst_nhds hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds cv.fst_nhds (hp.ev eq)

lemma meeting_reg : CAt 1 (meeting g e.here f.here) d :=
  CAt.thenPost (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    (m.smooth.lower (by decide))

lemma contact_reg : CAt 1 (contact g e.here f.here) d := m.meeting_reg.snd

lemma rank : SkyRank (contact g e.here f.here) d := by
  intro v hv eq
  have hn := ne_zero_of_mem_shell m.one.unit
  have angM : Moves ang d v d v :=
    ⟨differentiableAt_ang hn, ang_of_mem m.one.unit,
      by rw [fderiv_ang_of_mem m.one.unit, tanPart_of_dot hv]⟩
  let τ (w) := (meeting g e.here f.here w).1
  let u := fderiv ℝ τ d v
  have time : Moves τ d v t u :=
    ⟨m.meeting_reg.diff1.fst, by unfold τ; rw [m.value], rfl⟩
  have aim : Moves (contact g e.here f.here) d v d' 0 :=
    ⟨m.contact_reg.diff1, by rw [contact, m.value], eq⟩
  have a := (angM.pair time).trans (m.one.moves _)
  have b := ((aim).pair time).trans (m.two.moves _)
  have he := a.eq b ((eventually_ne_nhds hn).mono fun _ h => (m.meeting_ang h).eq)
  rw [m.two.tip rfl] at he
  have ker := m.one.rigidity (.inr m.lt.ne') m.dot₁.ne (v := (v, u)) hv he
  exact congrArg Prod.fst ker.2

end Kiss

lemma Span.bij (s : Span g h R e f) : BijOn (contact g e.here f.here) (shell 3) (shell 3) :=
  SkyRank.bijOn (fun _ h => (s.meets h).two.unit) (fun _ h => (s.meets h).contact_reg)
    (fun _ h => (s.meets h).rank)

end Cone

-- end internal

/-! ## API -/

public section

lemma IsLine.one (ha : IsLine k g R a) (hk : 1 ≤ k) : IsLine 1 g R a := /-impl-/
  ⟨fun t => (ha.reg t).lower hk, ha.bound, ha.time⟩

lemma Leg.times_window {z : Phase 3} (he : Exits g u z)
    (ht : t ∈ l.times g u z) : Window g l.side u t z := /-impl-/
  Leg.window he ht

namespace ConeTube

variable (hc : ConeTube g h R)
include hc

lemma vertical (p : X 3) (hp : len p ≤ R) (k : ℕ∞) : IsLine k g R (fun _ => p) := /-impl-/
  column_line hc p hp k

lemma shot_exits (hx : x ∈ tube R) (hd : d ∈ shell 3) :
    Exits g (x 0) (Sky.phase (g .inner) x d) := /-impl-/ by
  obtain ⟨e, rfl⟩ := as_node x
  exact ((e.lens hc hx).start_ride e.t hd).exits

lemma ch_line (ha : IsLine 1 g R a) (hu : u < t) :
    Ch (g .inner) (vertex a u) (vertex a t) := /-impl-/
  (Lens.mk hc ha).ch hu

section Map
variable (ha : IsLine 1 g R a)
variable (hd : d ∈ shell 3) (ht : t ∈ times g l a u d)
include ha hd ht

local notation "aim" => Target.mk (Lens.mk hc ha) hd ht -- internal

theorem region : hit g l a u d t ∈ l.region h := /-impl-/
  (aim).region

lemma off_iff : l.Off a (hit g l a u d t) ↔ l.Away u t := /-impl-/
  (aim).charts.off_iff aim

theorem emit_hit : emit g l a (hit g l a u d t) = u := /-impl-/
  (aim).charts.emit_hit aim

theorem sky_hit (hf : l.Away u t) : sky g l a (hit g l a u d t) = d := /-impl-/ by
  rw [sky, (aim).charts.decode_hit aim hf]

lemma rank_hit (hf : l.Away u t) :
    SkyRank (fun d => X.tail (hit g l a u d t)) d := /-impl-/
  (aim).rank hf

theorem decode_hit_local (hf : l.Away u t) :
    ∀ᶠ q in 𝓝 (u, d, t), q.2.1 ∈ shell 3 →
      decode g l a (hit g l a q.1 q.2.1 q.2.2) = (q.1, q.2.1) := /-impl-/
  ((aim).charts.chart aim hf).left

lemma reg_hit (hu : CAt k a u) (hg : Good (k+1) g) :
    CAt k (fun q => hit g l a q.1 q.2.1 q.2.2) (u, d, t) := /-impl-/
  (aim).point_reg hu hg

theorem reg_decode (hf : l.Away u t) (hu : CAt k a u) (hg : Good (k+1) g) :
    CAt k (decode g l a) (hit g l a u d t) := /-impl-/ by
  have p := aim
  exact (p.charts.branch p hf (p.point_reg hu hg)).reg

/-- Gradient via ray covector normalized at the vertex.
For a line with slice-normal velocity that denominator is 1. -/
theorem optical (hf : l.Away u t) (v : X 4) :
    fderiv ℝ (emit g l a) (hit g l a u d t) v =
      (-cov (g l.side (hit g l a u d t)) 0 (ride g l a u d t).2 ⬝ᵥ v) /
      ((g .inner (vertex a u)).skyQ d ⬝ᵥ X.cons 1 (deriv a u)) := /-impl-/ by
  rw [neg_dotProduct]
  exact (aim).charts.optical aim hf v

end Map

section
variable (ha : IsLine 1 g R a)
include ha

/-- The inverse of each leg, sky arbitrary at vertices. -/
theorem shot (hx : x ∈ l.region h) :
    Shot g l a (emit g l a x) (sky g l a x) x := /-impl-/
  (Lens.mk hc ha).charts.shot hx

lemma hit_decode_local (hx : x ∈ l.region h) (hf : l.Off a x) :
    ∀ᶠ y in 𝓝 x, sky g l a y ∈ shell 3 ∧
      hit g l a (emit g l a y) (sky g l a y) (y 0) = y := /-impl-/
  ((Lens.mk hc ha).charts.chart_at hx hf).2

lemma continuous_emit (hx : x ∈ l.region h) :
    ContinuousAt (emit g l a) x := /-impl-/
  (Lens.mk hc ha).charts.continuous_emit hx

lemma decode_cross (hx : x ∈ over) :
    decode g .outer a (cross .inner x) = decode g .future a x := /-impl-/
  (Lens.mk hc ha).charts.decode_cross hx

-- `_hx` is automatic; retained in the API to indicate domain.

/-- Emission increases on timelike paths (one cylinder). -/
theorem emit_lt (_hx : x ∈ l.region h) (hy : y ∈ l.region h)
    (hp : Ch (g l.side) x y) :
    emit g l a x < emit g l a y := /-impl-/
  (Lens.mk hc ha).charts.emit_lt hy hp

/-- Emission nondecreasing on any ray. -/
theorem emit_le {z : Phase 3} (hu : u ≤ t)
    (hs : Segment (g l.side) u t z (tube 1))
    (_hx : event u z ∈ l.region h)
    (hy : event t (flow (g l.side) 0 u t z) ∈ l.region h) :
    emit g l a (event u z) ≤ emit g l a (event t (flow (g l.side) 0 u t z)) := /-impl-/
  (Lens.mk hc ha).charts.emit_le hu hs hy

end

section Contact
variable {e f : X 4}
variable (he : e ∈ tube R) (hf : f ∈ tube R) (hp : Ch (g .inner) e f)
include he hf hp

/-- Rays of the same leg from chronologically related vertices never meet. -/
theorem separate {d d' : X 3} (hd : d ∈ shell 3) (hd' : d' ∈ shell 3)
    (ht : t ∈ l.times g (e 0) (Sky.phase (g .inner) e d))
    (ht' : t ∈ l.times g (f 0) (Sky.phase (g .inner) f d')) :
    (through g l.side (e 0) t (Sky.phase (g .inner) e d)).1 ≠
      (through g l.side (f 0) t (Sky.phase (g .inner) f d')).1 := /-impl-/ by
  intro eq
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  apply Target.separate (l := l) ⟨s.left, hd, ht⟩ ⟨s.right, hd', ht'⟩ hp
  exact congrArg (X.cons t) eq

theorem meet_iff {d d' : X 3} (hd : d ∈ shell 3) :
    Meet g e f d d' t ↔ meeting g e f d = (t, d') := /-impl-/ by
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  refine ⟨fun m => (Kiss.mk s m).value, fun h => ?_⟩
  have m := (s.meets hd).meet
  rwa [h] at m

theorem bijOn_contact : BijOn (contact g e f) (shell 3) (shell 3) := /-impl-/ by
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  exact s.bij

theorem rank_contact (hd : d ∈ shell 3) : SkyRank (contact g e f) d := /-impl-/ by
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  exact (s.meets hd).rank

theorem reg_meeting (hd : d ∈ shell 3) :
    CAt 9 (fun p => meeting g p.1 p.2.1 p.2.2) (e, f, d) := /-impl-/ by
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  exact (s.meets hd).smooth

variable {d' : X 3} (hm : Meet g e f d d' t)
include hm

lemma meet_interior :
    t ∈ Ioo (e 0) (f 0) ∧ gap (h .inner) (Sky.hit (g .inner) e d t) < 0 := /-impl-/ by
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  have k := Kiss.mk s hm
  exact ⟨⟨k.lt, k.gt⟩, k.inside⟩

theorem meet_transverse :
    ang (Sky.ride (g .inner) e d t).2 ≠ ang (Sky.ride (g .inner) f d' t).2 := /-impl-/ by
  obtain ⟨_, _, rfl, rfl, s⟩ := as_span hc he hf hp
  exact (Kiss.mk s hm).transverse

end Contact

/-- The stereographic patch, including ambient inverse identities. -/
theorem patch (ha : IsLine 1 g R a) (hg : Good (k+1) g)
    (b : Bool) (y : X 4) (hu : CAt k a (y 1))
    (ht : y 0 ∈ times g l a (y 1) (unstereo b (X.tail (X.tail y))))
    (hf : l.Away (y 1) (y 0)) :
    let P := param g l a b
    let C := coord g l a b
    CAt k P y ∧ CAt k C (P y) ∧
    (∀ᶠ z in 𝓝 y, C (P z) = z) ∧ (∀ᶠ z in 𝓝 (P y), P (C z) = z) := /-impl-/ by
  intro P C
  let D (z : X 4) := unstereo b (X.tail (X.tail z))
  have unit (z) : D z ∈ stereoDom b := unstereo_mem ..
  have r : CAt k (fun z => (z 1, D z, z 0)) y := by
    unfold D
    est
    exact (contDiff_unstereo _).contDiffAt
  have p := Target.mk (Lens.mk hc ha) (unit y).1 ht
  have s := p.point_reg hu hg
  have i := p.charts.branch p hf s
  have dec : CAt k (decode g l a) (P y) := i.reg
  have val : (decode g l a (P y)).snd = D y := congrArg Prod.snd i.value
  have mem := val ▸ unit y
  refine ⟨CAt.thenPost r s, ?_, ?_, ?_⟩
  · unfold C coord emit sky
    have stereo := CAt.thenPost dec.snd (contDiffAt_stereo mem)
    est
  · filter_upwards [r.continuousAt.eventually i.left] with z h
    have eq : decode g l a (P z) = (z 1, D z) := h (unit z).1
    have time : P z 0 = z 0 := hit_time ..
    unfold C coord emit sky
    rw [eq, time]
    simp only [D, stereo_unstereo]
    change X.cons (z 0) (X.cons (z.tail 0) z.tail.tail) = z
    simp
  · have ne := dec.snd.continuousAt.eventually (eventually_ne_nhds mem.2)
    filter_upwards [ne, i.right] with z hn h
    unfold P param C coord emit sky
    rw [X.tail_cons, X.tail_cons, X.cons_zero, unstereo_stereo ⟨h.1, hn⟩]
    exact h.2

/-- Coordinates repeat with adjusted time convention. -/
theorem hit_echo {L : ℝ} (ha : IsLine 1 g R a) (hp : Function.Periodic a L)
    (hg : ∀ s, Periodic (g s) L) (hd : d ∈ shell 3)
    (ht : t ∈ times g l a u d) :
    let t' := if l = .outer then t-L else t+L
    t' ∈ times g l a (u+L) d ∧
    hit g l a (u+L) d t' = echo l.side L (hit g l a u d t) := /-impl-/ by
  intro t'
  have he : t' = t + offset l.side L := by cases l <;> rfl
  have s : start g a (u+L) d = start g a u d := by
    unfold start Sky.phase vertex
    rw [hp u, X.tail_cons, X.tail_cons, (hg .inner).cons]
  have r := (Lens.mk hc ha).start_ride u hd
  rw [he, times, s, r.times_shift (hg _)]
  refine ⟨ht, ?_⟩
  rw [hit, hit, ride, ride, s, echo_event, r.through_shift (hg _) (hg _)]

end ConeTube

/-- Every point inside H reaches a whole later slice (V B3.4). -/
theorem CenterCones.eventually_ch (hc : CenterCones g h) (hg : BiAttractor g h)
    (hx : gap (h .inner) x < 0) :
    ∀ᶠ t in atTop, ∀ y ∈ tube 1, y 0 = t → Ch (g .inner) x y := /-impl-/ by
  have c := hc.tube hg
  exact (Lens.mk c (c.vertical 0 (by simp) 1)).broadcast hx

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
