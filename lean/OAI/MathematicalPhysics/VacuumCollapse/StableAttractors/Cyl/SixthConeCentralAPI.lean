module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxis
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Cone.Lens -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagFast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeTopAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI -- internal
import Mathlib.Analysis.Normed.Module.Connected -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Central rays and labels for V I–J

`Central g l R t z` means the ray visits the open tube, later for
the forward problem (l=past), earlier for adjoint (l=future).
We use spatial momenta, not unit directions, except explicit
`Sky` wrapper lemmas.
For crossing data see `CrossingAPI` (`Central.visit`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Ray Set Filter Topology

variable {g : Pair} {h : Side → Horizon} {l : Leg} {R t : ℝ} {z : Phase 3}

/-! ## Past and future central rays -/

-- begin internal

namespace Strand

def earlier (l : Leg) (a t : ℝ) :=
  l = .past ∧ t < a ∨ l = .future ∧ a < t

/-- A choice of vertex on our ray. -/
structure Anchor (g : Pair) (h : Side → Horizon) (R : ℝ) (t : ℝ) (z : Phase 3)
    (a : ℝ) : Prop where
  cone : ConeTube g h R
  seg : legSeg g t z a
  small : len (legIn g t z a).1 < R

variable {a u : ℝ}

namespace Anchor

variable (v : Anchor g h R t z a)
include v

lemma nz : (legIn g t z a).2 ≠ 0 := v.seg.flows.good.snd_ne
lemma low : gap (h .inner) (event a (legIn g t z a)) < 0 := v.cone.low v.small.le
lemma ride : Ride g a (legIn g t z a) := v.cone.rides_here _ v.small.le v.nz
lemma pass : RayPass g h a (legIn g t z a) := v.cone.ray_pass _ v.small.le v.nz

/-- Beam of variations from vertex (vertical plane there). -/
abbrev beam (g : Pair) (t : ℝ) (z : Phase 3) (a : ℝ) :=
  prop (g .inner) a t (legIn g t z a) vertPlane

lemma lag : IsLag z (beam g t z a) := by
  have h := (isLag_vertPlane _).transport v.seg.symm.flows
  rwa [v.seg.flows.flow_symm] at h

lemma projects (s : legSeg g t z u) (hne : u ≠ a) :
    Projects 2 (prop (g .inner) t u z (beam g t z a)) := by
  have c := v.seg.change s
  have w : Window g .inner a u (legIn g t z a) := v.ride.inner.mp c
  have eq := prop_change (L := vertPlane) v.seg.symm.flows c.flows
  rw [v.seg.flows.flow_symm] at eq
  rw [beam, eq]
  exact (v.ride.sight_projects w).mp (v.pass.full_sight w (fun _ => hne))

lemma rank (s : legSeg g t z u) (hne : t ≠ u) (ha : a ∉ uIcc t u) :
    Projects 2 (prop (g .inner) t u z vertPlane) :=
  v.lag.disconjugate s.flows hne fun _ hb => v.projects (s.mono hb) (ne_of_mem_of_not_mem hb ha)

lemma transverse : beam g t z a ⊓ fast .inner (g .inner) (h .inner) t z ≤ axial z := by
  have ha := v.cone.attractor .inner
  intro w hw
  obtain ⟨p, hp, rfl⟩ := hw.1
  have eq := ha.fast_flow v.seg.symm p
  have can := rayJac_can v.seg.symm.flows
  rw [v.seg.flows.flow_symm] at eq can
  exact can.axial_iff.mpr ((ha.rank_fast a v.seg.mem v.nz).mp v.pass.past ⟨eq.mp hw.2, hp⟩)

lemma past (ht : t < a) : PastRank g h t z := by
  have ha := v.cone.attractor .inner
  have hp := v.seg.flows.start.snd_ne
  refine (ha.rank_fast t v.seg.start hp).mpr (ha.fast_vertical v.seg.start hp ?_ v.transverse)
  intro b hb
  have s := (v.cone.side₂ .inner).segment le_rfl hp v.seg.start hb
  have h : b ≤ t := by simpa [Side.sign] using hb
  exact ⟨v.lag, s.flows, v.projects s (h.trans_lt ht).ne⟩

lemma crossing (ht : a ≤ t) (hx : gap (h .inner) (event t z) = 0) :
    PastRank g h t z := by
  have p := v.pass.vertical t ⟨ht, v.ride.inner.mp v.seg.symm⟩
  rw [through, legIn, v.seg.flows.flow_symm] at p
  exact p hx

end Anchor

lemma near_segment (hc : BiAttractor g h) (s : legSeg g t z a) (ht : len z.1 < 1)
    {c : ℝ} (ha : len (legIn g t z a).1 < 1) (hb : len (legIn g t z a).1 < c) :
    ∀ᶠ q in 𝓝 (t, a, z), legSeg g q.1 q.2.2 q.2.1 ∧ len (legIn g q.1 q.2.2 q.2.1).1 < c := by
  have b : ContinuousAt (fun q => len q.2.2.1) (t, a, z) :=
    continuous_len.continuousAt.comp continuousAt_snd.snd.fst
  have e := continuous_len.continuousAt.comp s.flows.reg.continuousAt.fst
  filter_upwards [s.flows.eventually, b.eventually (gt_mem_nhds ht),
    e.eventually (gt_mem_nhds ha), e.eventually (gt_mem_nhds hb)] with q f x y w
  exact ⟨seg_of_ends (hc.side₂ _) le_rfl f x.le y.le, w⟩

end Strand

open Strand Cone

-- end internal

namespace Central

variable (hz : Central g l R t z) (hc : ConeTube g h R)
include hz hc

-- begin internal

lemma nz : z.2 ≠ 0 :=
  ((hz.visit hc).crosses hc.toBiAttractor).flows.start.snd_ne

lemma anchor : ∃ a, earlier l a t ∧ Anchor g h R t z a := by
  obtain ⟨a, h, s, m⟩ := hz
  exact ⟨a, h, hc, s, m⟩

-- end internal

public lemma inside (hl : l = .past) :
    gap (h .inner) (event t z) < 0 := /-impl-/ by
  subst l
  obtain ⟨a, h, v⟩ := hz.anchor hc
  have ht : t < a := by simpa [earlier] using h
  exact region_before (l := .past) hc.toBiAttractor v.seg.start
    (le_segment (hc.side₁ _).regular ht.le v.seg) v.low

/-- Label rank at central past rays and future crossing events. -/
public lemma pastRank (he : l = .past ∨ gap (h .inner) (event t z) = 0) :
    PastRank g h t z := /-impl-/ by
  obtain ⟨a, (⟨_, ht⟩|⟨rfl, ht⟩), v⟩ := hz.anchor hc
  · exact v.past ht
  · exact v.crossing ht.le (he.resolve_left (by decide))

section

variable {u : ℝ} (hs : Segment (g .inner) t u z (tube 1))
include hs

/-- Absence of conjugacy within a central leg. -/
public lemma rank (hu : Central g l R u (flow (g .inner) 0 t u z)) (hne : t ≠ u) :
    SkyRank (fun p => (flow (g .inner) 0 t u (z.1, p)).1) z.2 := /-impl-/ by
  apply (vert_projects_iff hs.flows).mp
  obtain ⟨a, ha, v⟩ := hz.anchor hc
  by_cases hm : a ∈ uIcc t u
  · obtain ⟨b, hb, w⟩ := hu.anchor hc
    have n : b ∉ uIcc u t := by clear * - ha hb hm; grind only [earlier, mem_uIcc]
    have proj := vert_symm hs.symm.flows (w.rank hs.symm hne.symm n)
    rwa [hs.flows.flow_symm] at proj
  · exact v.rank hs hne hm

end

/-- Densities. First: near any time on an interior ray,
invertibility of the map to past label. -/
public lemma pastRank_dense (ht : len z.1 < 1) :
    ∀ᶠ u in 𝓝[≠] t, PastRank g h u (flow (g .inner) 0 t u z) := /-impl-/ by
  have ha := hc.attractor .inner
  have s := (hz.visit hc).crosses hc.toBiAttractor
  have lag := ha.isLag_fast t s.start (hz.nz hc)
  have seg : ∀ᶠ u in 𝓝 t, legSeg g t z u := by
    have hx : len (legIn g t z t).1 < 1 := by rwa [legIn, flow_self]
    have c : Tendsto (fun u => (t, u, z)) (𝓝 t) (𝓝 (t, t, z)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact (c.eventually (near_segment hc.toBiAttractor
      (s.mono left_mem_uIcc) ht hx hx)).mono fun _ h => h.1
  filter_upwards [lag.eventually_projects s.flows.start, seg.filter_mono nhdsWithin_le_nhds]
    with u hp c
  rw [ha.prop_fast c] at hp
  exact (ha.skyRank_iff_projects_fast _ c.mem c.flows.good.snd_ne).mpr hp

/-- Second: varying the phase one can avoid exceptional H crossings. -/
public lemma avoid (ht : len z.1 < 1) (B : Set (X 3)) (hb : B.Finite) :
    ∃ᶠ z' in 𝓝 z, hLabel g h t z' ∉ B := /-impl-/
  (hz.visit hc).avoid hc.toBiAttractor ht B hb

public lemma eventually (ht : len z.1 < 1) :
    ∀ᶠ p in 𝓝 (t, z), Central g l R p.1 p.2 := /-impl-/ by
  obtain ⟨a, e, v⟩ := hz.anchor hc
  have c : Tendsto (fun q => (q.1, a, q.2)) (𝓝 (t, z)) (𝓝 (t, a, z)) :=
    continuousAt_fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
  have n : ∀ᶠ u in 𝓝 t, earlier l a u := by
    rcases e with ⟨h, h'⟩|⟨h, h'⟩
    · exact (gt_mem_nhds h').mono fun _ hx => .inl ⟨h, hx⟩
    · exact (lt_mem_nhds h').mono fun _ hx => .inr ⟨h, hx⟩
  have ha := (hc.hor _).rad_lt_of_gap v.low.le
  filter_upwards [c.eventually (near_segment hc.toBiAttractor v.seg ht ha v.small),
    continuousAt_fst.eventually n] with q h w
  exact ⟨a, w, h⟩

end Central

namespace ConeTube

variable (hc : ConeTube g h R)
include hc

public lemma central_of_vertex (hl : l ≠ .outer) (hz : len z.1 < R)
    (hp : z.2 ≠ 0) : Central g l R t z := /-impl-/ by
  have r := hc.rides_here t hz.le hp
  have ht : len z.1 < 1 := r.top.start.trans_le half_mem.2
  have c : Tendsto (fun u => (t, u, z)) (𝓝 t) (𝓝 (t, t, z)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have n := c.eventually (near_segment (c := R) hc.toBiAttractor
    (r.top.seg.mono left_mem_uIcc) ht (by rwa [legIn, flow_self]) (by rwa [legIn, flow_self]))
  cases l
  · obtain ⟨a, h, m⟩ := ((frequently_gt_nhds t).and_eventually n).exists
    exact ⟨a, .inl ⟨rfl, h⟩, m⟩
  · obtain ⟨a, h, m⟩ := ((frequently_lt_nhds t).and_eventually n).exists
    exact ⟨a, .inr ⟨rfl, h⟩, m⟩
  · exact (hl rfl).elim

end ConeTube

-- begin internal

namespace Strand

/-! ## Tagging by past or crossing label -/

abbrev tag (g : Pair) (h : Side → Horizon) (t : ℝ) : Leg → Phase 3 → X 3
  | .past => pastLabel g h t
  | .future | .outer => hLabel g h t

structure Tagged (f : Phase 3 → X 3) (z : Phase 3) : Prop where
  mem : f z ∈ shell 3
  reg : CAt 1 f z
  kernel : ∀ v ∈ vertPlane, fderiv ℝ f z v = 0 → v ∈ axial z

lemma Tagged.rank {f : Phase 3 → X 3} (p : Tagged f z) : FullSky f z :=
  (slice_rank p.reg.diff1).mpr fun v h hl e => axial_zero (p.kernel v h e) hl

lemma fixRight {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : E} {b : F} {f : E × F → G} {k : ℕ∞} (h : CAt k f (a, b)) :
    CAt k (fun y => f (a, y)) b := CAt.thenPost (contDiffAt_const.prodMk contDiffAt_id) h

lemma tagged (hz : Central g l R t z) (hc : ConeTube g h R)
    (hx : gap (h .inner) (event t z) < 0) :
    Tagged (tag g h t l) z := by
  have b := hc.toBiAttractor
  have tr := hz.visit hc
  have s := tr.crosses b
  have ha := hc.attractor .inner
  obtain ⟨a, (⟨rfl, _⟩|⟨rfl, early⟩), v⟩ := hz.anchor hc
  · have p := hz.nz hc
    refine ⟨ha.label_mem _ s.start p, (ha.label_fixed_reg t s.start p).lower (by decide), ?_⟩
    intro w hw eq
    exact (ha.rank_fast _ s.start p).mp (hz.pastRank hc (.inl rfl)) ⟨eq, hw⟩
  · have ht := (hc.hor _).rad_lt_of_gap hx.le
    refine ⟨tr.hLabel_mem b, (fixRight (tr.hLabel_reg b ht)).lower (by decide), ?_⟩
    have hn : t < hTime g h t z :=
      (tr.gap_lt b (s.mono left_mem_uIcc)).mp (by rwa [flow_self])
    have rank := v.rank s hn.ne (by rw [uIcc_of_le hn.le]; exact fun h => early.not_ge h.1)
    intro w hw eq
    exact (prop_iff s.flows (lag_vert _)).mp rank w hw
      ((tr.kernel b ht ((lag_vert z).contact _ hw)).mp eq)

lemma skyTag (hc : ConeTube g h R) {e : X 4} (hx : rad e < R) (hl : l ≠ .outer) :
    BijOn (fun d => tag g h (e 0) l (Sky.phase (g .inner) e d)) (shell 3) (shell 3) := by
  have n := column hc (X.tail e) hx.le
  let s := start g (fun _ => X.tail e) (e 0)
  rw [← X.cons_tail e, X.cons_zero]
  change BijOn (fun d => tag g h (e 0) l (s d)) _ _
  have hs (d) (hd : d ∈ shell 3) : Tagged (tag g h (e 0) l) (s d) := by
    apply tagged (hc.central_of_vertex hl ?_ (n.start_nonzero (e 0) hd)) hc
    · rw [event_start]; exact hc.low (n.vertex_mem _)
    · rw [start_fst]; exact hx
  refine SkyRank.bijOn (fun d hd => (hs d hd).mem)
    (fun d hd => CAt.thenPost (fixRight n.start_one) (hs d hd).reg) ?_
  intro d hd w hw eq
  apply n.lift_kernel (u := e 0) hw
  apply (hs d hd).kernel _ rfl
  exact ((n.start_motion (e 0) d w).trans
    (Moves.of_diff (hs d hd).reg.diff1)).velocity.symm.trans eq

/-! ## Connectedness: decode the vertex from the ray and vice versa -/

abbrev disk (R : ℝ) := {x : X 3 | len x < R}
abbrev decodeAt (g : Pair) (l : Leg) (e : X 4) (y : X 3) :=
  decode g l (fun _ => y) e
abbrev rayAt (g : Pair) (l : Leg) (e : X 4) (y : X 3) :=
  ride g l (fun _ => y) (decodeAt g l e y).1 (decodeAt g l e y).2 (e 0)
abbrev centralSet (g : Pair) (l : Leg) (R : ℝ) (e : X 4) :=
  {w | Central g l R (e 0) (X.tail e, w)}

structure RemoteEye (g : Pair) (h : Side → Horizon) (R : ℝ) (l : Leg) (e : X 4) : Prop where
  cone : ConeTube g h R
  leg : l ≠ .outer
  mem : e ∈ l.region h
  far : R ≤ rad e

namespace RemoteEye
variable {e : X 4} (r : RemoteEye g h R l e) {y : X 3}
include r

lemma side : l.side = .inner := by
  cases l
  · rfl
  · rfl
  · exact (r.leg rfl).elim

lemma lens (hy : y ∈ disk R) : Lens g h R (fun _ => y) :=
  ⟨r.cone, column_line r.cone _ (le_of_lt hy) _⟩

lemma off (hy : y ∈ disk R) : l.Off (fun _ => y) e :=
  .inr (by rintro rfl; exact r.far.not_gt hy)

lemma root (hy : y ∈ disk R) : Cone.root g l (fun _ => y) e (decodeAt g l e y) :=
  (r.lens hy).charts.shot r.mem

lemma cv {x : ℋ (X 3)} (hx : Cv x y) (hy : y ∈ disk R) (hx' : Ev (x ∈ disk R)) :
    Cv (rayAt g l e x) (rayAt g l e y) := by
  let q : ℋ Emission := decodeAt g l e x
  have s : Ev (Cone.root g l (fun _ => x) e q) := hx'.mono fun h => r.root h
  have n := r.lens hy
  obtain ⟨p, hp⟩ := n.emission_limit (hx'.mono fun h => r.lens h) (cvK e) (region_safe r.mem) s
  obtain ⟨settled, rc⟩ := n.shot_limit (cvK e) hp hx s
  unfold rayAt decodeAt
  rw [n.charts.decode_eq r.mem (r.off hy) settled]
  exact rc

lemma central (hy : y ∈ disk R) : Central g l R (e 0) (rayAt g l e y) := by
  have s := r.root hy
  have tg := (r.lens hy).target s
  have away := shot_away s (r.off hy)
  have ne := away.resolve_left r.leg
  have seg := tg.inside_segment r.side
  rw [rayAt, ride, r.side]
  refine ⟨_, ?_, seg.symm, ?_⟩
  · cases l
    · exact .inl ⟨rfl, lt_of_le_of_ne tg.time ne⟩
    · exact .inr ⟨rfl, lt_of_le_of_ne tg.time.1 ne.symm⟩
    · exact (r.leg rfl).elim
  · rw [through, seg.flows.flow_symm, start_fst]
    exact hy

omit r in
lemma central_scale (s : Central g l R t z) {c : ℝ} (hc : 0 < c) :
    Central g l R t (dil c z) := by
  obtain ⟨a, h, v, x⟩ := s
  exact ⟨a, h, v.to_dil hc, by rw [v.flows.flow_dil hc]; exact x⟩

lemma in_center (hy : y ∈ disk R) {c : ℝ} (hc : 0 < c) :
    c • (rayAt g l e y).2 ∈ centralSet g l R e := by
  have eq : X.tail e = (rayAt g l e y).1 :=
    ((X.tail_cons (e 0) _).symm.trans (congrArg X.tail (r.root hy).2.2)).symm
  change Central _ _ _ _ _
  rw [eq]
  exact central_scale (r.central hy) hc

lemma hit {w : X 3} (hw : w ∈ centralSet g l R e) :
    ∃ y ∈ disk R, ∃ c > (0:ℝ), c • (rayAt g l e y).2 = w := by
  obtain ⟨a, ha, s, m⟩ := hw
  let z := legIn g (e 0) (X.tail e, w) a
  let y := z.1
  obtain ⟨c, hc, d, p, eq⟩ := target_segment (l := l) r.cone (le_of_lt m) s.symm
    (ha.imp (And.imp_right le_of_lt) (And.imp_right le_of_lt))
  rw [s.flows.flow_symm] at eq
  change ride g l (fun _ => y) a d (e 0) = (X.tail e, c • w) at eq
  have dec : decodeAt g l e y = (a, d) := by
    refine p.charts.decode_eq r.mem (r.off m) ⟨p.unit, p.time, ?_⟩
    change Cone.hit g l (fun _ => y) a d (e 0) = _
    rw [Cone.hit, eq]
    simp [event]
  refine ⟨y, m, _, inv_pos.mpr hc, ?_⟩
  rw [rayAt, dec, eq]
  exact inv_smul_smul₀ hc.ne' _

lemma connected (hR : 0 < R) : IsConnected (centralSet g l R e) := by
  let F (q : X 3 × ℝ) := q.2 • (rayAt g l e q.1).2
  have eq : centralSet g l R e = F '' (disk R ×ˢ Ioi 0) := by
    ext w
    constructor
    · intro h
      obtain ⟨y, m, c, hc, eq⟩ := r.hit h
      exact ⟨(y, c), ⟨m, hc⟩, eq⟩
    · rintro ⟨_, ⟨h, k⟩, rfl⟩
      exact r.in_center h k
  rw [eq]
  have c : Convex ℝ (disk R) := by rw [disk, ← ball_interior]; exact (ball_convex R).interior
  refine ((c.isConnected ⟨0, by simpa [disk]⟩).prod isConnected_Ioi).image _ ?_
  intro p hp
  apply tendsto_of_follows
  intro q h
  have z := h.mono_right nhdsWithin_le_nhds
  exact z.snd_nhds.smul (r.cv z.fst_nhds hp.1 ((h.ev self_mem_nhdsWithin).mono fun h => h.1)).snd_nhds

end RemoteEye

end Strand

-- end internal

public lemma Central.hLabel_rank (hz : Central g l R t z) (hc : ConeTube g h R)
    (hl : l = .future) (ht : gap (h .inner) (event t z) < 0) :
    SkyRank (fun p => hLabel g h t (z.1, p)) z.2 := /-impl-/ by
  subst l
  exact (tagged hz hc ht).rank

namespace ConeTube

variable (hc : ConeTube g h R)
include hc

public theorem connected (hR : 0 < R) (hl : l ≠ .outer) (x : X 3)
    (hx : X.cons t x ∈ l.region h) :
    IsConnected {p | Central g l R t (x, p)} := /-impl-/ by
  by_cases hm : len x < R
  · have eq : {w | Central g l R t (x, w)} = {0}ᶜ := by
      ext w
      exact ⟨fun h => Central.nz h hc, fun h => hc.central_of_vertex hl hm h⟩
    rw [eq]
    exact isConnected_compl_singleton_of_one_lt_rank (Cone.dimX (by decide)) _
  have r := RemoteEye.mk hc hl hx (by rw [rad_cons]; exact not_lt.mp hm)
  simpa only [centralSet, X.cons_zero, X.tail_cons] using r.connected hR

end ConeTube

-- begin internal

namespace Strand
open scoped Est

/-! ## Removability: bridge the holes (locally, products with punctured disks) -/

lemma bridge {B : Set (X 3)} {p : X 3} {F : X 3 → ℝ × X 2} (c : CAt 1 F p)
    (loc : ∀ᶠ y in 𝓝 p, y ∈ B ↔ (F y).2 ≠ (F p).2)
    (ker : ∀ v, fderiv ℝ F p v = 0 → v = 0) :
    p ∈ closure B ∧ ∃ K ⊆ B, IsPreconnected K ∧ ∀ᶠ y in 𝓝 p, y ∈ B → y ∈ K := by
  obtain ⟨G, i⟩ := inverseAt c le_rfl (by simp [X]) ker
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp
    (i.right.and ((i.tendsto.eventually loc).and (i.reg.eventually (by simp))))
  let D := Metric.ball (F p).1 r ×ˢ (Metric.ball (F p).2 r \ {(F p).2})
  have sub : D ⊆ Metric.ball (F p) r := by
    intro _ m
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨m.1, m.2.1⟩
  have s : G '' D ⊆ B := by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨eq, h, -⟩ := h _ (sub m)
    exact h.mpr (by rw [eq]; exact m.2.2)
  refine ⟨closure_mono s ?_, _, s, ?_, ?_⟩
  · have m : F p ∈ closure D := by
      unfold D
      rw [closure_prod_eq]
      refine ⟨subset_closure (Metric.mem_ball_self hr), ?_⟩
      rw [mem_closure_iff_nhdsWithin_neBot, sdiff_eq, nhdsWithin_inter_of_mem
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr))]
      infer_instance
    have := mem_closure_image i.reg.continuousAt m
    rwa [i.value] at this
  · exact ((convex_ball _ _).isPreconnected.prod (Cone.punctured (by decide) _ hr).isPreconnected).image _
      (fun _ m => (h _ (sub m)).2.2.continuousAt.continuousWithinAt)
  · have q := prod_mem_nhds (Metric.ball_mem_nhds (F p).1 hr) (Metric.ball_mem_nhds (F p).2 hr)
    filter_upwards [loc, i.left, c.continuousAt q] with y loc h m hyp
    exact ⟨_, ⟨m.1, m.2, loc.mp hyp⟩, h⟩

lemma remove_tags {A B : Set (X 3)} (ca : IsConnected A) (ua : IsOpen A) (hb : B.Finite)
    (f : X 3 → X 3) (data : ∀ p ∈ A, f p ∈ shell 3 ∧ CAt 1 f p ∧ SkyRank f p) :
    IsConnected {p | p ∈ A ∧ f p ∉ B} := by
  apply Cone.bridge_connect ca (fun _ h => h.1)
  rintro p ⟨m, n⟩
  have bad : f p ∈ B := by_contra fun hn => n ⟨m, hn⟩
  obtain ⟨mem, cr, rank⟩ := data p m
  let b := stereoBest (f p)
  let G := stereo b ∘ f
  let F (y : X 3) := (p ⬝ᵥ y, G y)
  have dom : f p ∈ stereoDom b := stereoBest_mem mem
  have reg : CAt 1 G p := CAt.thenPost cr (contDiffAt_stereo dom)
  have cf : CAt 1 F p := by unfold F; est
  have near : ∀ᶠ y in 𝓝 p, unstereo b (G y) = f y := by
    filter_upwards [ua.mem_nhds m, cr.continuousAt.eventually (eventually_ne_nhds dom.2)]
      with y ym hn using unstereo_stereo ⟨(data y ym).1, hn⟩
  refine bridge cf ?_ ?_
  · have high : ∀ᶠ x in 𝓝 (f p), x ∉ B \ {f p} :=
      hb.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [near, cr.continuousAt.eventually high, ua.mem_nhds m] with y eq h ym
    change y ∈ A ∧ f y ∉ B ↔ G y ≠ G p
    constructor
    · rintro ⟨-, n⟩ he
      exact n (by rw [← eq, he, near.self_of_nhds]; exact bad)
    · exact fun n => ⟨ym, fun k => h ⟨k, fun e => n (congrArg (stereo b) e)⟩⟩
  · intro v hv
    have g := Moves.of_diff (v := v) reg.diff1
    have d := (Moves.const p v p).dot (Moves.id p v)
    have eq := (d.pair g).velocity.symm.trans hv
    rw [Prod.mk_eq_zero, zero_dotProduct, add_zero] at eq
    apply rank v eq.1
    rw [eq.2] at g
    exact ((g.trans (Moves.zero (differentiable_unstereo b _))).congr (EventuallyEq.symm near)).velocity

lemma safe_connected {x : X 3} (hc : ConeTube g h R) (hR : 0 < R) (hl : l ≠ .outer)
    (hx : gap (h .inner) (X.cons t x) < 0) {B : Set (X 3)} (hb : B.Finite) :
    IsConnected {w | Central g l R t (x, w) ∧ tag g h t l (x, w) ∉ B} := by
  have low := (hc.hor _).rad_lt_of_gap hx.le
  have m : X.cons t x ∈ l.region h := by
    cases l
    · exact hx
    · exact low.le
    · exact (hl rfl).elim
  apply remove_tags (hc.connected hR hl x m) _ hb (fun w => tag g h t l (x, w))
  · intro w h
    have d := tagged h hc hx
    exact ⟨d.mem, fixRight d.reg, d.rank⟩
  · refine isOpen_iff_mem_nhds.mpr (fun w hw => ?_)
    have c : ContinuousAt (fun p => (t, x, p)) w :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact c (Central.eventually hw hc (by rwa [rad_cons] at low))

end Strand

-- end internal

namespace ConeTube

variable (hc : ConeTube g h R)
include hc

public theorem connected_past (hR : 0 < R) (x : X 3)
    (hx : gap (h .inner) (X.cons t x) < 0)
    (B : Set (X 3)) (hb : B.Finite) :
    IsConnected {p | Central g .past R t (x, p) ∧ pastLabel g h t (x, p) ∉ B} := /-impl-/
  Strand.safe_connected (l := .past) hc hR (by decide) hx hb

public theorem connected_future (hR : 0 < R) (x : X 3)
    (hx : gap (h .inner) (X.cons t x) < 0)
    (B : Set (X 3)) (hb : B.Finite) :
    IsConnected {p | Central g .future R t (x, p) ∧ hLabel g h t (x, p) ∉ B} := /-impl-/
  Strand.safe_connected (l := .future) hc hR (by decide) hx hb

section Vertex
variable {x : X 4} (hx : rad x < R)
include hx

public theorem bijOn_pastLabel :
    BijOn (fun d => pastLabel g h (x 0) (Sky.phase (g .inner) x d)) (shell 3) (shell 3) := /-impl-/
  Strand.skyTag (l := .past) hc hx (by decide)

public theorem bijOn_hLabel :
    BijOn (fun d => hLabel g h (x 0) (Sky.phase (g .inner) x d)) (shell 3) (shell 3) := /-impl-/
  Strand.skyTag (l := .future) hc hx (by decide)

end Vertex

end ConeTube

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
