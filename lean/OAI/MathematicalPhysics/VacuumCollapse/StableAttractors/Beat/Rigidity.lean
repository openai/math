module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Answer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRank

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessAction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.TransWave.MicroClassicalPropagate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Adjoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Listening
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelDark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCentralAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
-- end internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Beat rigidity at persistence ([V] J)

Theorems: `Beat.forward_rigidity`, `Beat.adjoint_rigidity`
(at the end). This is the application of the resonance analysis:

Connect the Band fibers.
Recover local linearity on Band fibers in the closed inside (weak
on horizon), from richness and the four-string beat analysis. Glue by
uniqueness. The residual conformal factor solves a Hessian equation,
so is regular by classical microlocal ellipticity. Conclude rigidity
using the witness on the inside and, on the adjoint side, also
vanishing in the exterior.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Set ER Kernel

-- begin internal

namespace Concert
open scoped Accelerate FastAdditive
open Ray
open Veil (Pt)

variable {c : Source.Config} {s : Station c} {m : Mode} {R : ℝ} {z w : Z} {x : Pt}

open Cyl

def leg : Mode → Leg
  | .forward => .past
  | .adjoint => .future

abbrev Core (s : Station c) (R : ℝ) (m : Mode) (z : Z) :=
  Central s.G (leg m) R z.time (s.euler z.time z.phase)

abbrev Rank (s : Station c) (z : Z) :=
  PastRank s.G s.H z.time (s.euler z.time z.phase)

/-- Directions we test for resonance. -/
structure Eligible (s : Station c) (R : ℝ) (m : Mode) (z : Z) : Prop where
  band : Band s R m z
  gap : s.airGap z.1 ≤ 0
  dry : Dry s z
  rank : Rank s z

/-! ## Transfer central directions -/

lemma rad_event (t : ℝ) (p : Phase 3) : rad (event t p) = len p.1 := by simp [rad, event]

lemma orient {u t : ℝ} :
    ((leg m = .past ∧ t < u) ∨ (leg m = .future ∧ u < t)) ↔ m.before t u := by
  cases m <;> simp [leg, Mode.before]

section Transfer
variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma lobby_euler (t : ℝ) (p : Phase 3) :
    len (s.euler t p).1 < R ↔ rad (event t p) < R := by
  rw [← rad_event t]
  constructor
  · intro h
    have he := congrArg (s.align t) (hl.euler_eq hs h.le)
    rw [hs.align_euler, hs.align_euler] at he
    rwa [he] at h
  · intro h
    rwa [hl.euler_eq hs h.le]

lemma core (h : Band s R m z) : Core s R m z := by
  obtain ⟨T, p⟩ := h.exists_pass
  have q := (p.can.subset clear_tube).seg
  refine ⟨T, orient.mpr p.1, hs.euler_segment.mpr q, ?_⟩
  rw [hs.euler_flow q, lobby_euler hs hl]
  exact p.launch.rad

lemma past (h : Band s R .forward z) : Rank s z :=
  (core hs hl h).pastRank hl.cone (Or.inl rfl)

lemma nonconj (hz : Band s R m z) (hw : Band s R m w)
    (g : z.Joins s.glass s.clear w) (hne : z.time ≠ w.time) :
    SkyRank (fun p => (flow s.glass 0 z.time w.time (z.phase.1, p)).1) z.2 := by
  have q := (g.can.subset clear_tube).seg
  apply (hs.euler_rank q).mp
  apply (core hs hl hz).rank hl.cone (hs.euler_segment.mpr q) _ hne
  rw [hs.euler_flow q, g.flow_eq]
  exact core hs hl hw

lemma eligible_edge (h : Band s R .adjoint z) (he : s.airGap z.1 = 0) :
    Eligible s R .adjoint z := by
  refine ⟨h, he.le, h.2, (core hs hl h).pastRank hl.cone (.inr ?_)⟩
  rw [hs.event_euler, Z.event_phase]; exact he

lemma clear_join (h : Launch R z) (g : z.Joins s.glass (tube 1) w)
    (hw : w.1 ∈ s.clear) (he : s.airGap w.1 ≤ 0) : z.Joins s.glass s.clear w := by
  have f := h.flying hs hl
  refine ⟨?_, g.lands⟩
  rcases he.lt_or_eq with e | e
  · exact f.can_lt hs ((f.lt hs g).mp e)
  · rw [(f.eq hs g).mp e]
    exact f.through hs (f.dry_of_clear_horizon hs g hw e)

lemma pass (hz : z.1 ∈ s.clear) (he : s.airGap z.1 ≤ 0) (h : Core s R m z) :
    ∃ T, Pass s R m z T := by
  obtain ⟨T, ho, q, hr⟩ := h
  have k : z.can s.glass (tube 1) T := hs.euler_segment.mp q
  rw [hs.euler_flow k, lobby_euler hs hl] at hr
  change rad (z.atTime s.glass T).1 < R at hr
  refine ⟨T, orient.mp ho, ?_, hr⟩
  have g := k.joins.symm
  have a := (clear_join hs hl ⟨hr, g.can.ne⟩ g hz he).symm.can
  rw [Z.time_atTime] at a
  exact a

lemma band_forward (hi : s.airGap z.1 < 0) :
    Band s R .forward z ↔ Core s R .forward z ∧ Fair s z := by
  constructor
  · exact fun h => ⟨core hs hl h, ForwardSky.fair h hs hl⟩
  · rintro ⟨c, f⟩
    obtain ⟨_, p⟩ := pass hs hl (hs.clear_inside hi) hi.le c
    exact p.forward hs hl f

lemma band_adjoint (hi : s.airGap z.1 < 0) :
    Band s R .adjoint z ↔ Core s R .adjoint z ∧ Dry s z :=
  ⟨fun h => ⟨core hs hl h, h.2⟩,
   fun h => ⟨pass hs hl (hs.clear_inside hi) hi.le h.1, h.2⟩⟩

lemma band_edge (hz : z.1 ∈ s.clear) (he : s.airGap z.1 = 0) :
    Band s R .adjoint z ↔ Core s R .adjoint z := by
  refine ⟨core hs hl, fun h => ?_⟩
  obtain ⟨T, p⟩ := pass hs hl hz he.le h
  refine ⟨⟨_, p⟩, ?_⟩
  rw [Dry, p.cross_eq hs hl]
  exact (p.launch.flying hs hl).dry_of_clear_horizon hs
    (p.can.joins.symm.subset clear_tube) hz he

/-! ### Band fibers -/

omit hl in
lemma euler_pos (x : Pt) (p : X 3) :
    (s.euler (x 0) (X.tail x, p)).1 = X.tail (s.orbit.phi x) := by
  simpa [event] using congrArg X.tail (hs.event_euler (x 0) (X.tail x, p))

omit hl in
lemma euler_event (x : Pt) :
    X.cons (x 0) (X.tail (s.orbit.phi x)) = s.orbit.phi x := by
  simpa [event, euler_pos hs] using hs.event_euler (x 0) (X.tail x, 0)

omit hl in
lemma align_pos (x : Pt) (p : X 3) :
    (s.align (x 0) (X.tail (s.orbit.phi x), p)).1 = X.tail x := by
  let w := s.euler (x 0) (X.tail x, 0)
  rw [← euler_pos hs x 0]
  have h := hs.event_align (x 0) (w.1, p)
  rw [show event _ (w.1, p) = event _ w from rfl, ← hs.event_align, hs.align_euler] at h
  simpa [event] using congrArg X.tail h

omit hl in
lemma fiber (A : Phase 3 → Prop) (F : X 3 → Prop)
    (he : ∀ p, F p ↔ A (s.euler (x 0) (X.tail x, p)))
    (ha : IsConnected {q | A (X.tail (s.orbit.phi x), q)}) :
    IsConnected {p | F p} := by
  let a (q : X 3) := (X.tail (s.orbit.phi x), q)
  let f q := (s.align (x 0) (a q)).2
  have eq : {p | F p} = f '' {q | A (a q)} := by
    ext p
    rw [mem_ofPred, he]
    constructor
    · intro h
      let w := s.euler (x 0) (X.tail x, p)
      have e : a w.2 = w := Prod.ext (euler_pos hs x p).symm rfl
      exact ⟨w.2, by rw [mem_ofPred, e]; exact h, by unfold f; rw [e, hs.align_euler]⟩
    · rintro ⟨q, h, rfl⟩
      rw [show (X.tail x, f q) = _ from Prod.ext (align_pos hs x q).symm rfl, hs.euler_align]
      exact h
  rw [eq]
  refine ha.image f fun q _ => ContinuousAt.continuousWithinAt ?_
  exact ((hs.align_reg _ _).continuousAt.comp_of_eq
    (show ContinuousAt (fun r => (x 0, a r)) q by unfold a; fun_prop) rfl).snd

lemma connected (hi : s.airGap x < 0) :
    IsConnected {p | Band s R m (x, p)} := by
  have h : gap (s.H .inner) (X.cons (x 0) (X.tail (s.orbit.phi x))) < 0 := by
    rw [euler_event hs]; exact hi
  cases m
  · let A := fun z => Central s.G .past R (x 0) z ∧ pastLabel s.G s.H (x 0) z ∉ s.poles
    exact fiber hs A _ (fun _ => band_forward hs hl hi)
      (hl.cone.connected_past hl.pos _ h _ hs.poles_finite)
  · let A := fun z => Central s.G .future R (x 0) z ∧
      hLabel s.G s.H (x 0) z ∉ ({s.mark.orbit.ang 0} : Set _)
    exact fiber hs A _ (fun _ => band_adjoint hs hl hi)
      (hl.cone.connected_future hl.pos _ h _ (finite_singleton _))

lemma connected_edge (hx : x ∈ s.clear) (he : s.airGap x = 0) :
    IsConnected {p | Band s R .adjoint (x, p)} := by
  refine fiber hs (Central s.G .future R (x 0)) _ (fun _ => band_edge hs hl hx he)
    (hl.cone.connected hl.pos (by decide) _ ?_)
  have h := (hs.euler_tube (t := x 0) (z := (X.tail x, 0))).mpr
    (by simpa [event] using clear_tube hx)
  simpa [event, euler_pos hs, Leg.region] using h

omit hl in
lemma len_lt (h : s.airGap z.1 ≤ 0) : len z.phase.1 < 1 := by
  have e := hs.airGap_tube h
  rw [tube_interior] at e
  exact e

omit hl in
lemma euler_len_lt (h : s.airGap z.1 ≤ 0) : len (s.euler z.time z.phase).1 < 1 := by
  rw [← rad_event z.time, hs.event_euler, Z.event_phase]
  exact (sub_nonpos.mp h).trans_lt ((hs.horTwo.range _ (mem_univ _)).2.trans (by norm_num))

lemma dry_dense (hi : s.airGap z.1 < 0) (hc : Core s R m z) : ∃ᶠ w in 𝓝 z, Dry s w := by
  let f q := Z.ofPhase z.time (s.align z.time q)
  let p := s.euler z.time z.phase
  have ef : f p = z := by simp [f, p, hs.align_euler]
  have hf : Tendsto f (𝓝 p) (𝓝 z) := by
    conv_rhs => rw [← ef]
    have g : ContinuousAt (fun q => (z.time, q)) p := continuousAt_const.prodMk continuousAt_id
    have a := (hs.align_reg _ _).continuousAt.comp_of_eq g rfl
    exact (Z.reg_out 0).continuousAt.comp_of_eq (continuousAt_const.prodMk a) rfl
  have near := hc.avoid hl.cone (euler_len_lt hs hi.le) _ (finite_singleton (s.mark.orbit.ang 0))
  apply hf.frequently
  refine near.mono fun q hq => ?_
  simp only [Dry, Z.cross, f, Z.time_ofPhase, Z.phase_ofPhase, Station.airCross, hs.euler_align]
  exact hq

lemma rank_dense (hi : s.airGap z.1 < 0) (h : Band s R m z) :
    ∃ᶠ w in 𝓝 z, Rank s w := by
  obtain ⟨T, p⟩ := h.exists_pass
  have q := p.can.mono left_mem_uIcc
  intro g
  have e := q.cont_t.tendsto
  rw [Z.atTime_time] at e
  obtain ⟨u, hr, cu, bad⟩ := (((core hs hl h).pastRank_dense hl.cone (euler_len_lt hs hi.le)).and
    (mem_nhdsWithin_of_mem_nhds ((q.near_t open_clear).and (e.eventually g)))).exists
  apply bad
  rw [hs.euler_flow (cu.subset clear_tube)] at hr
  simpa [Rank] using hr

lemma eligible_dense (hi : s.airGap z.1 < 0) (h : Band s R m z) :
    ∃ᶠ w in 𝓝 z, Eligible s R m w := by
  have e := (h.near hs hl).and
    ((continuousAt_fst (p := z)).eventually (hs.airGap_open.mem_nhds hi))
  cases m
  · apply ((dry_dense hs hl hi (core hs hl h)).and_eventually e).mono
    rintro _ ⟨d, b, i⟩
    exact ⟨b, le_of_lt i, d, past hs hl b⟩
  · apply ((rank_dense hs hl hi h).and_eventually e).mono
    rintro _ ⟨r, b, i⟩
    exact ⟨b, le_of_lt i, b.2, r⟩

end Transfer

/-! ## Decoded ports

The decoded phase is unique as a germ. A nearby event can be reached
with a nearby port, with the *same* decoded phase.
-/

open Veil

abbrev emit (b : Beam) (x : Pt) := Port.onAxis b.a (b.dec x)

def Decoded (G : Pt → Mat 4) (p : Port) (x : Pt) (φ : ScalF) :=
  ∃ b : Beam, ∃ D w, b.Good G D w ∧ x ∈ interior (b.punct G w) ∧ emit b x = p ∧ b.phase = φ

namespace Decoded

variable {G : Pt → Mat 4} {p : Port} {φ φ' : ScalF} (h : Decoded G p x φ)
include h

lemma recenter : ∃ f, Tendsto f (𝓝 x) (𝓝 p) ∧ ∀ᶠ y in 𝓝 x, Decoded G (f y) y φ := by
  obtain ⟨b, D, w, g, hx, rfl, rfl⟩ := h
  refine ⟨emit b, ?_, Eventually.mono (isOpen_interior.mem_nhds hx)
    fun _ a => ⟨_, _, _, g, a, rfl, rfl⟩⟩
  have e := interior_subset hx
  have t := (g.dec_reg e).continuousAt
  have u : ContinuousAt (fun y => b.dec y 0) x := continuousAt_pi.mp t _
  have a := (g.launch (g.mem e)).pos_reg.continuousAt.comp_of_eq u rfl
  have d : ContinuousAt (fun y => X.tail (b.dec y)) x := by
    rw [continuousAt_pi]
    exact fun i => continuousAt_pi.mp t i.succ
  exact a.prodMk d

lemma shell : p.2 ∈ StableAttractors.shell 3 := by
  obtain ⟨_, _, _, g, hx, rfl, -⟩ := h
  exact (g.mem (interior_subset hx)).1

lemma hit : ((Z.ofPort G p).atTime G (x 0)).1 = x := by
  obtain ⟨_, _, _, g, hx, rfl, -⟩ := h
  exact g.fire_dec (interior_subset hx)

lemma reg : CAt ⊤ φ x := by
  obtain ⟨_, _, _, g, hx, -, rfl⟩ := h
  exact g.phase_reg (interior_subset hx)

lemma grad : grad4 φ x = -((Z.ofPort G p).atTime G (x 0)).q G := by
  obtain ⟨_, _, _, g, hx, rfl, rfl⟩ := h
  exact (dec_grad (g.dec_reg (interior_subset hx))).trans (g.jac_dec (interior_subset hx))

lemma ray : backRay φ x = (Z.ofPort G p).atTime G (x 0) :=
  Prod.ext h.hit.symm (by simp [backRay, h.grad, Z.q, cov])

lemma eik : Eik G φ x := by
  obtain ⟨_, _, g⟩ := h.recenter
  exact g.mono fun _ a => ⟨a.reg, by rw [a.ray]; exact a.grad⟩

lemma germ (h' : Decoded G p x φ') : φ =ᶠ[𝓝 x] φ' := by
  obtain ⟨b, _, _, g, hx, rfl, rfl⟩ := h
  obtain ⟨b', _, _, g', hx', he, rfl⟩ := h'
  have y := interior_subset hx
  have y' := interior_subset hx'
  have d := g.decodes _ (g.mem y) _ y.1 (g.ne y)
  have d' := g'.decodes _ (g'.mem y') _ y'.1 (g'.ne y')
  have l := g'.launch (g'.mem y')
  have e : b'.dec x = b.dec x := by
    simpa [emit, Port.time, Port.onAxis, Axis.pos] using
      congrArg (fun p : Port => X.cons p.time p.2) he
  have a := congrArg Prod.fst he.symm
  change b.a.pos _ = b'.a.pos (b'.dec x 0) at a
  rw [e] at d' a l
  have f := d.germ_axis (g.mem y).1 d' a (g.launch (g.mem y)) l
  rw [g.fire_dec y] at f
  exact f.mono fun _ h => congrFun h 0

end Decoded

variable {r : Trip} {i : Bool} {Φ : Bool → ScalF} {t : ℝ}

lemma decoded (hr : r.Valid s R m) (h : r.Matched s Φ) (ht : t ∈ uIcc r.time r.T) :
    Decoded s.glass (r.p i) (r.probe s i t).1 (Φ i) := by
  obtain ⟨b, D, w, hw, g, e, ha, hd, ep⟩ := h i
  have u : t < b.hi := ht.2.trans_lt (max_lt ha hd)
  have n : t ≠ (r.p i).time := by
    cases m
    · exact (ht.2.trans_lt (max_lt hr.before_vertex (hr.probes i).time)).ne
    · exact ((lt_min hr.before_vertex (hr.probes i).time).trans_le ht.1).ne'
  rw [← e] at n
  change t ≠ b.o 0 at n
  rw [Trip.probe, ← e]
  change Decoded _ _ (b.a.fire _ b.o t) _
  refine ⟨_, _, _, g, g.punct_interior hw
    (Beam.fire_punct (g.center.center le_rfl) u.le n) ?_, ?_, ep⟩
  · rwa [Axis.fire_time]
  · rw [emit, g.dec_fire (g.center.center hw.le) u.le n]

lemma eik (r : Trip) (hr : r.Valid s R m) (Φ : Bool → ScalF) (h : r.Matched s Φ)
    (i : Bool) (t : ℝ) (ht : t ∈ uIcc r.time r.T) :
    Eik s.glass (Φ i) (r.probe s i t).1 ∧ backRay (Φ i) (r.probe s i t).1 = r.probe s i t := by
  have d := decoded (i := i) hr h ht
  refine ⟨d.eik, ?_⟩
  rw [d.ray, show (r.probe s i t).1 0 = t from Trip.time_probe]
  rfl

lemma decoded_hit (hr : r.Valid s R m) (h : r.Matched s Φ) (i : Bool) :
    Decoded s.glass (r.p i) r.event (Φ i) :=
  (hr.probes i).meets ▸ decoded hr h left_mem_uIcc

lemma stay_apart {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f g : α → β} {a b : β} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : a ≠ b) : ∀ᶠ i in l, f i ≠ g i :=
  (hf.prodMk_nhds hg).eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)

lemma before_open {T : ℝ} (h : m.before T t) : ∀ᶠ u in 𝓝 t, m.before T u := by
  cases m
  · exact lt_mem_nhds h
  · exact gt_mem_nhds h

section Recenter

variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma label_port (h : Pass s R m r.z r.T) :
    r.z.label s = s.past (r.port s) :=
  (h.label_eq hs).trans (h.launch.label_sky hs hl)

variable (h : r.Valid s R m)
include h

lemma past_limit (i : Bool) {p : Z → Port} (hp : Tendsto p (𝓝 r.z) (𝓝 (r.p i))) :
    Tendsto (fun z => s.past (p z)) (𝓝 r.z) (𝓝 (s.past (r.p i))) := by
  have a := (h.probes i).inlet
  exact (hl.past_reg hs a.rad.le a.ne).continuousAt.tendsto.comp hp

lemma probe_near {p : Z → Bool → Port} (hp : Tendsto (fun z => p z i) (𝓝 r.z) (𝓝 (r.p i)))
    (hd : ∀ᶠ z in 𝓝 r.z, Decoded s.glass (p z i) z.1 (Φ i)) :
    ∀ᶠ z in 𝓝 r.z, (Trip.mk z r.T (p z)).ProbeOK s R m i := by
  have a := h.probes i
  have v := a.inlet
  have u := hp.eventually (hl.inlet_near hs v)
  have d := ((hl.cross_reg hs v.rad.le v.ne).continuousAt.tendsto.comp hp).eventually_ne a.miss
  have k : (r.vertex s i).can s.glass s.clear r.time := a.segment
  have q := (Z.ofPort_reg (p := r.p i) (clear_temporal k.start)).continuousAt.tendsto.comp hp
  have b := (Z.cont_time.tendsto.comp q).eventually (before_open a.time)
  have n := (q.prodMk_nhds Z.cont_time).eventually (k.near open_clear)
  have l := k.mono (u := r.T) (by rw [uIcc_comm]; exact h.interval right_mem_uIcc)
  have f : Launch R ((r.vertex s i).atTime s.glass r.T) := ⟨a.lobby, l.joins.symm.can.ne⟩
  have g := (l.cont_z.tendsto.comp q).eventually f.near
  have e := stay_apart (past_limit hs hl h i hp) (h.pass.label_reg hs)
    (by rw [label_port hs hl h.pass]; exact a.apart)
  filter_upwards [hd, u, d, b, n, g, e, h.pass.near] with z hz hu hm hb hn hg he hj
  refine ⟨hz.shell, hu, hm, hb, hn, hz.hit, hg.rad, ?_⟩
  rw [← label_port hs hl (h := hj)]
  exact he

/-- Keep phase germs fixed while moving the trip. -/
lemma pluck (hd : ∀ i, Decoded s.glass (r.p i) r.event (Φ i)) :
    ∀ᶠ z in 𝓝 r.z, hgap s z.1 ≤ 0 → ∃ q : Trip,
      q.Valid s R m ∧ q.z = z ∧
      (∀ i, q.k s i = grad4 (Φ i) z.1) ∧
      (∀ φ, q.Matched s φ → ∀ i, Φ i =ᶠ[𝓝 z.1] φ i) := by
  choose f t d using fun i => (hd i).recenter
  let p (z : Z) i := f i z.1
  have hp (i) : Tendsto (fun z => p z i) (𝓝 r.z) (𝓝 (r.p i)) :=
    (t i).comp continuousAt_fst
  have g (i) : ∀ᶠ z in 𝓝 r.z, Decoded s.glass (p z i) z.1 (Φ i) :=
    continuousAt_fst.eventually (d i)
  have a := h.pass
  have b : ∀ᶠ z in 𝓝 r.z, m = .forward → Fair s z := by
    by_cases e : m = .forward
    · exact (a.fair_near hs ((a.fair_iff hs hl).mpr (h.inlet e))).mono fun _ y _ => y
    · simp [e]
  have u := a.dry_near hs hl ((a.dry_iff hs hl).mpr h.miss)
  have j (i) := past_limit hs hl h i (hp i)
  filter_upwards [a.near, b, u, eventually_all.mpr g,
    eventually_all.mpr fun i => probe_near hs hl h (p := p) (hp i) (g i),
    stay_apart (j _) (j _) h.distinct] with z hz bf dry dec probes sep gap
  let q := Trip.mk z r.T (p z)
  have v : q.Valid s R m := ⟨gap, hz, fun e => (hz.fair_iff hs hl).mp (bf e),
    (hz.dry_iff hs hl).mp dry, probes, sep⟩
  refine ⟨q, v, rfl, fun i => (probes i).k.trans (dec i).grad.symm,
    fun _ h i => (dec i).germ (decoded_hit v h i)⟩

lemma note {φ : ScalF} (d : Decoded s.glass (r.p i) r.event φ) :
    (r.p i).q s.glass r.time = grad4 φ r.event ∧
    Band s R m (backRay φ r.event) ∧
    (s.glass r.event).inv.bil (grad4 φ r.event) (r.z.q s.glass) ≠ 0 := by
  have y := h.probes i
  have a := h.probe_leg hs hl covers_clear (i := i) left_mem_uIcc
  rw [d.ray]
  refine ⟨y.k.trans d.grad.symm, a.band, ?_⟩
  have g := a.joins.subset (inter_subset_right.trans clear_tube)
  have l := (y.start hs hl).toLaunch
  have e : (r.vertex s i).sky s.glass = r.p i := Z.sky_ofPort (l.temporal hs hl)
  have b := ray_oblique hs g.symm.can.ne h.pass.can.ne y.meets rfl h.pass.can.start
    (by rw [g.label_eq hs, l.label_sky hs hl, e, label_port hs hl h.pass]; exact y.apart)
  have N (A : Mat 4) (x y : Pt) : A.bil (-x) y = -A.bil x y := by simp [Mat.bil]
  rw [d.grad, N]
  exact neg_ne_zero.mpr b

end Recenter

variable {T : ℝ} {P : Fin 4 → Port} {u : Dark}

def pick (j : Fin 3) : Bool → Fin 4
  | false => 0
  | true => j.succ

lemma pick_surj (i : Fin 4) : ∃ j b, pick j b = i := by
  cases i using Fin.cases
  · exact ⟨0, false, rfl⟩
  · exact ⟨_, true, rfl⟩

def duo (z : Z) (T : ℝ) (P : Fin 4 → Port) (j : Fin 3) : Trip :=
  ⟨z, T, fun b => P (pick j b)⟩

/-- Geometry required of four ports at one event (for each, we will obtain a phase
from richness; these phases will be the four "strings"). -/
structure Quartet (s : Station c) (R : ℝ) (m : Mode) (z : Z) (T : ℝ) (P : Fin 4 → Port) : Prop where
  valid (j : Fin 3) : (duo z T P j).Valid s R m
  independent : Mat.det (fun i => (P i).q s.glass z.time) ≠ 0

lemma exists_decoded (hr : Rich s R m u) (h : r.Valid s R m) (b : Bool) :
    ∃ φ, Decoded s.glass (r.p b) r.event φ := by
  have a : r.Aims s (fun _ => ⟨1, 0⟩) := fun _ => ⟨one_ne_zero, by
    funext i
    simp [Raw.symC, Raw.mv, Raw.tr, unpack]⟩
  obtain ⟨_, _, _, d, _⟩ := hr _ h _ a
  exact ⟨_, decoded_hit h d b⟩

lemma quartet_strings [c.Ready] (hs : s.Good) (hl : s.Lobby R) (hr : Rich s R m u)
    (hz : Band s R m z) (q : Quartet s R m z T P) :
    ∃ Φ, Strings s R m z Φ := by
  have e (i) : ∃ φ, Decoded s.glass (P i) z.1 φ := by
    obtain ⟨j, b, rfl⟩ := pick_surj i
    exact exists_decoded hr (q.valid j) b
  choose Φ d using e
  have f (i) :
      (P i).q s.glass z.time = grad4 (Φ i) z.1 ∧
      Band s R m (backRay (Φ i) z.1) ∧
      (s.glass z.1).inv.bil (grad4 (Φ i) z.1) (z.q s.glass) ≠ 0 := by
    obtain ⟨j, b, rfl⟩ := pick_surj i
    exact note hs hl (q.valid j) (i := b) (d _)
  refine ⟨Φ, hz, ?_, fun i => (d i).eik, fun i => (f i).2.1, fun i => (f i).2.2, ?_⟩
  · exact (funext fun i => (f i).1) ▸ q.independent
  · have a (j : Fin 3) := pluck hs hl (q.valid j) (Φ := pickPair Φ j)
      (by rintro (_ | _) <;> exact d _)
    filter_upwards [eventually_all.mpr a] with w hw hw' j
    exact hw j hw'

/-! ## Four momenta with prescribed label avoidances -/

/-- With `f` the past label: first pick four independent, then perturb to avoid
the unwanted labels `B`. Only pairs including the zeroth need distinct labels. -/
lemma four {G : Pt → Mat 4} {p : X 3} {f : X 3 → X 3}
    (hg : TemporalAt ⊤ G x) (hne : p ≠ 0)
    (h : SkyRank f p) (hf : CAt 2 f p)
    {A B : Set (X 3)} (ha : A ∈ 𝓝 p) (hb : B.Finite) :
    ∃ q : Fin 4 → X 3, (∀ i, q i ∈ A ∧ f (q i) ∉ B) ∧
      (∀ j : Fin 3, f (q 0) ≠ f (q j.succ)) ∧
      Mat.det (fun i => Z.q G (x, q i)) ≠ 0 := by
  have d := (hf.continuousAt_fderiv (by simp)).tendsto.eventually_ne h.fderiv_ne
  obtain ⟨q, hq, e⟩ := span_momenta (by decide) hg.eventually_temporal.self_of_nhds
    (inter_mem (interior_mem_nhds.mpr ha) d) hne
  have k : ContinuousAt (fun v i => Z.q G (x, v i)) q :=
    continuousAt_pi.mpr fun i =>
      (Z.reg_q (z := (x, q i)) hg (hq i).2).continuousAt.comp_of_eq
        (continuousAt_const.prodMk (continuous_apply _).continuousAt) rfl
  have m := (Mat.continuous_det.continuousAt.comp k).tendsto.eventually_ne e
  rw [nhds_pi] at m
  obtain ⟨I, _, U, hu, sub⟩ := Filter.mem_pi.mp m
  have v (i) {D : Set (X 3)} (hd : D.Finite) :
      ∃ p, f p ∉ D ∧ p ∈ A ∧ p ∈ U i :=
    ((avoid_finite_of_fderiv_ne (hq i).1.2 hd).and_eventually
      (inter_mem (mem_interior_iff_mem_nhds.mp (hq i).1.1) (hu i))).exists
  obtain ⟨a, ah, aa, au⟩ := v 0 hb
  choose b bh ba bu using fun j : Fin 3 => v j.succ (hb.insert (f a))
  let r : Fin 4 → X 3 := Fin.cons a b
  have all : ∀ i, (r i ∈ A ∧ f (r i) ∉ B) ∧ r i ∈ U i := by
    unfold r
    refine Fin.forall_fin_succ.mpr ⟨⟨⟨aa, ah⟩, au⟩, fun j => ?_⟩
    rw [Fin.cons_succ]; exact ⟨⟨ba j, fun h => bh j (.inr h)⟩, bu j⟩
  refine ⟨Fin.cons a b, fun i => (all i).1, fun j => ?_, sub (fun i _ => (all i).2)⟩
  rw [Fin.cons_zero, Fin.cons_succ]
  exact fun h => bh j (.inl h.symm)

/-! ## Probes from momenta -/

lemma extend_pass (h : Pass s R m z T) :
    ∃ U, m.before T U ∧ Pass s R m z U := by
  have f : ∃ᶠ U in 𝓝 T, m.before T U := by
    cases m
    · exact frequently_gt_nhds T
    · exact frequently_lt_nhds T
  refine (f.and_eventually ?_).exists
  filter_upwards [before_open h.1, h.can.near_t open_clear,
    h.can.cont_t.eventually h.launch.near] with U a b d
  exact ⟨a, b, d.rad⟩

/-- A port can take either role on a trip; we keep track of its unscaled momentum. -/
structure Suitable (s : Station c) (R : ℝ) (m : Mode) (z : Z) (T : ℝ) (p : Port) (y : Z) : Prop where
  label : s.past p = y.label s
  multiple : ∃ a : ℝ, a ≠ 0 ∧ p.q s.glass z.time = a • y.q s.glass
  probe {P : Bool → Port} {i} : P i = p → (Trip.mk z T P).ProbeOK s R m i

section Quartet
open Beat.Extensions
variable [c.Ready] (hs : s.Good) (hl : s.Lobby R)
include hs hl

/-- To realize a nearby momentum (up to dilation/sign), follow its ray
to the lobby at `U` and use the corresponding unit-sky port there. -/
lemma probe {y : Z} {U : ℝ} (hz : Pass s R m z T) (ey : y.1 = z.1)
    (hy : Pass s R m y T) (ho : m.before T U) (hu : Pass s R m y U)
    (d : Dry s y) (a : Fair s y) (n : y.label s ≠ z.label s) :
    ∃ p, Suitable s R m z T p y := by
  let w := y.atTime s.glass U
  let v := w.sky s.glass
  let p := v.unit
  have l : Launch R w := hu.launch
  have vn : v.2 ≠ 0 := l.sky_ne hs hl
  have sh : p.2 ∈ StableAttractors.shell 3 := ang_mem vn
  have eq : s.launch p = s.launch v := by rw [Station.launch, ang_of_mem sh]; rfl
  have la : s.past p = y.label s := by
    rw [Station.past, eq, hu.label_eq hs, l.label_sky hs hl]; rfl
  have miss : Miss s p := by
    rw [Miss, Station.cross, eq]; exact (hu.dry_iff hs hl).mp d
  let r := (len v.2)⁻¹
  have hr : 0 < r := inv_pos.mpr (len_pos.mpr vn)
  have et : y.time = z.time := congrFun ey 0
  have j : (Z.ofPort s.glass p).Joins s.glass s.clear (y.stretch r) := by
    rw [show Z.ofPort s.glass p = w.stretch r from Z.ofPort_unit_sky (l.temporal hs hl)]
    exact hu.can.joins.symm.stretch hr
  have land := j.lands
  rw [Z.time_stretch, et] at land
  refine ⟨p, la, ⟨-r, neg_ne_zero.mpr hr.ne', ?_⟩, ?_⟩
  · rw [Port.q, ang_of_mem sh, neg_smul]
    change -((Z.ofPort s.glass p).atTime s.glass z.time).q _ = _
    rw [land]
    simpa only [Z.q, Z.fst_stretch, Z.snd_stretch, mul_zero] using
      congrArg Neg.neg (cov_dil (s.glass y.1) 0 hr.le y.2)
  · have np := ne_zero_of_mem_shell sh
    have inp : s.Inlet R p := ⟨l.rad, np, by rw [la]; exact a⟩
    have tm : p.time = U := show w.time = U from Z.time_atTime
    intro P i e
    let q := Trip.mk z T P
    change q.ProbeOK _ _ _ _
    have ep : q.p i = p := e
    have ev : q.vertex s i = Z.ofPort s.glass p := congrArg _ ep
    refine ⟨ep.symm ▸ sh, ep.symm ▸ inp, ep.symm ▸ miss, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ep, tm]; exact ho
    · rw [ep]
      have k := j.can
      rw [Z.time_stretch, et] at k
      exact k
    · rw [Trip.probe_eq, ev, show q.time = z.time from rfl, land]; exact ey
    · have g := (j.trans (hy.can.joins.stretch hr)).lands
      rw [Z.time_stretch, Z.time_atTime] at g
      rw [Trip.probe_eq, ev, show q.T = T from rfl, g]; exact hy.launch.rad
    · rw [ep, la, ← label_port hs hl (r := q) hz]; exact n

lemma quartet {y : Fin 4 → Z} (e : Eligible s R m z) (hz : Pass s R m z T)
    (h : ∀ i, Suitable s R m z T (P i) (y i))
    (ne : ∀ j : Fin 3, (y 0).label s ≠ (y j.succ).label s)
    (indep : Mat.det (fun i => (y i).q s.glass) ≠ 0) :
    Quartet s R m z T P := by
  refine ⟨fun j => ⟨e.gap, hz, ?_, (hz.dry_iff hs hl).mp e.dry,
    fun b => (h (pick j b)).probe rfl, ?_⟩, ?_⟩
  · rintro rfl
    exact (hz.fair_iff hs hl).mp (ForwardSky.fair e.band hs hl)
  · change s.past (P 0) ≠ s.past (P j.succ)
    rw [(h _).label, (h _).label]; exact ne j
  · choose a ha eq using fun i => (h i).multiple
    rw [funext eq]
    have g := Matrix.det_mul_column a (Mat.toMatrix (fun i => (y i).q s.glass))
    exact g.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ha i) indep)

lemma exists_quartet (e : Eligible s R m z) : ∃ T P, Quartet s R m z T P := by
  obtain ⟨T, k⟩ := e.band.exists_pass
  obtain ⟨U, ho, l⟩ := extend_pass k
  let w (p : X 3) : Z := (z.1, p)
  let f p := (w p).label s
  have start := (k.can.subset clear_tube).seg.start
  have r : SkyRank f z.2 := (hs.airLabel_rank start k.can.ne (len_lt hs e.gap)).mp e.rank
  have d := hs.airLabel_reg start k.can.ne
  have g := d.bafter (show CAt 2 (fun p => (z.time, (z.phase.1, p))) z.2 from
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)) rfl
  have nw : Tendsto w (𝓝 z.2) (𝓝 z) := continuousAt_const.prodMk continuousAt_id
  obtain ⟨q, h, n, i⟩ := four (clear_temporal k.can.start) k.can.ne r g
    (nw.eventually (k.near.and (l.near.and (k.dry_near hs hl e.dry))))
    (hs.poles_finite.insert (z.label s))
  have a (j) : ∃ p, Suitable s R m z T p (w (q j)) := by
    obtain ⟨⟨u, v, d⟩, b⟩ := h j
    exact probe hs hl k rfl u ho v d (fun x => b (.inr x)) (fun x => b (.inl x))
  choose P hp using a
  exact ⟨_, _, quartet hs hl e k hp n i⟩

end Quartet

/-- Apply the beat analysis. -/
lemma aff [c.Ready] (h : StageOK s R m u) (e : Eligible s R m z) : u.Aff z := by
  obtain ⟨_, _, q⟩ := exists_quartet h.good h.lobby e
  exact h.aff (quartet_strings h.good h.lobby h.rich e.band q).choose_spec

/-! ## Fiberwise uniqueness and gluing -/

open Weak

def region (s : Station c) : Mode → Set Pt
  | .forward => inside s
  | .adjoint => s.clear

structure ConcertOK (s : Station c) (R : ℝ) (m : Mode) (u : Dark) : Prop extends StageOK s R m u where
  vac : ∀ x ∈ region s m, u.Vac x
  exterior : ∀ x ∈ region s m, 0 < s.airGap x → WEq u.w 0 x
  smooth : ∀ z, Band s R m z → s.airGap z.1 < 0 → u.Smooth z

namespace ConcertOK

variable [c.Ready] (h : ConcertOK s R m u) {v w : 𝒲 VecF}
include h

lemma op : IsOpen (region s m) := by
  cases m
  · exact h.good.airGap_open
  · exact open_clear

lemma clear : region s m ⊆ s.clear := by
  cases m
  · exact fun _ => h.good.clear_inside
  · exact subset_rfl

lemma inside_sub : inside s ⊆ region s m := by
  cases m
  · exact subset_rfl
  · exact fun _ => h.good.clear_inside

lemma linear (hz : Band s R m z) (hi : s.airGap z.1 < 0) : u.Linear z := by
  apply (h.smooth _ hz hi).linear (h.valid _ hz)
  filter_upwards [hz.near h.good h.lobby,
    continuousAt_fst.eventually (h.good.airGap_open.mem_nhds hi)] with _ b i
  exact (eligible_dense h.good h.lobby i b).mono fun _ => aff h.toStageOK

lemma fibers (hx : x ∈ region s m) (hi : s.airGap x ≤ 0) :
    IsConnected {p | Band s R m (x, p)} := by
  cases m
  · exact connected h.good h.lobby hx
  · rcases hi.lt_or_eq with a | a
    · exact connected h.good h.lobby a
    · exact connected_edge h.good h.lobby hx a

omit [c.Ready] in
lemma silent (hz : Band s R m z) (ho : 0 < s.airGap z.1) : u.Tuned z 0 :=
  ⟨WAt.zero, (h.zero _ hz ho).trans (WAt.zero.eq
    (Eventually.of_forall fun _ => by simp [qX]))⟩

lemma local_tune (hz : Band s R m z) : u.Aff z := by
  rcases lt_trichotomy (s.airGap z.1) 0 with i | e | o
  · obtain ⟨v, d, g⟩ := h.linear hz i
    exact ⟨v, wAt_fixed d, g⟩
  · cases m
    · exact ((ForwardSky.inside hz h.good h.lobby).ne e).elim
    · exact aff h.toStageOK (eligible_edge h.good h.lobby hz e)
  · exact ⟨_, h.silent hz o⟩

/-- Gluing condition on the gauge generator. -/
def Works (_h : ConcertOK s R m u) (v : 𝒲 VecF) (x : Pt) :=
  (∀ p, Band s R m (x, p) → u.Tuned (x, p) v) ∧ (0 < s.airGap x → WEq v 0 x)

omit [c.Ready] in
lemma tuned_iff (hz : Band s R m z) (hw : u.Tuned z w) :
    u.Tuned z v ↔ WEq v w z.1 :=
  ⟨fun a => a.unique hw (h.valid _ hz), hw.congr (h.valid _ hz)⟩

/-- Spread this condition across each fiber by connectedness and the local
uniqueness up to weak equality. -/
lemma works (hx : x ∈ region s m) {p} (hp : Band s R m (x, p)) (hv : u.Tuned (x, p) v) :
    h.Works v x := by
  rcases lt_or_ge 0 (s.airGap x) with o | i
  · have e := (h.tuned_iff hp (h.silent hp o)).mp hv
    exact ⟨fun _ a => (h.tuned_iff a (h.silent a o)).mpr e, fun _ => e⟩
  refine ⟨fun q hq => ?_, fun o => (i.not_gt o).elim⟩
  refine ((h.fibers hx i).2.induction₂
    (fun a b => u.Tuned (x, a) v ↔ u.Tuned (x, b) v) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hp hq).mp hv
  intro a ha
  obtain ⟨w, g⟩ := h.local_tune ha
  filter_upwards [self_mem_nhdsWithin,
    (continuousWithinAt_const.prodMk continuousWithinAt_id).eventually g.eqn.near]
    with b hb hw
  rw [h.tuned_iff ha g, h.tuned_iff hb (w := w) ⟨g.valid, hw⟩]

lemma unique (hx : x ∈ region s m) (hv : h.Works v x) (hw : h.Works w x) :
    WEq v w x := by
  rcases lt_or_ge 0 (s.airGap x) with o | i
  · exact (hv.2 o).trans (hw.2 o).symm
  obtain ⟨p, a⟩ := (h.fibers hx i).1
  exact (h.tuned_iff a (hw.1 p a)).mp (hv.1 p a)

omit [c.Ready] in
lemma congr (hw : h.Works w x) (e : WEq v w x) : h.Works v x :=
  ⟨fun p a => (h.tuned_iff a (hw.1 p a)).mpr e, fun o => e.trans (hw.2 o)⟩

lemma exists_works_local (hx : x ∈ region s m) :
    ∃ v : 𝒲 VecF, ∀ᶠ y in 𝓝 x, h.Works v y := by
  rcases lt_or_ge 0 (s.airGap x) with o | i
  · refine ⟨0, ?_⟩
    filter_upwards [h.good.airGap_outer_open.mem_nhds o] with y yo
    exact ⟨fun _ a => h.silent a yo, fun _ => WAt.zero.refl⟩
  obtain ⟨p, a⟩ := (h.fibers hx i).1
  obtain ⟨v, g⟩ := h.local_tune a
  refine ⟨v, ?_⟩
  have f : ContinuousAt (fun y => (y, p)) x := continuousAt_id.prodMk continuousAt_const
  filter_upwards [h.op.mem_nhds hx, f.eventually (Band.near a h.good h.lobby),
    g.valid.near, f.eventually g.eqn.near] with y hy b t e
  exact h.works hy b ⟨t, e⟩

lemma glue : ∃ v : 𝒲 VecF, ∀ x ∈ region s m, h.Works v x := by
  let U (w : 𝒲 VecF) := region s m ∩ interior {x | h.Works w x}
  have op (w : 𝒲 VecF) : IsOpen (U w) := h.op.inter isOpen_interior
  have e (v w : 𝒲 VecF) : WEqOn v w (U v ∩ U w) := by
    intro x b
    have a := interior_subset b.1.2
    have d := interior_subset b.2.2
    exact h.unique b.1.1 a d
  obtain ⟨v, g⟩ := exists_glue (F := fun w => w) op e
  refine ⟨v, fun x hx => ?_⟩
  obtain ⟨w, a⟩ := h.exists_works_local hx
  exact h.congr a.self_of_nhds (g w x ⟨hx, mem_interior_iff_mem_nhds.mpr a⟩)

lemma smooth_works (hi : x ∈ inside s) (hv : h.Works v x) :
    ∃ w : VecF, WEq v w x := by
  obtain ⟨p, a⟩ := (connected (m := m) h.good h.lobby hi).1
  obtain ⟨w, b, e⟩ := h.linear a hi
  exact ⟨w, (hv.1 p a).unique ⟨wAt_fixed b, e⟩ (h.valid _ a)⟩

lemma parallel_out (hx : x ∈ region s m) (hv : h.Works v x) (ho : 0 < s.airGap x) :
    u.Parallel x v ∧ WEq (u.scaleError v) 0 x := by
  refine u.parallel_zero ?_ (h.exterior _ hx ho) (hv.2 ho)
  filter_upwards [open_clear.mem_nhds (h.clear hx)] with y hy
  rw [Dark.G, h.metric]; exact clear_temporal hy

lemma parallel (hx : x ∈ region s m) (hv : h.Works v x) : u.Parallel x v := by
  rcases lt_or_ge 0 (s.airGap x) with o | i
  · exact (h.parallel_out hx hv o).1
  obtain ⟨p, a⟩ := (h.fibers hx i).1
  exact (hv.1 p a).parallel (h.valid _ a) (h.vac _ hx)

end ConcertOK

lemma represent {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
    {v : 𝒲 (Pt → V)} {D : Set Pt} (ho : IsOpen D)
    (h : ∀ x ∈ D, ∃ f : Pt → V, WEq v f x) :
    ∃ f : Pt → V, COn ⊤ f D ∧ ∀ x ∈ D, WEq v f x := by
  choose! g a using h
  let f x := g x x
  have e (x) (hx : x ∈ D) : WEq v f x := by
    have b := a x hx
    refine b.trans (b.right.eq ?_)
    filter_upwards [b.near, ho.mem_nhds hx] with y c hy
    exact (c.symm.trans (a y hy)).fixed
  refine ⟨f, fun x hx => ?_, e⟩
  let : Tick := ⟨0⟩
  exact (e x hx).right.smooth

/-! ## Smoothness from vanishing Hessian

Componentwise transpose, then apply classical microlocal elliptic
regularity in a coordinate direction.
-/

namespace Hess

abbrev Ix := Fin 4
variable {f : 𝒲 ScalF} {G : Pt → Mat 4} {D : Set Pt}

def coeff (G : Pt → Mat 4) (i j k : Ix) : ScalF := fun y => christ G y k i j

def adj (a : Ix → ScalF) (i : Ix) (φ : ScalF) : ScalF :=
  pd i (pd i φ) + adjFirst a φ

lemma transpose (hf : Valid D f) {a : Ix → ScalF} (ha : ∀ k, COn ⊤ (a k) D)
    (i : Ix) {φ : ScalF} (ht : Test D φ) :
    pair f (adj a i φ) =
      pair (fun y => pd i (pd i f) y - ∑ k, a k y * pd k f y) φ := by
  obtain ⟨v, t, p⟩ := hf.adjoint_first ha ht
  rw [adj, hf.pair_linear.add ((ht.pd i).pd i) t]
  refine Eq.trans ?_ (((hf.pd i).pd i).pair_sub v ht).symm
  rw [(hf.pd i).pair_pd i ht, hf.pair_pd i (ht.pd i), neg_neg, p, sub_neg_eq_add]

abbrev Cell := Unit → ℝ

def inject : ℝ →L[ℝ] Cell :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ

def proj : Cell →L[ℝ] ℝ := ContinuousLinearMap.proj ()

def testOp (a : Ix → ScalF) (i : Ix) : TransWave 3 ℝ Unit where
  a j k _ := if j = i ∧ k = i then 1 else 0
  b k p := a k p.2 • ContinuousLinearMap.id ℝ _
  c p := (∑ k, pd k (a k) p.2) • ContinuousLinearMap.id ℝ _

variable {a : Ix → ScalF} (i : Ix) {φ : Pt → Cell}

lemma symbol (x ξ : Pt) : (testOp a i).symb 0 x ξ = ξ i * ξ i := by
  simp [TransWave.symb, testOp, ite_and]

lemma cell_op (ht : Test D φ) (p : ℝ) (x : Pt) :
    (testOp a i).op p φ x () = adj a i (fun y => proj (φ y)) x := by
  rw [adj, ht.pd_clm i proj, (ht.pd i).pd_clm i proj, Pi.add_apply, adjFirst]
  simp only [ht.pd_clm]
  rw [← add_assoc, add_right_comm]
  simp [TransWave.op, testOp, ite_and, proj]

def wrap (f : 𝒲 ScalF) : 𝒲 (Pt → Cell) := fun x => inject (f x)

/-- Wavefront constraints from one scalar transpose test.
Use the `Eqn` API with a dummy parameter and singleton component. -/
lemma elliptic (ha : ∀ k, COn ⊤ (a k) D) (hd : IsOpen D) (hf : WOn f D)
    (eqn : WEqOn (fun y => pd i (pd i f) y - ∑ k, a k y * pd k f y) 0 D)
    (hx : x ∈ D) {ξ : Pt} (h : IWF (wrap f) x ξ) : ξ i = 0 := by
  obtain ⟨U, V, ou, hu, ov, hv, w⟩ := ((hf x hx).clm inject).dummy.pwOn
  have t : (testOp a i).Eqn U (V ∩ D) (dummy (wrap f))
      (dummy (0 : 𝒲 (Pt → Cell))) := by
    refine ⟨ou, ov.inter hd, w.mono subset_rfl inter_subset_left, fun _ _ _ _ => PWAt.zero,
      fun _ _ _ _ => contDiffAt_const, ?_, ?_, ?_⟩
    · intro k p hp
      exact ((ha k _ hp.2.2).comp p contDiffAt_snd).smul contDiffAt_const
    · intro p hp
      exact (ContDiffAt.sum (fun k _ =>
        ((ha k).pd k le_top _ hp.2.2).comp p contDiffAt_snd)).smul contDiffAt_const
    · intro p _ _ θ ht
      have b : Test D θ := ht.mono inter_subset_right
      have q := b.clm proj
      have g := transpose hf.valid ha i q
      rw [eqn.pair_eq q] at g
      simpa [dummy, wrap, dotProduct, cell_op i b, inject, pair, Weak.probe, mul_comm] using g
  have n := (iwf_empty_iff (V := Cell) (x := x) WAt.zero).mpr ⟨0, WAt.zero.refl⟩
  have e := t.elliptic hu ⟨hv, hx⟩ (n _) h
  simpa [symbol] using e

lemma regular (hd : IsOpen D) (hg : ∀ x ∈ D, MetricAt ⊤ G x)
    (hf : WOn f D) (he : WEqOn (hess G f) 0 D) :
    ∃ g : ScalF, COn ⊤ g D ∧ WEqOn f g D ∧ ∀ x ∈ D, hess G g x = 0 := by
  have a (i j k) : COn ⊤ (coeff G i j k) D := by
    intro x hx
    have h := hg x hx
    have r := christ_reg (k := ⊤) (h.reg.lower le_top) h.det
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp r k) i) j
  have b (i j) : WEqOn (fun y => hess G f y i j) 0 D := fun x hx =>
    ((he x hx).clm (ContinuousLinearMap.proj i)).clm (ContinuousLinearMap.proj j)
  have g (x) (hx : x ∈ D) : ∃ g : ScalF, WEq f g x := by
    have h : WAt (wrap f) x := (hf x hx).clm inject
    have e (ξ) (w : IWF (wrap f) x ξ) : False :=
      w.1 (funext fun i => elliptic i (a i i) hd hf (b i i) hx w)
    obtain ⟨_, v⟩ := (iwf_empty_iff h).mp e
    exact ⟨_, v.clm proj⟩
  obtain ⟨g, r, v⟩ := represent hd g
  refine ⟨_, r, v, fun x hx => funext fun i => funext fun j => ?_⟩
  have t := (v x hx).symm
  have d (k : Ix) := (t.pd k).smul
    (Eventually.mono (hd.mem_nhds hx) (a i j k))
  have e := ((t.pd j).pd i).sub (WEq.sum (s := Finset.univ) (fun k _ => d k))
  exact WEq.fixed (f := fun y => hess G g y i j) (g := 0) (e.trans (b i j x hx))

end Hess

/-! ## Constancy on the inside -/

lemma field_reg {g : TenF} (h : TemporalAt ⊤ (tensor g) x) : CAt ⊤ g x := by
  apply contDiffAt_pi.mpr
  intro i
  induction i using Sym2.ind with
  | _ i j => exact contDiffAt_pi.mp (contDiffAt_pi.mp h.smooth i) j

lemma physical_good {g : TenF} (h : TemporalAt ⊤ (tensor g) x) :
    MetricAt ⊤ (tensor (physical logScale g)) x :=
  physical_metricAt (field_reg h) h.eventually_temporal.self_of_nhds.lorentz.det
    (by unfold logScale CAt; fun_prop)

abbrev spacetime (s : Station c) := tensor (physical logScale s.orbit.pull)

lemma spacetime_pull :
    spacetime s = pullMetric s.orbit.phi (phys Cyl.ell s.G .inner) := by
  ext x : 1
  change Real.exp (2 * -x 0) • s.glass x =
    (Real.exp (2 * -s.orbit.phi x 0) • s.G .inner (s.orbit.phi x)).pull _
  rw [s.glass_align, Mat.pull, Mat.smul_mm, Mat.mm_smul, s.orbit.phi_time]
  rfl

lemma chart_degree [c.Ready] : (12 : ℕ∞) ≤ Aug.mid c := by
  cases (inferInstance : c.Ready)
  norm_cast
  unfold Aug.mid
  omega

variable [c.Ready]

lemma witness (hs : s.Good) :
    ∃ x ∈ inside s, HasWitness (spacetime s) x := by
  obtain ⟨_, _, _, y, _, hy, _, hw⟩ := hs.geo.witness
    (le_trans (by decide) Source.Config.Ready.large)
  have a := hs.solves.charts.lower chart_degree
  let x := s.orbit.psi y
  have e : s.orbit.phi x = y := a.phi_psi _
  have hx : s.airGap x < 0 := by
    change gap _ _ < _; rwa [e]
  have ht := hs.clear_euler (hs.clear_inside hx)
  have hg : MetricAt ⊤ (phys Cyl.ell s.G .inner) (s.orbit.phi x) :=
    physical_good (g := s.orbit.g) ht
  rw [← e] at hw
  exact ⟨x, hx, by
    rw [spacetime_pull]
    exact hw.pull (hg.lower le_top) (a.phi_reg _) (a.phi_det (by decide) _).ne'⟩

namespace ConcertOK

variable (h : ConcertOK s R m u) {v : 𝒲 VecF} (works : ∀ x ∈ region s m, h.Works v x)
include works

lemma wOn : WOn v (region s m) :=
  fun x hx => (h.unique hx (works x hx) (works x hx)).left

include h

lemma scale_regular : ∃ (g : ScalF) (a : ℝ), COn ⊤ g (region s m) ∧
    WEqOn (u.scaleError v) g (region s m) ∧ ∀ x ∈ inside s, g x = a := by
  have t (x) (hx : x ∈ region s m) := h.parallel hx (works x hx)
  have he : WEqOn (hess (spacetime s) (u.scaleError v)) 0 (region s m) := by
    unfold spacetime
    rw [← h.metric]
    exact fun _ hx => (t _ hx).parallel
  have k : ∀ x ∈ region s m, MetricAt ⊤ (spacetime s) x := fun _ hx =>
    physical_good (clear_temporal (h.clear hx))
  obtain ⟨g, r, e, f⟩ := Hess.regular h.op k (fun x hx => (t x hx).field) he
  obtain ⟨x, hx, b⟩ := witness h.good
  exact ⟨g, g x, r, e, b.hasWit.const hx h.good.airGap_open
    h.good.airGap_connected.2 (fun _ hx => k _ (h.inside_sub hx))
    (fun _ hx => r _ (h.inside_sub hx)) (fun _ hx => f _ (h.inside_sub hx))⟩

lemma scale : ∃ a : ℝ, (m = .adjoint → a = 0) ∧
    WEqOn (u.scaleError v) (fun _ => a) (region s m) := by
  obtain ⟨g, a, r, e, f⟩ := h.scale_regular works
  have i (x) (hx : x ∈ region s m) (hi : s.airGap x ≤ 0) : g x = a :=
    tendsto_nhds_unique_of_frequently_eq (r x hx).continuousAt tendsto_const_nhds
      ((mem_closure_iff_frequently.mp (h.good.airGap_closure_inside hi)).mono f)
  have o (x) (hx : x ∈ region s m) (ho : 0 ≤ s.airGap x) : g x = 0 :=
    tendsto_nhds_unique_of_frequently_eq (r x hx).continuousAt tendsto_const_nhds
      (((mem_closure_iff_frequently.mp (h.good.airGap_closure_outside ho)).and_eventually
        (h.op.mem_nhds hx)).mono fun _ y =>
        WEq.fixed (g := 0) ((e _ y.2).symm.trans (h.parallel_out y.2 (works _ y.2) y.1).2))
  have n : m = .adjoint → a = 0 := by
    rintro rfl
    obtain ⟨x, _, d, b⟩ := h.good.airGap_nonsingleton 0 focus
    have hx := h.good.clear_airGap b.le d
    exact (i x hx b.le).symm.trans (o x hx b.ge)
  refine ⟨a, n, fun x hx => (e x hx).trans ((e x hx).right.eq ?_)⟩
  filter_upwards [h.op.mem_nhds hx] with y hy
  intro
  cases m
  · exact f _ hy
  · rcases le_total (s.airGap y) 0 with b | b
    · exact i y hy b
    · exact (o y hy b).trans (n rfl).symm

lemma field : ∃ a : ℝ, (m = .adjoint → a = 0) ∧
    WEqOn u.w (JPhys logScale u.g v + a • u.g) (region s m) := by
  obtain ⟨a, n, e⟩ := h.scale works
  refine ⟨a, n, fun x hx => ?_⟩
  have p := h.parallel hx (works x hx)
  refine p.eqn.trans (p.valid.refl.add ((e x hx).op (A := fun y =>
    ContinuousLinearMap.toSpanSingleton ℝ (u.g y)) ?_))
  rw [h.metric]
  filter_upwards [open_clear.mem_nhds (h.clear hx)] with y hy
  have r := field_reg (clear_temporal hy)
  exact (ContinuousLinearMap.smulRightL ℝ ℝ _
    (ContinuousLinearMap.id _ _)).contDiff.comp_contDiffAt _ r

end ConcertOK

/-! ## At persistence -/

variable (hs : s.Good) (hl : s.Lobby R)
include hs hl

lemma forward_ok (b : s.U) (hr : Rich s R .forward (s.forward b)) :
    ConcertOK s R .forward (s.forward b) where
  good := hs
  lobby := hl
  metric := rfl
  rich := hr
  valid _ := (hs.rayFields hl).forward_valid _
  zero _ h o := (lt_asymm (ForwardSky.inside h hs hl) o).elim
  past _ _ := past hs hl
  nonconj _ _ := nonconj hs hl
  eik := eik
  vac _ := (hs.rayFields hl).forward_vac _
  exterior _ hx o := (lt_asymm hx o).elim
  smooth _ h _ := ⟨s.incoming _, ((hs.rayFields hl).forward_valid b h).transform.refl⟩

lemma adjoint_ok (l : s.U →L[ℝ] ℝ) (pb : s.inDark R = ⊥)
    (hr : Rich s R .adjoint (s.backward l)) :
    ConcertOK s R .adjoint (s.backward l) where
  good := hs
  lobby := hl
  metric := rfl
  rich := hr
  valid _ h := (hs.rayFields hl).backward_valid _ (h.exit hs hl)
  zero _ h := (hs.rayFields hl).backward_zero _ (h.exit hs hl)
  past := by simp
  nonconj _ _ := nonconj hs hl
  eik := eik
  vac _ := (hs.rayFields hl).backward_vac pb _
  exterior _ := hs.adjoints.exterior _
  smooth _ h := (hs.rayFields hl).backward_smooth _ (h.exit hs hl)

end Concert
open Concert

-- end internal

@[expose] public section

open Weak
open Source (Config)

variable {c : Config} [c.Ready] {s : Station c} {R : ℝ}

/-- Forward part: the metric variation is Lie plus a constant rescaling
on the inside, the phase transform induced by the same vector field.
Richness includes darkness at endpoints; no eigenspace hypothesis needed. -/
theorem forward_rigidity (hs : s.Good) (hl : s.Lobby R) (b : s.U)
    (hr : Rich s R .forward (s.forward b)) :
    ∃ (v : VecF) (a : ℝ), COn ⊤ v (inside s) ∧
      EqOn (s.unstableField b)
        (JPhys logScale s.orbit.pull v + (2*a) • s.orbit.pull) (inside s) ∧
      ∀ z, ForwardSky s R z →
        s.incoming (s.unstableField b) z = qX s.orbit.pull v z := /-impl-/ by
  have h := forward_ok hs hl b hr
  obtain ⟨w, g⟩ := h.glue
  obtain ⟨v, r, e⟩ := represent hs.airGap_open fun x hx => h.smooth_works hx (g x hx)
  have valid : ∀ x ∈ inside s, h.Works v x :=
    fun x hx => h.congr (g x hx) (e x hx).symm
  obtain ⟨a, _, f⟩ := h.field valid
  refine ⟨v, a/2, r, fun x hx => ?_, fun z hz => ?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact WEq.fixed (f x hx)
  · exact WEq.fixed ((valid _ (hz.inside hs hl)).1 z.2 hz).eqn

/-- Adjoint part (assuming forward PBH): on the clear domain,
a distributional Lie field supported on the closed inside. -/
theorem adjoint_rigidity (hs : s.Good) (hl : s.Lobby R) (l : s.U →L[ℝ] ℝ)
    (pb : s.inDark R = ⊥)
    (hr : Rich s R .adjoint (s.backward l)) :
    ∃ v : 𝒲 VecF, WOn v s.clear ∧
      (∀ x ∈ s.clear, WEq (s.adjointField l) (JPhys logScale s.orbit.pull v) x) ∧
      (∀ x ∈ s.clear, 0 < hgap s x → WEq v 0 x) := /-impl-/ by
  have h := adjoint_ok hs hl l pb hr
  obtain ⟨v, g⟩ := h.glue
  obtain ⟨a, n, e⟩ := h.field g
  simp only [n rfl, zero_smul, add_zero] at e
  exact ⟨v, h.wOn g, e, fun x hx => (g x hx).2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
