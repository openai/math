module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea.FifthFarCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-! # Unwanted paths (Far.3): the switch

Part of the proof of `Ep.pathCriterion`. Parade (bad, unit-level path)
through one gate.

* `transfer_gate`: conservation of any open residual to relative
  accuracy (up to change of carrier).
* `Tip`: a dumbbell end — unit-level state, duct and slot at
  a gate, as for the mouth of a wire.
* `Switch`: switch between tips satisfying the pair gap. Thus a
  `Pass`: harmonic residuals matching to relative accuracy, with
  exponent below one by a three-wave test. The same test upgrades
  sharper outgoing angles to sharper bounds on residual exponent
  (`angle_bound`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea

set_option autoImplicit false

open scoped EvRW Price VDom

open Purify FarGeo Far Filter Topology Kit
open scoped Accelerate

variable [Epoch]

lemma Along.tail [LowBook] {x v : Vec} {d : ℋ (X 3)} (h : Along x v d 0) :
    K.Mag 0 (len v.tail) := by
  obtain ⟨_, m, e⟩ := h.coeff
  evrw [e]
  simp only [tip, Ray.cov, X.tail_smul, X.tail_cons, len_smul]
  evrw [h.unit]
  vdom [m]

/-! ## Gate geometry

We'll compare all frequencies near a gate in world coordinates,
emitting nominal momenta through the **central** coframe.
`Near.letter` approximates open gradients this way.
-/

/-- Includes the time copy. -/
structure Gate where
  addr : ℋ Addr
  i : ℋ ℤ
  valid : Ev (addr ∈ board.gates)

namespace Gate
variable (g : Gate)

def v : ℋ Vertex := .gate g.addr
def sill : ℋ Sill := sillAt g.addr g.i
def co : ℋ (Mat 4) := g.sill.coframe
def slots : ℋ (Finset Addr) := board.slots g.v
def L : ℋ (Addr → Label) := optic.labels g.addr
def recipe : ℋ Recipe := book g.addr
def word : ℋ (Charge → Word) := fun q => q.word board g.v

/-- Emit a nominal slot covector as a wave frequency. -/
def emit [Cur] (z : X 4) := K.val • g.co.tp.mv z

lemma emit_sub [Cur] (v w : X 4) : g.emit (v - w) = g.emit v - g.emit w := by
  rw [emit, Mat.mv_sub, smul_sub]; rfl

lemma emit_neg [Cur] (v : X 4) : g.emit (-v) = -g.emit v := by simp [emit]

section
variable [SetUp]

lemma clear : Far.Clear K g.recipe (board.node g.addr).ins (board.node g.addr).outs g.L :=
  clear_board g.addr g.valid

lemma patch : Sill.Patch g.sill Sea.g := GatePatches.patch _ g.valid

lemma frame : IsFrame K g.co := by
  have d := g.patch.regular.det
  change ordinary.Dom _ g.co.det at d
  exact ⟨by unfold co; vdom [g.patch.coframe], by vdom [d]⟩

lemma detect {x : Vec} (tiny : ¬ K.Lo 1 (g.emit x)) : ¬ K.Lo 0 x := by
  have f : IsFrame K g.co.tp := ⟨g.frame.bd.tp, by simpa using g.frame.det⟩
  unfold emit at tiny
  vdom [f.inv.dom_of_mv f.ne x, tiny]

variable {k : ℋ Addr} {w : ℋ Word}

lemma label (h : Ev (k ∈ g.slots)) : Label.Reg K (g.L k) := g.clear.label h

lemma momentum_bd (supp : Ev (w.support ⊆ g.slots)) (sm : Short w) :
    K.Bd 0 (Far.momentum g.L w) := by
  apply eval_bd sm
  intro k h
  exact (g.label (k := k) (by evt [supp, h]; exact supp h)).cov.1

end

def Near (x : Vec) := Spot (-a) g.v g.i x

variable {x y : Vec}

lemma near_iff : g.Near x ↔ K.Bd (-a) (x - g.sill.x) := by
  simp only [sill, ← event_gate]
  exact ⟨fun h => Spot.dist h, fun d => ⟨g.valid, d⟩⟩

lemma center : g.Near g.sill.x := g.near_iff.mpr (by vdom [])

namespace Near
variable {g} (h : g.Near x)
include h

lemma dist : K.Bd (-a) (x - g.sill.x) := g.near_iff.mp h
lemma move (d : K.Bd (-a) (y - x)) : g.Near y := g.near_iff.mpr (by vdom [d, h.dist])
lemma sep (f : g.Near y) : K.Bd (-a) (x - y) := by vdom [h.dist, f.dist]

lemma spot : Spot (-a) (.gate g.addr) g.i x := h
lemma wide : Spot (-0.996 * a) (.gate g.addr) g.i x := h.spot.mono widths
lemma stage : Stage (.int g.v g.i) x := (h.spot.mono widths).stage

lemma delta {f : ℋ (X 4 → Mat 4)} {n : ℕ∞} (k : g.Near y) (r : 1 ≤ n)
    (regular : ∀ w, g.Near w → K.g.Sym n f w 1 1) :
    K.Bd (-a) (f x - f y) := by
  have d := h.sep k
  refine Scale.of_dom_bd (Gauge.dom_segment (s := 1) ?_) (by vdom [d])
  intro u e
  have m := regular _ (k.move (d.segment_left e))
  exact ⟨m.uc.diff r, fun i => by vdom [(m.pd i (l := 0) r).val]⟩

variable [SetUp]

lemma coords : K.g.Sym ⊤ g.sill.coords x 1 1 :=
  (g.patch.coords (cv_zero_iff.mpr (by vdom [h.dist, a_pos]))).of_ordinary

lemma at_jac : K.Bd (-a) (jac g.sill.coords x - g.co) :=
  h.delta g.center le_top fun _ m => m.coords.drift.along_jac le_top

lemma freeze {v z : Vec} (b : K.Bd 0 v)
    (d : K.Bd (-a) (z - (jac g.sill.coords x).tp.mv v)) :
    K.Bd (-a) (z - g.co.tp.mv v) := by
  refine d.sub_tri ?_
  simpa only [Mat.tp_sub, Mat.sub_mv, add_zero] using h.at_jac.tp.mv b

lemma metric : K.g.Sym 5 Sea.g x 1 1 :=
  (g.patch.metric (by vdom [h.dist, a_pos])).of_ordinary

lemma pd_B [LowBook] (i : Fin 4) : K.Bd 0 (pd i B x) := by
  have k : K.g.Sym 5 B x 1 1 := h.metric.mat_inv (det x) (adm x).inv
  vdom [(k.pd i (l := 0) (by norm_num)).val]

lemma metric_delta (f : g.Near y) : K.Bd (-a) (Sea.g x - Sea.g y) :=
  h.delta f (by norm_num) fun _ m => m.metric

variable {q : Q}

lemma keep (f : g.Near y) (o : Open q x) : Open q y :=
  f.spot.allow (allowed_iff.mp o).1 (allowed_iff.mp o).2.1 (h.stage.here (live o))

lemma supp (o : Open q x) : Ev ((g.word q).support ⊆ g.slots) :=
  h.stage.support (h.stage.supp (live o))

lemma tight (o : Open q x) : tightWord (mass (g.word q)) :=
  (h.stage.enabled o).tight

open Placement
variable [Ladder]

/-- Gradient approximation by emission of word momentum. -/
lemma letter (o : Open q x) :
    K.Bd (1 - a) (carrier.grad q x - g.emit (Far.momentum g.L (g.word q))) := by
  let w : ℋ Word := g.word q
  have sm : Short w := word_short o.mem g.v
  have d : K.Bd (-a) (moment g.v g.i w x - g.co.tp.mv (Far.momentum g.L w)) :=
    h.freeze (g.momentum_bd (h.supp o) sm)
      ((h.wide.paper_error (h.supp o) sm).kval.mono (by price))
  have a : Ev (carrier.grad q x = K.val • moment g.v g.i w x) := h.stage.grad_eq (live o)
  evrw [a]
  simp only [emit, ← smul_sub]
  exact K.val_mag.bd.smul d

lemma grad_var (f : g.Near y) (o : Open q x) :
    K.Bd (1 - a) (carrier.grad q y - carrier.grad q x) := by
  vdom [h.letter o, f.letter (h.keep f o)]

end Near

def Visit (P : ℋ Port) (I : ℋ ℤ) := Ev (Visits P I g.v g.i)

variable [SetUp]
variable {g} {P : ℋ Port} {I : ℋ ℤ}

lemma Near.through (h : g.Near x) (f : Foot (-a) P I x) : g.Visit P I :=
  h.spot.through widths f.toStrip

lemma Visit.foot (v : g.Visit P I) (h : g.Near x) : Foot (-a) P I x :=
  (h.spot.walk v le_rfl widths).1

lemma Visit.sound (v : g.Visit P I) (h : g.Near x) :
    Duct.Sound (duct P I) Sea.g ((duct P I).back x) (0.99 * a) (0.99 * a) :=
  (h.wide.gated v).2

lemma Visit.jac_delta (v : g.Visit P I) (h : g.Near x) (f : g.Near y) :
    K.Bd (-dust) (jac (duct P I).back y - jac (duct P I).back x) :=
  (back_variation (f.sep h) (fun _ k =>
    ⟨(v.foot (h.move k)).inside, v.sound (h.move k)⟩)).mono widths

end Gate

/-! ## Across a gate

Again transfer any open residual with *relative* accuracy. On a leg,
gradient and full frequency change little; when that's not good
enough we're tracking a harmonic and can use transport.
-/

variable [Ladder] [Match]
variable {g : Gate} {q : Q} {s t : State} {R : ℝ}

namespace Trip
variable (L : Trip)

lemma short_time (b : Before (-a) L.last.time L.first.time) : K.Bd (-a) (L.b - L.a) := by
  have d := b.sub L.surf.before
  change K.Bd _ ((L.here L.right).time - (L.here L.left).time) at d
  evrw [L.time L.left, L.time L.right] at d
  exact d

lemma inside_gate (h : g.Near L.last.x) (d : K.Bd (-a) (L.b - L.a))
    {u : ℋ ℝ} (m : L.In u) : g.Near (L.x u) := by
  have span : K.Bd (-a) (u - L.b) := by vdom [d, L.before m, L.after m]
  have v := span.mvt_gap (fun _ g =>
    let n := L.between L.right m g
    ⟨_, (L.dx n).mono (fun d => d.hasDerivAt), L.dx_bd n⟩)
  rw [add_zero] at v
  exact h.move v

lemma F_gate (l : L.first.level = 1) (h : g.Near L.last.x)
    (d : K.Bd (-a) (L.b - L.a)) :
    K.Bd (1 - a) (L.last.F - L.first.F) := by
  rw [sub_eq_add_neg, add_comm]
  change K.Bd _ (L.F L.b - L.F L.a)
  apply d.mvt_gap
  intro r u
  have m := L.between L.left L.right u
  refine ⟨_, (L.dF m).mono (fun d => d.hasDerivAt),
    (L.dF_bd m (L.inside_gate h d m).pd_B).mono ?_⟩
  rw [← l]
  exact (L.prefix_surf m).sail.red

lemma gate_resid (l : L.first.level = 1) (h : g.Near L.last.x)
    (d : K.Bd (-a) (L.b - L.a)) (o : Open q L.first.x)
    (low : mode.target - 0.001 ≤ R) (bd : K.Bd R (L.first.r q)) :
    K.Bd (R - dust) (L.last.r q - L.first.r q) := by
  have f : g.Near L.first.x := L.inside_gate h d L.left
  by_cases hi : 1 - 0.995 * a < R
  · unfold State.r
    vdom [L.F_gate l h d, f.grad_var h o, hi]
  · have tiny : ¬ K.Lo 1 (L.first.r q) := by vdom [bd, hi]
    obtain ⟨P, I, n, w⟩ := (o.nearest tiny).resolve_left
      (by intro e; evrw [e, L.first.zero] at tiny; vdom [l, tiny, L.first.mag])
    have v := f.through w.foot
    have copy := wave_off (s := L.first) w.foot w.tone.tight w.eq
    evrw [copy] at bd
    evrw [copy, wave_off (v.foot h) w.tone.tight w.eq]

    have aim : Aim (freq n) 1 R (0.99 * a) :=
      harmonic_aim (freq_mag w.tone) low
        (by price) (by price) (by price only [hi])
    have ride : L.Ride L.a P I (freq n) 1 R (-a) (0.99 * a) :=
      ⟨aim, le_rfl, by price only, L.left, ⟨w.foot, bd⟩,
        fun m _ => ⟨_, v.sound (L.inside_gate h d m)⟩⟩

    -- Footing guaranteed by gate proximity throughout.
    have e := (ride.inner L.right (fun _ u =>
      (v.foot (L.inside_gate h d (L.between L.left L.right u))).mono (plus_dust _).le)).2
    exact (chart_delta (scenes w.foot.toStrip) (scenes (v.foot h).toStrip)
      (v.jac_delta f h) bd).mpr e

end Trip

def Transfers (s t : State) :=
  ∀ ⦃q : Q⦄ ⦃R⦄, Open q s.x → mode.target - 0.001 ≤ R → K.Bd R (s.r q) →
    ∃ q' : Q, Open q' t.x ∧ K.Bd (R - dust) (t.r q' - s.r q)

lemma Hop.gate (e : Hop Rock s t) (l : Core s)
    (h : g.Near t.x) (b : Before (-a) t.time s.time) :
    g.Near s.x ∧ Transfers s t := by
  cases e with
  | trip L =>
    have d := L.short_time b
    have u := L.inside_gate h d L.left
    exact ⟨u, fun q _ o low bd => ⟨q, u.keep h o, L.gate_resid l.level h d o low bd⟩⟩
  | move k =>
    refine ⟨h.move (k.symm.move.mono (by price)), ?_⟩
    intro q R o low bd
    obtain ⟨q', o', d⟩ := k.transfer o bd low
    exact ⟨q', o', d.mono (by price)⟩

/-- Parade near the same gate at both ends.
Then it stays near (work backwards: the last hop takes
only width time). Thus transfers compose. -/
lemma transfer_gate (p : Parade s t) (fs : g.Near s.x) (ft : g.Near t.x) : Transfers s t := by
  intro q R o low bd
  induction p with
  | idle => exact ⟨q, o, by vdom []⟩
  | tail p e _ ih =>
    have b := (Before.close (b := -a) (v := s.time) ((ft.sep fs).coord 0)).trans p.later.before
    obtain ⟨n, k⟩ := e.gate p.right ft b
    obtain ⟨_, a, d⟩ := ih n
    obtain ⟨_, u, v⟩ := k a low (by vdom [bd, d])
    exact ⟨_, u, by vdom [d, v]⟩

/-! ## Ports of actual wires -/

/-- A wire end: a state near gate g, a duct from (P,I) visiting g,
and a local port p at g. The key conditions:

* state's direction captured by the port;
* a tuned interface between this duct and this port. Duct labels
  are those for launch even if this is reception; A transforms
  width-scaled labels to the local port convention (up to
  translation, and to the accuracy given in `channel`).
  This analytic link suffices here; we don't have to record separately
  that p is combinatorially the slot for P.
-/
structure Tip (g : Gate) where
  P : ℋ Port
  I : ℋ ℤ
  s : State
  core : Core s
  near : g.Near s.x
  visit : g.Visit P I
  p : ℋ Port
  has : Ev (board.HasPort p)
  addr : Ev (p.gate = g.addr)
  ang : ¬ K.Lo 0 (s.dir - (gateZ p).2)
  A : ℋ (Mat 3)
  reg : IsFrame K A
  d : ℋ (X 3)
  channel : Sill.Interface g.sill (optic.label p) (optic.chirp p)
    (duct P I) (fun x => A.mv x + d)

namespace Tip
open scoped Dominance
variable (f : Tip g)

def D : ℋ Duct := duct f.P f.I
def L : ℋ Label := optic.label f.p
def k : ℋ Addr := f.p.label
/-- The **actual** duct covector at our point. -/
def cov : Vec := f.D.cov f.s.x
def track : ℋ (X 3) := course f.P f.I f.s.x
def centerDir : ℋ (X 3) := (Ray.dir (g.sill.center f.L)).2

lemma foot : Foot (-a) f.P f.I f.s.x := f.visit.foot f.near

lemma L_eq : Ev (f.L = g.L f.k) := by
  unfold L Gate.L; evrw [← f.addr]; evt []; rfl

lemma mem : Ev (f.k ∈ g.slots) := by
  unfold Gate.slots Gate.v
  evrw [← f.addr]
  evt [f.has] with h
  exact Finset.mem_union.mpr (h.imp And.right And.right)

lemma here : H.Bd (-0.996) (f.s.x - g.sill.x) := by
  vdom [f.near.dist]

lemma along : Along f.s.x f.cov f.track 0 := course_along f.foot.toStrip

lemma plane : K.Bd (-a) (f.cov - g.co.tp.mv (g.L f.k).cov) := by
  apply f.near.freeze (g.label f.mem).cov.1
  evrw [← f.L_eq]
  exact (Scale.Bd.of_dom (f.channel.cov f.here).val).mono (by price)

lemma bearing : K.Bd (-a) (f.track - f.centerDir) := by
  unfold centerDir
  evrw [f.L_eq]
  have h : K.g.Dom (1 : ℋ ℝ) (len f.cov.tail) := by vdom [f.along.tail]
  exact .of_dom (f.plane.tail.dom.bearing_left h)

lemma course_close : ¬ K.Lo 0 (f.s.dir - f.track) := by
  have e : ¬ K.Lo 0 (Ray.dir (g.sill.center f.L) - gateZ f.p) := by
    unfold Gate.sill; evrw [← f.addr]
    exact Routing.seat f.p g.i f.has
  obtain ⟨d, l, h⟩ := Scale.not_lo_iff.mp e
  have u : K.Bd d (f.centerDir - (gateZ f.p).2) := h.snd
  vdom [u, l, f.ang, f.bearing]

lemma parallel {b : ℝ} (d : K.Bd b (f.s.dir - f.track)) :
    ∃ r : ℋ ℝ, K.Mag 1 r ∧ K.Bd (1 + b) (f.s.F - r • f.cov) := by
  simpa only [f.core.level, sub_zero] using
    f.s.along.parallel f.along d (by vdom [])

/-- Nominal slot momentum for the pair test. -/
def C : Vec := (g.L f.k).cov

lemma plane_wave {i : ℋ ℝ} (b : K.Bd 0 i) :
    K.Bd (1 - a) ((i * K.val) • f.cov - g.emit (i • f.C)) := by
  simp only [Gate.emit, Mat.mv_smul, smul_smul, mul_comm, ← smul_sub, C]
  vdom [b, f.plane]

/-- Approximate by emission of a real multiple of slot momentum. -/
lemma nominal : ∃ i : ℋ ℝ, ¬ K.Lo 1 (f.s.F - g.emit (i • f.C)) := by
  obtain ⟨d, l, t⟩ := Scale.not_lo_iff.mp f.course_close
  obtain ⟨r, m, b⟩ := f.parallel t
  refine ⟨r / K.val, ?_⟩
  have e := f.plane_wave (i := r / K.val) (by dominance only [m])
  have q : Ev (r / K.val * K.val = r) := .all (div_mul_cancel₀ _ K.pos.ne')
  evrw [q] at e
  vdom [b, l, e]

lemma freqF : K.Mag 1 f.s.F := by simpa [f.core.level] using f.s.mag

def res [Cur] (n : ℤ) := f.s.F - freq n • f.cov

variable {n : ℋ ℤ}

lemma openWave (m : Small n) : Open (.harmonic f.P n) f.s.x :=
  f.foot.harmonic m

lemma as_res (m : Small n) :
    Ev (f.s.r (.harmonic f.P n) = f.res n) :=
  wave_off f.foot m (.all (Eq.refl (Charge.harmonic f.P n)))

lemma magnitude (m : Small n) :
    ∃ R, mode.target - 0.001 ≤ R ∧ R ≤ 1 ∧ K.Mag R (f.res n) := by
  have lo := f.s.bad_lo f.core.sour (f.openWave m)
  evrw [f.as_res m] at lo
  have hi : K.Bd 1 (f.res n) := by
    unfold res freq; vdom [m.bd, f.freqF, f.along.mag]
  obtain ⟨R, z⟩ := hi.modt.mag lo.not_negl
  exact ⟨R, by vdom [lo, z], by vdom [hi, z], z⟩

end Tip

/-! ## The two-slot test -/

structure Switch (u v : Tip g) : Prop where
  jump : Parade u.s v.s
  slots : Ev (u.k ≠ v.k)
  tracks : Ev (u.P ≠ v.P)
  gap : PairGapAt K Nword g.recipe g.slots g.L u.k v.k

variable {u v : Tip g} {n m : ℋ ℤ}

namespace Switch
variable (h : Switch u v)
include h

lemma resonance {w : ℋ Word} (t : tightWord (mass w))
    (inpair : Ev (g.recipe.InPair u.k v.k w)) :
    ∃ n m : ℋ ℤ, Small n ∧ Small m ∧ Ev (Far.momentum g.L w =
      (m : ℝ) • v.C - (n : ℝ) • u.C) := by
  obtain ⟨n, y⟩ := Ev.exists_iff.mp inpair
  obtain ⟨m, e⟩ := Ev.exists_iff.mp y
  have z : tightWord (n.natAbs + m.natAbs) := by
    refine (t.const_mul 48).smaller ?_
    evt [e, g.clear.wf, h.slots] with e f s
    have k := f.pair_le s e.symm
    have p := f.mass_proj w
    omega

  have sn : Small n := z.smaller (.all (Nat.le_add_right ..))
  refine ⟨-n, m, by simpa [Small] using sn, z.smaller (.all (Nat.le_add_left ..)), ?_⟩
  evt [e, g.clear.resonant] with e f
  rw [← f.momentum_proj w, e, f.momentum_proj]
  simp only [Int.cast_neg, neg_smul, sub_neg_eq_add]
  rw [add_comm _ (_ • u.C)]
  simp [Far.momentum, Tip.C, eval_add, Int.cast_smul_eq_zsmul]

lemma inpair {w : ℋ Word} (t : tightWord (mass w)) (supp : Ev (w.support ⊆ g.slots))
    (shift : ¬ K.Lo 1 (v.s.F - u.s.F - g.emit (Far.momentum g.L w))) :
    Ev (g.recipe.InPair u.k v.k w) := by
  obtain ⟨i, l⟩ := u.nominal
  obtain ⟨j, r⟩ := v.nominal
  have tiny : ¬ K.Lo 0 (Far.momentum g.L w - (-i) • u.C - j • v.C) := by
    apply g.detect
    simp only [neg_smul, Gate.emit_sub, Gate.emit_neg]
    vdom! [shift, l, r]
  rcases evsplit (g.recipe.InPair u.k v.k w) with e | e
  · exact e
  exact (tiny (h.gap w (supp.and (e.and t.le)) (-i) j)).elim

/-- First transfer (at full carrier level). Pair gap lets us identify
the shift as a difference of two harmonic charges at this resolution. -/
lemma formal : ∃ n m : ℋ ℤ, Small n ∧ Small m ∧ ¬ K.Lo 1 (v.res m - u.res n) := by
  obtain ⟨q, o, f⟩ := transfer_gate h.jump u.near v.near (R := 1) (low_open _)
    (by price only [target]) (by evrw [u.s.zero]; exact u.freqF.bd)
  evrw [u.s.zero] at f
  have shift : ¬ K.Lo 1 (v.s.F - u.s.F - g.emit (Far.momentum g.L (g.word q))) := by
    unfold State.r at f
    vdom [f, v.near.letter o]

  have t := v.near.tight o
  obtain ⟨n, m, sn, sm, eq⟩ := h.resonance t (h.inpair t (v.near.supp o) shift)
  evrw [eq] at shift
  simp only [Gate.emit_sub] at shift
  refine ⟨n, m, sn, sm, ?_⟩
  unfold Tip.res freq
  vdom [shift, u.plane_wave sn.bd, v.plane_wave sm.bd]

/-- For relatively matching harmonic residuals, exit angular accuracy
controls residual size. Otherwise the residual would be nearly
parallel to the outgoing port. But it is a difference of null waves
directed along the incoming port — impossible by the three-wave test. -/
lemma angle_bound (same : K.Bd (R - dust) (v.res m - u.res n))
    (size : K.Mag R (u.res n)) (le : R ≤ 1)
    {b : ℝ} (ang : K.Bd b (v.s.dir - v.track)) :
    R ≤ 1 + b := by
  by_contra! big
  obtain ⟨r, _, f⟩ := v.parallel ang
  let z : ℋ ℝ := freq m - r
  -- Incoming harmonic minus incoming state frequency is
  -- approximately z times outgoing track.
  have tiny : ¬ K.Lo R ((freq n • u.cov - u.s.F) - z • v.cov) := by
    unfold Tip.res at same
    simp only [z, sub_smul]
    vdom [same, f, big]

  have w : Along v.s.x (z • v.cov) v.track R := by
    unfold Tip.res at size
    exact v.along.smul (by vdom [size, tiny, v.along.mag]) (.all rfl)
  have null : Ev ((B u.s.x).bil (freq n • u.cov) (freq n • u.cov) = 0) := by
    evt [u.along.null] with h
    simp [Mat.bil_smul_left, Mat.bil_smul_right, h]
  obtain ⟨c, lt, e⟩ := Scale.not_lo_iff.mp tiny
  have angle := (u.s.along.three w null (u.core.level.symm ▸ le)
    (k := max (c - R) (-a) / 2) (by price only [lt])
    (by vdom [u.near.metric_delta v.near]) (by vdom [e])).1

  have eq := course_unique u.foot.toStrip v.foot.toStrip le_rfl (by price)
    (u.near.sep v.near)
  have close : ¬ K.Lo 0 (u.track - v.track) := by vdom [angle, lt, u.course_close]
  exact Ev.not_iff.mp h.tracks (eq close).1

end Switch

/-- Reading a harmonic residual at exponent R (strictly below
carrier level). -/
structure Read (f : Tip g) (R : ℝ) where
  n : ℋ ℤ
  size : K.Mag R (f.res n)
  floor : mode.target - 0.001 ≤ R
  lt : R < 1

/-- Two readings agreeing to relative accuracy, with exit angle test. -/
structure Pass (u v : Tip g) (R : ℝ) where
  left : Read u R
  right : Read v R
  same : K.Bd (R - dust) (v.res right.n - u.res left.n)
  cap {b : ℝ} (ang : K.Bd b (v.s.dir - v.track)) : R ≤ 1 + b

/-- Second transfer (at residual level) gives a pass. -/
lemma Switch.pass (h : Switch u v) : ∃ R, Nonempty (Pass u v R) := by
  obtain ⟨n, m, sn, sm, rough⟩ := h.formal
  obtain ⟨R, low, hi, size⟩ := u.magnitude sn
  obtain ⟨q, o, e⟩ := transfer_gate h.jump u.near v.near (u.openWave sn) low
    (by evrw [u.as_res sn]; exact size.bd)
  evrw [u.as_res sn] at e
  have eq := o.unique (v.openWave sm) (by
    evrw [← v.as_res sm] at rough
    unfold State.r at e rough
    vdom [e, rough, hi])
  evrw [eq, v.as_res sm] at e
  have lt : R < 1 := by
    obtain ⟨b, l, d⟩ := Scale.not_lo_iff.mp v.course_close
    price only [l, h.angle_bound e size hi d]
  have also : K.Mag R (v.res m) := by vdom [e, size]
  exact ⟨R, ⟨⟨⟨n, size, low, lt⟩, ⟨m, also, low, lt⟩, e, h.angle_bound e size hi⟩⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Sea
