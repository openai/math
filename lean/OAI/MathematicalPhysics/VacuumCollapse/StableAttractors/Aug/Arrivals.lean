module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Game
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Mix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TangencyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Seam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DataJet.PolyWindow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement

/-!
# Automatic regularity on the seam and nearby periodic solutions

Recall that at an off-shell kit we have two ways of reading data:
low but direct (snapshots of the trial), and high (prediction from
paralinearization). At a captured periodic solution the two ways
agree for a suitable data input. The motion of these data on the
slab in the prediction has a compact-remainder structure, and at
the far end must recover the same data.

To deploy this we work on the full coupled setup (with force budget
high enough) and in this setting speak of an `Arrival`. This covers
periodic solutions at low regularity, with data on the seam, that
agree on the slab with some trial (kit on the monad, trial solving).
The main steps/results:

* `Engine.Arrival.seam`, high regularity of the seam;
* `Engine.Arrival.upgrade`, spacetime regularity recovery;
* `Engine.Full.close`, passed gluing for closed data at a trial,
  produces an actual Guest;
* `PolyHost.prepare` and `Venue.transfer`, automatically high and
  automatically robust.

Preparation and transfer are exported
for use as part of the slab interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
noncomputable section

open StableAttractors.Extensions

open Source (Config)
open _root_.Filter Topology Set Scale

variable {c : Config} {K : Scale} {s : Stage} {k : ℕ}

/-! ## Supporting results on periodic solutions and monitoring -/

public section Support

namespace Play

/-! ### Low regularity -/

variable {p q : Play c}

private theorem Chime.trans {I} {r : Play c} (hp : Chime s I p q) (hq : Chime s I q r) :
    Chime s I p r :=
  ⟨hp.left, hq.right, hp.feed.trans hq.feed, hp.slots.trans hq.slots, hp.G.trans hq.G⟩

private theorem Chime.reg {I} (h : Chime s I p q) (hq : q.Reg I k q.path) :
    p.Reg I k q.path :=
  ⟨hq.slots, h.lab.symm ▸ hq.g⟩

/-- Periodic solutions at low regularity. -/
structure Loop (s : Stage) (p : Play c) : Prop where
  stage : p.toStage = s
  valid : s.Valid
  feed : p.feed.Good c
  sol : p.Sol univ
  per : p.Periodic
  reg : p.Reg univ (4*c.W) p.path

theorem Solves.looped [c.Ready] (h : p.Solves) (hs : p.toStage = s)
    (hv : s.Valid) (hg : p.feed.Good c) :
    Loop s p :=
  ⟨hs, hv, hg, h.sol, h.periodic, h.reg.lower (by costs c [])⟩

namespace Loop

variable (h : Loop s p) {a t : ℝ}
include h

private theorem right : p.Valid := h.stage.symm ▸ h.valid

private theorem restrict (I) : p.Sol I := h.sol.mono (subset_univ _)

private theorem clear (a) : Clear s a (4*c.W) p :=
  ⟨h.stage, h.valid, (h.restrict _).ok, h.reg.mono (subset_univ _)⟩

private theorem agree [c.Ready] (hs : Chime s (Icc a (a+s.L)) p q) (hq : Clear s a k q)
    (hk : c.W ≤ k) (ht : t ∈ Icc a (a+s.L)) :
    Snap.Agree (s.slice t) (p.snap t).ofReal (q.snap t).ofReal := by
  have e := (h.restrict _).snap h.right h.feed hq.lt
    (hs.right.trans hs.left.symm) hs.feed.symm hs.same
    (hs.reg (hq.lower hk).reg) ht
  rw [h.stage] at e
  exact Snap.agree_real.mpr e

private theorem charts : p.Charts (4*c.W : ℕ) :=
  ⟨fun _ => h.sol.ok.pose _ trivial, fun _ => (h.reg.slots _ trivial).fst.fst,
   fun _ => congrArg Source.Slots.pose (h.per.slots _)⟩

theorem slots : Function.Periodic p.slots s.L := h.stage ▸ h.per.slots

theorem snap [c.Ready] : Function.Periodic p.snap s.L :=
  h.stage ▸ h.per.snap h.right h.feed

theorem state [c.Ready] : Function.Periodic p.state s.L := by
  intro x
  unfold Play.state Stage.encode Stage.project
  rw [h.stage, h.snap, h.valid.echo]

theorem data [c.Ready] : Function.Periodic (p.HasData k) s.L := by
  intro x
  unfold HasData
  rw [h.stage, h.snap, h.valid.echo]

private theorem phi (x) : p.phi (x + X.cons s.L 0) = p.phi x + X.cons s.L 0 :=
  h.stage ▸ h.charts.phi_shift_one x

theorem G : Cyl.Periodic p.G s.L := by
  intro x
  rw [Play.G, Function.comp_apply, h.phi, ← h.stage]
  exact h.per.g _

private theorem ray_jet (w : List (Fin 4)) :
    Function.Periodic (fun t => pds w p.g (p.ray t)) s.L := by
  intro x
  dsimp only
  rw [← h.stage, h.charts.ray_shift_one, Function.Periodic.pds h.per.g w]

private theorem align : Cyl.Periodic p.aligned s.L := by
  intro x
  change Mat.pull (ER.unpack (p.G _)) (jac _ _) = Mat.pull (ER.unpack (p.G _)) (jac _ _)
  unfold jac
  rw [h.G, ← fderiv_comp_add_right, funext h.phi, fderiv_add_const]

private theorem spatial : Function.Periodic (fun t => p.aligned ∘ X.cons t) s.L := by
  intro x
  funext y
  dsimp only [Function.comp_apply]
  simpa only [← X.cons_add, add_zero] using h.align (X.cons x y)

theorem trace_block (hk : k ≤ 4*c.W) :
    Reports (p.trace s s.block k) p.G p.slots := by
  rw [show s.block = Icc 0 (0 + s.L) by rw [zero_add]; rfl]
  exact ((h.clear 0).lower hk).trace

/-- Agreement of one-block records and feed suffices: the plays are twins. -/
theorem twin (hq : Loop s q) (hf : p.feed = q.feed)
    (he : p.trace s s.block (4*c.W) = q.trace s s.block (4*c.W)) :
    p.Twin q := by
  have a := h.trace_block le_rfl
  have b := hq.trace_block le_rfl
  rw [he] at a
  refine Twin.iff.mpr ⟨h.stage.trans hq.stage.symm, hf, ?_, ?_⟩
  · funext t
    obtain ⟨m, hm⟩ := h.valid.roll_time t
    rw [← h.slots.zsmul m t, ← hq.slots.zsmul m t]
    exact (a.slots.val.symm.trans b.slots.val) hm
  · intro x hx
    rw [h.stage] at hx
    obtain ⟨m, hm⟩ := h.valid.roll_event hx
    rw [← Function.Periodic.zsmul h.G m x, ← Function.Periodic.zsmul hq.G m x]
    exact (a.field.val.symm.trans b.field.val) hm

end Loop

/-! ### Prepared data -/

/-- The play has arrived with high data prepared. -/
structure Rolls (s : Stage) (q : Play c) : Prop extends q.Host where
  scene : q.toStage = s
  hasData (t : ℝ) : q.HasData (high c) t

namespace Rolls
variable [c.Ready] (h : Rolls s q) (t : ℝ)
include h

theorem looped : Loop s q :=
  h.solves.looped h.scene (by rw [← h.scene]; exact h.stage) h.feed

theorem holds : q.Holds (high c) t (q.snap t).ofReal (q.state t) :=
  (h.hasData t).holds h.stage (by costs c [])

theorem real : (q.state t).Real := (h.holds t).real h.stage (by costs c [])

theorem has (hk : k ≤ high c) : (q.state t).Has k :=
  ((h.holds t).lower hk).has

theorem slots : Desk.re (q.state t).slots = q.slots t :=
  ((Snap.agree_decode (h.holds t).has (h.real t) (by costs c [])).mp (h.holds t).agree).1.symm

end Rolls

/-! ### Log interpolation with a spare derivative -/

/-- Compatibility of lower logs with the same data. -/
@[expose] def Logged (p : Play c) (s : Stage) : Prop :=
  ∀ ⦃j⦄, j ≤ mid c → Reports (p.trace s univ j) p.G p.slots

theorem Solves.logged (h : p.Solves) (he : p.toStage = s) (hs : s.Valid) :
    p.Logged s := by subst s; exact fun _ => h.trace hs

theorem Logged.diff (hp : p.Logged s) (hq : q.Logged s) (hk : k ≤ mid c) :
    EqOn (p.trace s univ k - q.trace s univ k).1.val (p.G - q.G) (s.slab univ) ∧
    EqOn (p.trace s univ k - q.trace s univ k).2.val (p.slots - q.slots) univ :=
  ⟨fun _ hx => congrArg₂ (· - ·) ((hp hk).field.val hx) ((hq hk).field.val hx),
   fun _ hx => congrArg₂ (· - ·) ((hp hk).slots.val hx) ((hq hk).slots.val hx)⟩

theorem negl_monitor [c.Ready] (hs : s.Valid) {p q : ℋ (Play c)}
    (hp : Ev (p.Logged s)) (hq : Ev (q.Logged s))
    (hm : K.Modt (p.trace s univ (mid c) - q.trace s univ (mid c)))
    (hg : ∀ x : ℋ (X 4), Ev (x ∈ s.D) → K.Negl (p.G x - q.G x))
    (hz : ∀ t : ℋ ℝ, K.Negl (p.slots t - q.slots t)) :
    K.Negl (p.monitor s - q.monitor s) := by
  have lt : watch c < mid c := by costs c []
  refine (negl_ck_interp lt hm.fst ?_ ?_ ?_).prodMk (negl_ck_interp lt hm.snd ?_ ?_ ?_)
  · obtain ⟨δ, hd, hc⟩ := hs.cones
    exact ⟨δ, hd, Ev.all (by rw [s.slab_univ]; exact hc.common)⟩
  · intro x hx
    have hx := hx.mono fun h => interior_subset h
    refine (hg x (hx.mono fun h => h.1)).congr ?_
    evt [hp, hq, hx]
    exact ((hp.diff hq le_rfl).1 hx).symm
  · evt [hp, hq]
    exact ((hp.diff hq lt.le).1.trans (hp.diff hq le_rfl).1.symm).mono interior_subset
  · exact ⟨1, one_pos, Ev.all (fun _ =>
      ⟨0, by simp, by rintro _ rfl; simp [InwardAt]⟩)⟩
  · intro t _
    refine (hz t).congr ?_
    evt [hp, hq]
    exact ((hp.diff hq le_rfl).2 trivial).symm
  · evt [hp, hq]
    exact ((hp.diff hq lt.le).2.trans (hp.diff hq le_rfl).2.symm).mono interior_subset

end Play

end Support

variable {g : Game c} {Q : Film}

/-! ## Capturing periodic solutions

A solution on a trial slab can agree with a periodic solution; for
example, this occurs for trials generated by such solutions. We refer
to their relationship simply as `Echo`.
-/

namespace Engine

section
variable (e : Engine g Q)

structure Echo (u : g.Kit) (q : Play c) : Prop extends e.StageSet u where
  looped : Play.Loop g.s q
  same : Play.Chime g.s e.I q (e.F u)
  happy : e.Happy u

variable [c.Ready] {e} {u : g.Kit} {q : Play c}

theorem StageSet.echo (h : e.StageSet u) (hq : g.Match e.p e.a u q)
    (hf : g.free → q = e.p) (hb : q.feed.Good c) :
    e.Echo u q :=
  ⟨h, hq.2.1.looped hq.1 h.valid hb, h.chime q hq, h.happy_match hq hf⟩

namespace Echo
variable (h : e.Echo u q) {t : ℝ}
include h

theorem agree (ht : t ∈ e.I) : Snap.Agree (g.s.slice t) (q.snap t).ofReal ((e.F u).snap t).ofReal :=
  h.looped.agree h.same h.clear (by costs c []) ht

theorem exact_data {w : State c} (ht : t ∈ e.I) (hk : 5 ≤ k)
    (hw : g.s.Holds k t ((e.F u).snap t).ofReal w) :
    q.HasData k t ∧ q.state t = w := by
  have hw := hw.congr (h.agree ht).symm
  rw [← h.looped.stage] at hw
  exact ⟨hw.hasC, hw.encode_eq h.looped.right hk⟩

theorem read (ht : t ∈ e.I) : q.state t = e.direct u t :=
  (h.exact_data ht (by decide) (h.direct_holds ht)).2

theorem starts : e.Starts u (q.state e.a) :=
  h.read h.first ▸ (h.direct_holds h.first).agree

theorem predict (hq : (q.state e.a).Has k) (hk : 21 ≤ k) (hl : k ≤ g.cap)
    (ht : t ∈ e.I) :
    q.HasData k t ∧ q.state t = e.predict u t (q.state e.a) :=
  have hr := h.read h.first ▸ (h.direct_holds h.first).real h.valid (by decide)
  h.exact_data ht ((by decide : 5 ≤ 21).trans hk)
    (h.predict_holds h.happy h.starts hr hq hk hl ht)

end Echo
end

/-! ## Arrivals at full budget

These include any periodic candidate near the anchor (given a box
containing the input support), the anchor itself obviously, and also
the output of closing a seam through a trial.

We have to prove high estimates even for arrivals not initially
controlled in high regularity or seam norms.
-/

/-- Full setup for the periodic (unfrozen) problem. -/
structure Full (K : Scale) (e : ℋ (Engine g Q)) : Prop extends SetUp K e where
  coupled : g.free = false
  full : g.h = forceReg c

structure Arrival (K : Scale) (e : ℋ (Engine g Q)) (u : ℋ g.Kit) (q : ℋ (Play c)) : Prop
    extends Full K e where
  negl : K.Negl (u-e.center)
  echo : Ev (e.Echo u q)
  data : Ev (q.HasData (c.r+1) 0)

variable {e : ℋ (Engine g Q)} {u : ℋ g.Kit} {q : ℋ (Play c)}

namespace Full

variable (h : Full K e)
include h

theorem zero : Ev (e.a = 0) := h.origin h.coupled
theorem block : Ev (e.I = g.s.block) := by
  evt [h.zero] with hz
  rw [I, Game.I, hz, zero_add]; rfl

theorem end_mem : Ev (g.s.L ∈ e.I) := h.last h.zero

theorem roll_time (t : ℋ ℝ) :
    ∃ m : ℋ ℤ, Ev (t + m • g.s.L ∈ e.I) := by
  suffices Ev (∃ m : ℤ, t + m • g.s.L ∈ e.I) from Ev.exists_iff.mp this
  evt [h.block] with b
  rw [b]
  exact h.valid.roll_time t

theorem roll_event {x : ℋ (X 4)} (hx : Ev (x ∈ g.s.D)) :
    ∃ m : ℋ ℤ, Ev (x + m • X.cons g.s.L 0 ∈ e.D) := by
  suffices Ev (∃ m : ℤ, x + m • X.cons g.s.L 0 ∈ e.D) from Ev.exists_iff.mp this
  evt [h.block, hx] with b hx
  rw [D, b]
  exact h.valid.roll_event hx

theorem good_trial (hu : K.Negl (u-e.center)) :
    Ev ((e.F u).feed.Good c) :=
  h.good_feed (Scale.negl_sub_origin.mp hu.fst) h.full

variable [c.Ready]

theorem cap : high c ≤ g.cap := by unfold Game.cap; costs c [h.full]

theorem arrival (hu : K.Negl (u-e.center))
    (hq : Ev q.Candidate) (hm : Ev (g.Match e.p e.a u q)) :
    Arrival K e u q := by
  refine ⟨h, hu, ?_, hq.mono fun h => h.data⟩
  evt [h.stageSet hu, h.good_trial hu, hm] with hs hg hm
  exact hs.echo hm (by simp [h.coupled]) ((hs.chime q hm).feed.symm ▸ hg)

theorem anchor : Arrival K e e.center e.p :=
  h.arrival .refl h.candidate h.match_kit

end Full

namespace Arrival

-- Q suffix to distinguish properties of q from those of the anchor.

variable (h : Arrival K e u q) {t : ℋ ℝ} {x : ℋ (X 4)}
include h

theorem looped : Ev (Play.Loop g.s q) := h.echo.mono fun h => h.looped
theorem sceneQ : Ev (q.toStage = g.s) := h.looped.mono fun h => h.stage
theorem same : Ev (Play.Chime g.s e.I q (e.F u)) := h.echo.mono fun h => h.same
theorem entry : Ev (q.feed = g.feed e.p u.1) := h.echo.mono fun h => h.same.feed
theorem mic : K.Negl u.1 := negl_sub_origin.mp h.negl.fst

theorem tweak : Tweak K e.p g.move q.feed :=
  h.toVenue.tweak h.box h.full.ge h.mic h.entry

theorem logged (hq : Ev q.Solves) : Ev (q.Logged g.s) :=
  h.sceneQ.mp (hq.mono fun hq he => hq.logged he h.valid)

variable [c.Ready]

theorem read (ht : Ev (t ∈ e.I)) :
    Ev (q.state t = e.direct u t) :=
  ht.mp (h.echo.mono fun h => h.read)

/-! ### High data -/

/-- Automatic seam estimate. -/
theorem seam : Mild K (level c) (high c) (q.state e.a) := by
  have low := (h.direct_mild h.negl h.first).congr ((h.read h.first).mono Eq.symm)
  have mem : Ev ((q.state e.a).Has (c.r+1)) := by
    evt [h.data, h.zero, h.looped] with hd hz hs
    rw [hz]
    exact (hd.holds hs.right (by costs c [])).has
  have le : c.r+1 ≤ high c := by costs c []
  refine (h.contract h.zero h.negl ⟨le_rfl, le⟩).boost
    (h.contract h.zero h.negl ⟨le, le_rfl⟩) le mem (low.lower (by decide)) ?_
  apply (h.predict_mild h.negl h.end_mem .zero (by costs c []) h.cap).congr
  evt [h.echo, mem, h.end_mem, h.zero] with he mem ht hz
  have l := le.trans h.cap
  have hp := (he.predict mem (by costs c []) l ht).2
  have heq := he.predict_add ((level c).has_zero _) mem l ht
  rw [add_zero, ← hp] at heq
  have hs := he.looped.state 0
  rw [zero_add, heq, ← hz] at hs
  exact (sub_eq_of_eq_add' hs.symm).symm

theorem high_state (t : ℋ ℝ) :
    Ev (q.HasData (high c) t) ∧ Mild K (level c) (high c) (q.state t) := by
  obtain ⟨m, ht⟩ := h.roll_time t
  have hp : Ev (q.HasData (high c) t ∧
      q.state t = e.predict u (t + m • g.s.L) (q.state e.a)) := by
    evt [h.echo, h.seam.has, ht] with he hm ht
    have hp := he.predict hm (by costs c []) h.cap ht
    rwa [he.looped.data.zsmul m, he.looped.state.zsmul m] at hp
  exact ⟨hp.mono And.left, (h.predict_mild h.negl ht h.seam (by costs c []) h.cap).congr
    (hp.mono fun h => h.2.symm)⟩

theorem all_data : Ev (∀ t, q.HasData (high c) t) :=
  Ev.forall_iff.mpr fun t => (h.high_state t).1

theorem tiny (t : ℋ ℝ) : Tiny K (level c) (high c - 1) (q.state t - e.p.state t) := by
  obtain ⟨m, ht⟩ := h.roll_time t
  refine ((h.direct_tiny h.negl ht).congr ?_).raise
    ((h.high_state t).2.sub (h.anchor.high_state t).2) (by costs c [])
  evt [h.read ht, h.anchor.read ht, h.looped, h.anchor.looped] with hq hp sq sp
  rw [← hq, ← hp, sq.state.zsmul m, sp.state.zsmul m]

/-! ### Preparing raw recovery -/

theorem buffered : ∃ d > 0, Ev (q.Buffer d) := by
  obtain ⟨d, hd, b⟩ := h.buffering h.zero
  refine ⟨d, hd, ?_⟩
  evt [h.same, h.block, b _ h.negl] with he hb bb
  exact bb.of_chime (hb ▸ he.symm)

theorem settingsQ : Ev q.Settings := by
  obtain ⟨d, hd, b⟩ := h.buffered
  evt [b, h.settings, h.stage, h.sceneQ] with b hs he hq
  exact hs.of_buffer (hq.trans he.symm) hd.le b

theorem slots_negl (r : ℋ ℝ) : K.Negl (q.slots r - e.p.slots r) := by
  obtain ⟨m, ht⟩ := h.roll_time r
  apply ((h.poly_slots _ ht).fix_right.negl (by costs c []) h.negl).congr
  evt [ht, h.echo, h.anchor.echo] with ht hq hp
  rw [← hq.same.slots ht, ← hp.same.slots ht,
    hq.looped.slots.zsmul m, hp.looped.slots.zsmul m]

theorem metric_negl (hx : Ev (x ∈ g.s.D)) : K.Negl (q.G x - e.p.G x) := by
  obtain ⟨m, hy⟩ := h.roll_event hx
  have f := h.poly_G (hy.mono fun h => h.2)
  apply (f.fix_right.negl (by costs c []) h.negl).congr
  evt [hy, h.echo, h.anchor.echo] with hy hq hp
  rw [← hq.same.G hy, ← hp.same.G hy,
    Function.Periodic.zsmul hq.looped.G m, Function.Periodic.zsmul hp.looped.G m]

theorem ray_trial (ht : Ev (t ∈ e.I)) (w : List (Fin 4)) (hw : w.length ≤ 3*c.W) :
    Ev (pds w q.g (q.ray t) = pds w (e.F u).g ((e.F u).ray t)) := by
  evt [ht, h.echo] with ht he
  have hr : q.ray t = (e.F u).ray t := he.same.phi ht
  have hc := he.looped.clear e.a
  rw [← hr]
  exact (he.same.g_jet hc (he.clear.lower (by costs c []))
    (hc.mem_lab ⟨h.valid.ray t, ht⟩)).jets w (by costs c [hw])

theorem ray_negl_local (ht : Ev (t ∈ e.I)) (w : List (Fin 4))
    (hw : w.length ≤ 3*c.W) :
    K.Negl (pds w q.g (q.ray t) - pds w e.p.g (e.p.ray t)) := by
  have hr := (h.poly_ray ht).fix_right.negl (by costs c []) h.negl
  apply (((h.poly_g_ray ht).pds_right w (m := 1) (by costs c [hw])).negl
    (y := (u, (e.F u).ray t)) le_rfl (h.negl.prodMk hr)).congr
  evt [h.ray_trial ht w hw, h.anchor.ray_trial ht w hw] with hq hp
  rw [hq, hp]

theorem rayQ (t : ℋ ℝ) (w : List (Fin 4)) (hw : w.length ≤ 3*c.W) :
    ordinary.Dom (pds w q.g (q.ray t)) 1 := by
  obtain ⟨m, ht⟩ := h.roll_time t
  obtain ⟨_, hc⟩ := (h.ray _ w hw).exists_cv
  have hy := cv_transfer hc (h.ray_negl_local ht w hw)
  exact (hy.congr_ev (h.looped.mono fun he => (he.ray_jet w).zsmul m t)).dom

theorem polyWindow : DataJet.PolyWindow K g.s q (high c) where
  valid := h.valid
  stage := h.sceneQ
  period := h.looped.mono fun h => h.per
  settings := h.settingsQ
  feed := h.looped.mono fun h => h.feed
  sol := h.looped.mono fun h => h.sol
  rates := by
    obtain ⟨_, hc, hg⟩ := h.cv_rates h.mic
    exact ⟨_, hc.congr_ev (h.entry.mono fun h => congrArg Feed.rates h.symm), hg⟩
  metric x hx := let ⟨_, hc, hg⟩ := h.metric _ hx; ⟨_, cv_transfer hc (h.metric_negl hx), hg⟩
  slots t := let ⟨_, hc, hg⟩ := h.slots t; ⟨_, cv_transfer hc (h.slots_negl t), hg⟩
  ray t w hw := h.rayQ t w (by costs c [hw])
  inputs := by
    obtain ⟨_, _, b, m, i⟩ := h.feed_bounds
    refine ⟨_, _, b, m.add h.mic.norm.modt, ?_⟩
    evt [h.entry, i] with he i
    rw [he, ← h.full]; exact i u.1
  high t := by
    refine ⟨_, ?_, (h.high_state t).2.norm⟩
    evt [h.all_data, h.looped] with hd he
    have hh := (hd t).holds he.right (by costs c [])
    exact ⟨hh.agree, hh.has⟩

/-! ### Monitoring and spacetime upgrade -/

section Bound

variable {L : Scale} (boost : L.Bd 0 K.val)
include boost

theorem lab_bound (hx : Ev (x ∈ q.domain)) :
    L.g.Sym (mid c) q.polish x 1 1 :=
  (h.polyWindow.basic boost (by costs c []) hx).lower (by costs c [])

theorem slot_bound (t : ℋ ℝ) : L.g.Sym (mid c) q.slots t 1 1 :=
  (h.polyWindow.slot_edge boost (by costs c []) t).lower (by costs c [])

/-- Same bound for the aligned metric; we only need interior jets. -/
theorem G_bound (hx : Ev (x ∈ interior (g.s.slab univ))) :
    L.g.Sym (mid c) q.G x 1 1 := by
  obtain ⟨_, cv, hv⟩ := h.polyWindow.slots (x 0)
  have phi : L.g.Drift (mid c) q.phi x 1 1 :=
    (Source.chart_drift (h.slot_bound boost _).fst.fst
      (Cv.safe cv.fst_nhds.fst_nhds (Source.Pose.isOpen_valid.mem_nhds hv))).1
  have mem : Ev (MapsTo q.phi (g.s.slab univ) q.domain) := by
    evt [h.sceneQ] with he
    rw [← he]
    exact fun z hz => ⟨z, hz.1, rfl⟩
  have hz := hx.mp (mem.mono fun m hx => m (interior_subset hx))
  refine ((h.lab_bound boost hz).comp phi.fits_one).congr ?_
  evt [hx, h.polyWindow.extension_props, mem] with hx he m
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using (he.1 (m hy)).symm

end Bound

/-- Upgrade to ambient mid regularity by changing only extensions. -/
theorem upgrade : Ev (∃ r, e.Echo u r ∧ r.Solves) := by
  obtain ⟨_, b, _⟩ := K.exists_bigger (fun _ => True) (.const _) (by simp)
  have rg : Ev (COn (mid c) q.polish q.domain) :=
    Ev.forall_imp.mpr fun _ hx => (h.lab_bound b hx).uc.ev_nat
  have rs : Ev (∀ t, CAt (mid c) q.slots t) :=
    Ev.forall_iff.mpr fun t => (h.slot_bound b t).uc.ev_nat
  evt [rg, rs, h.echo, h.polyWindow.extension_props, h.settingsQ] with rg rs he ext sett
  have l := he.looped
  let r := q.withVars q.feed (q.polish, q.slots)
  have per : r.Periodic := ⟨l.per.slots, ext.2.1, l.per.force⟩
  have reg : q.Reg univ (mid c) r.path :=
    ⟨fun t _ => rs t, fun _ hy => rg _ (q.lab_univ.le hy)⟩
  have same : q.Same univ q.path r.path :=
    ⟨fun _ _ => rfl, fun _ hy => (ext.1 (q.lab_univ.le hy)).symm⟩
  have hs : r.Solves :=
    ⟨per, (l.restrict _).glued l.right sett l.feed (same.mono (subset_univ _))
      ((reg.mono (subset_univ _)).lower (by costs c [])) per, reg.slots, reg.g⟩
  have ch : Play.Chime g.s e.I q r :=
    .of_same l.stage l.stage rfl (same.mono (subset_univ _))
  exact ⟨r, ⟨he.toStageSet, hs.looped l.stage h.valid l.feed, ch.symm.trans he.same, he.happy⟩, hs⟩

section Guest

variable (hq : Ev q.Solves)
include hq

theorem monitor_mod (hk : k ≤ mid c) : K.Modt (q.trace g.s univ k) := by
  have rep := (h.logged hq).mono fun log => log hk
  refine (modt_ck fun w hw x hx => ?_).prodMk (modt_ck fun w hw t _ => ?_)
  · have m : K.Modt (pds w q.G x) := modt_iff.mpr fun _ b => Bd.zero_iff.mpr
      ((h.G_bound b hx).bound_one w (Nat.cast_le.mpr (hw.trans hk)))
    exact m.congr (hx.mp (rep.mono fun r hx => (r.field.jet w hw (interior_subset hx)).symm))
  · have m : K.Modt (pds w q.slots t) := modt_iff.mpr fun _ b => Bd.zero_iff.mpr
      ((h.slot_bound b t).bound_one w (Nat.cast_le.mpr (hw.trans hk)))
    exact m.congr (rep.mono fun r => (r.slots.jet w hw trivial).symm)

theorem path_negl : K.Negl (e.p.delta q) := by
  have hh := Play.negl_monitor h.valid (h.logged hq) (h.anchor.logged h.solved)
    ((h.monitor_mod hq le_rfl).sub (h.anchor.monitor_mod h.solved le_rfl))
    (fun _ => h.metric_negl) h.slots_negl
  apply hh.norm.congr
  evt [h.stage] with he
  rw [Play.delta, he, ← dist_eq_norm, dist_comm]

theorem guest : Guest K e.p g.move q where
  stage := (h.sceneQ.and h.stage).mono fun h => h.1.trans h.2.symm
  candidate := (hq.and h.data).mono fun h => ⟨h.1, h.2⟩
  path := h.path_negl hq
  toTweak := h.tweak

end Guest

/-! ### Persistence of wave hypotheses -/

theorem unchanged (hq : Ev q.Solves) (hm : Ev (g.Match e.p e.a u q)) :
    Unchanged K g.s e.p.alignedEqn q.alignedEqn := by
  have hp := safe_wave h.valid h.stage h.settings h.solved
  have hs := safe_wave h.valid h.sceneQ h.settingsQ hq
  refine Amendment.by_jets h.base_reg (hs.mono fun h => h.2.1) fun x hx w hw => ?_
  obtain ⟨m, hy⟩ := h.roll_event hx
  apply (h.eqn_negl h.negl hy hw).congr
  evt [h.eqn_match h.negl, hm, hp, hs, hy] with he hm hp hq hy
  have ej := he _ hm (by simp [h.coupled]) hq.2.1 _ hy
  rw [ej.jets w (by exact_mod_cast hw), (Function.Periodic.pds hq.1 w).zsmul m,
    (Function.Periodic.pds hp.1 w).zsmul m]

theorem spatial_small {r : ℋ ℝ} (hr : K.Modt r⁻¹) (hp : Ev (0 < r)) :
    Ev (∀ t, ∀ w : List (Fin 3), w.length ≤ c.N + 20 → ∀ y ∈ g.s.slice t,
        ‖pds w (q.aligned ∘ X.cons t) y - pds w (e.p.aligned ∘ X.cons t) y‖ < r) := by
  refine Ev.forall_iff.mpr fun t => ?_
  obtain ⟨m, ht⟩ := h.roll_time t
  evt [ht, h.aligned_small h.negl hr hp, h.echo, h.anchor.looped] with ht hs he hp
  have pe := hp.spatial.zsmul m t
  have qe := he.looped.spatial.zsmul m t
  rw [← pe, ← qe, ← h.valid.echo.zsmul m t]
  intro w hw y hy
  have hc : CAt w.length (X.cons (t + m • g.s.L)) y :=
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  rw [((he.same.aligned_jet (he.looped.clear _) (he.clear.lower (by costs c []))
    (by costs c [hw]) (x := X.cons _ y) ⟨hy, ht⟩).pre hc).jets w le_rfl]
  exact hs _ ht _ hw _ hy

theorem marginQ (m : Bool) (hm : g.move = false → m = false) :
    Margin K q m := by
  obtain ⟨δ, hδ, hg⟩ := h.margin
  have hi : K.Modt (δ/2)⁻¹ := (((K.const_bd (2:ℝ)).modt).mul hδ).congr (Ev.all (by
    intro _; rw [inv_div, div_eq_mul_inv]))
  refine ⟨_, hi, ?_⟩
  evt [hg, h.spatial_small hi (hg.mono fun h => half_pos h.1),
    h.stage, h.sceneQ, h.tweak.speed] with hg hs hp hq hv
  have gg := hg.2
  unfold Play.Guard at gg ⊢
  rw [hp] at gg
  rw [hq]
  refine ⟨half_pos hg.1, fun t x hd hr ho hx hder he => gg t x hd
    (fun h => (hr (hm h)).trans (hv h)) ho hx hder ?_⟩
  intro w hw y hy
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    (add_lt_add (he w hw y hy) (hs t w hw y hy))).trans_eq (add_halves _)

theorem venueQ (hq : Ev q.Solves) (hm : Ev (g.Match e.p e.a u q)) :
    Venue K g.s q g.move :=
  { h.polyWindow with
    candidate := (h.guest hq).candidate
    ray := h.rayQ
    monitor := h.monitor_mod hq watch_le_mid
    channels := by
      obtain ⟨d, hd, b⟩ := h.buffered
      refine ⟨d, hd, ?_⟩
      evt [h.sceneQ, b] with he b
      rw [← he]; exact b
    out := h.marginQ _ (fun _ => rfl)
    margin := h.marginQ _ id
    wave := (h.unchanged hq hm).persist h.wave }

end Arrival

/-! ## Closing a trial -/

variable [c.Ready]

/-- Close if a prescribed initial state agrees at both ends and
is canonical with seam regularity. Verified later by prediction. -/
theorem Full.close (h : Full K e) (glue : Game.Glue c)
    (hu : K.Negl (u-e.center)) (hf : Ev (Cyl.Periodic (u.1.send g.move).force g.s.L))
    {w : ℋ (State c)} (hp : Ev (e.Happy u ∧ e.Starts u w))
    (hh : Ev (g.s.Holds (c.r+1) g.s.L ((e.F u).snap g.s.L).ofReal w)) :
    ∃ q : ℋ (Play c), Guest K e.p g.move q ∧ Ev (q.feed = g.feed e.p u.1)
        ∧ Ev (q.state e.a = w) := by
  -- Close through endpoint agreement.
  have ha : Ev (∃ q, e.Echo u q) := by
    evt [h.stageSet hu, h.settings_trial h.zero hu, h.good_trial hu, h.stage, h.solved,
      h.block, h.zero, hp, hh, hf] with hs hset hg hst hsol hb hz hp hh hf
    have hsnap : Snap.Agree (g.s.slice 0) ((e.F u).snap 0) ((e.F u).snap g.s.L) := by
      have hi := hp.2
      unfold Starts at hi
      rw [hz] at hi
      have ej := hh.agree
      rw [show g.s.slice g.s.L = _ by simpa only [zero_add] using h.valid.echo 0] at ej
      exact Snap.agree_real.mp (hi.trans ej.symm)
    have per : Cyl.Periodic (e.F u).force g.s.L := by
      have pq := hsol.periodic.force
      rw [hst] at pq
      exact Function.Periodic.add pq hf
    have b := hs.clear.stage
    have th := glue (e.F u)
    rw [b, ← hb] at th
    obtain ⟨x, same, per, sol, reg⟩ := th (hs.sol hp.1 h.coupled) h.valid hset hg
      (hs.clear.lower (by costs c [])).reg per hsnap
    exact ⟨(e.F u).withVars (e.F u).feed x, hs, ⟨b, h.valid, hg, sol, per, reg⟩,
      .symm (.of_same b b rfl same), hp.1⟩

  -- Read the last endpoint into **any** of these solutions.
  have exact_data {q : ℋ (Play c)} (hq : Ev (e.Echo u q)) :
      Ev (q.HasData (c.r+1) 0 ∧ q.state e.a = w) := by
    evt [hq, hh, h.end_mem, h.zero] with hq hh ht hz
    have ed := hq.exact_data ht (by costs c []) hh
    rw [← zero_add g.s.L, hq.looped.state, hq.looped.data] at ed
    exact ⟨ed.1, hz ▸ ed.2⟩
  have arr {q : ℋ (Play c)} (hq : Ev (e.Echo u q)) : Arrival K e u q :=
    ⟨h, hu, hq, (exact_data hq).mono And.left⟩

  -- Pick one and upgrade to one that can be a Guest.
  obtain ⟨q, hq⟩ := Ev.exists_iff.mp ha
  obtain ⟨r, hr, hs⟩ := Ev.exists_and.mp (arr hq).upgrade
  exact ⟨r, (arr hr).guest hs, (arr hr).entry, (exact_data hr).mono And.right⟩

end Engine

/-! ## Automatic seam regularity and venue transfer -/

/-- Estimates on all slices and a spare derivative on the monitor. -/
public structure Prepared (K : Scale) (s : Stage) (p : ℋ (Play c)) : Prop where
  rolls : Ev (Play.Rolls s p)
  state (t : ℋ ℝ) : Mild K (level c) (high c) (p.state t)
  super : K.Modt (p.trace s univ (mid c))

public theorem PolyHost.host_ev [c.Ready] {p : ℋ (Play c)} (h : PolyHost K s p) :
    Ev p.Host := by
  have d := h.wave.decay _ (.refl ..) (safe_wave h.valid h.stage h.settings h.solved)
  evt [d, h.stage, h.settings, h.feed, h.candidate, h.venue.can] with d he hs hf hc ho
  rw [← he] at d
  exact ⟨he.symm ▸ h.valid, hs, hf, hc.1, hc.2, ho, fun k hk hl => d k ⟨hk, hl⟩⟩

/-- Preparedness of any polynomial host. -/
public theorem PolyHost.prepare [c.Ready] {p : ℋ (Play c)} (h : PolyHost K s p) :
    Prepared K s p := by
  obtain ⟨_, _, _, he⟩ := Engine.setup (h.venue.fullGame .empty)
  have ha := (Engine.Full.mk he rfl rfl).anchor
  refine ⟨?_, fun t => (ha.high_state t).2, ha.monitor_mod h.solved le_rfl⟩
  evt [h.host_ev, h.stage, ha.all_data] with host hs hd
  exact ⟨host, hs, hd⟩

/-- The poly hypotheses transfer to guests, including the wave estimates
(with possibly smaller guard margin). In particular they too are prepared.
We also get state closeness. -/
public theorem Venue.transfer [c.Ready] {p q : ℋ (Play c)} {m : Bool}
    (h : Venue K s p m) (hq : Guest K p m q) :
    Venue K s q m ∧ ∀ t : ℋ ℝ, Tiny K (level c) (high c - 1) (q.state t - p.state t) := by
  obtain ⟨B, b, hb⟩ := hq.drive h
  let g : Game c := ⟨s, B, forceReg c, m, false⟩
  have hg : g.Valid K p 0 := h.fullGame b
  obtain ⟨u, hu, hf⟩ := hb g.B Subset.rfl g.h le_rfl
  have hn := hg.negl_kit hq hu
  have hm : Ev (g.Match p 0 (u, q.slots 0, g.pad 0 q) q) := by
    evt [hq.stage_eq h, hq.solved, hf] with he hs hf
    exact ⟨he, hs, hf, rfl, rfl⟩
  obtain ⟨_, _, _, he⟩ := Engine.setup hg
  have ha := (Engine.Full.mk he rfl rfl).arrival hn hq.candidate hm
  exact ⟨ha.venueQ hq.solved hm, ha.tiny⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
