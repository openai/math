module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Relay
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Deck for testing scatter probes

The observation, target, and exact current relaying a mixed response.
Then the nonstandard-analysis machinery for testing: the deck through
the mist around the event, and reduction to one entry at a time of
a matrix of mixed signals.

Context: Md3.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom _root_.Filter
open _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open MeasureTheory _root_.Set
open Diapason
open SmoothBranching.Spin (InPatch turnAngle)
open Spring (State pos mom)

structure Cue where
  c : Ch
  a : ℝ
  t : ℝ
  b : ℝ
  k : Fin 3
  e : Phase

/-- The scatter test data: one scene and arc. `e`: phase-space point. -/
structure Deck extends Cue where
  s : Scene

namespace Deck

variable (d : Deck)

def g := back d.c d.s.g

def R : Ribbon := ⟨d.k, d.g, d.a, d.t, d.b⟩

def z₀ : State := (d.t, d.e)

def y := pos d.z₀

def point (z : State) := place d.c (pos z)

def run (q : ℝ) (x : Phase) : State := (q, d.R.atTime q x)

def center (q : ℝ) := d.run q d.e

def path (q : ℝ) := d.point (d.center q)

def arc := uIcc d.a d.b

def tail (z : State) : Tail := Splice.tail d.k d.g z.1 z.2 d.b

def bell : Gong := ⟨d.s, d.c, d.y, d.k, d.e.2, d.tail d.z₀⟩

@[simp] lemma run_t (x) : d.run d.t x = (d.t, x) := by simp [run, Ribbon.atTime, R]

@[simp] lemma center_t : d.center d.t = d.z₀ := d.run_t _

structure SetUp : Prop where
  base : d.point d.z₀ = d.s.x
  ready : d.R.Ready d.e
  inside : d.t ∈ uIoo d.a d.b
  path : ∀ q ∈ d.arc, d.path q ∈ d.s.Y
  aperture : Aperture d.s.α d.s.p d.s.g d.s.ν d.s.x d.s.Y d.s.Z

variable {d}
namespace SetUp

variable (h : d.SetUp)
include h

lemma path_t : d.path d.t = d.s.x := by rw [Deck.path, center_t, h.base]

lemma start : d.z₀ ∈ domain d.g := h.ready.left.lives.start

lemma bg : d.bell.G = d.g d.y := by
  show decode d.c d.y (d.s.g d.s.x) = _
  rw [← h.base]; rfl

lemma tuned (gd : Good d.s.g) : d.bell.Tuned := ⟨h.base, gd _ (h.base ▸ place_ne _ _),
    by rw [h.bg]; exact h.start.1.sliced, h.ready.left.start⟩

lemma mem : d.t ∈ d.arc := uIoo_subset_uIcc_self h.inside
end SetUp

variable (d)

def observe (j : ℕ) (f : Fabric) : Slot j := Scan.scan j (d.R.output (back d.c f)) d.e

def Q (j : ℕ) : Question (Cue × Slot j) (Slot j) :=
  ⟨fun s e => observe ⟨e.1, s⟩ j, fun _ e => e.2,
    fun s e => SetUp ⟨e.1, s⟩ ∧ GoalSlot e.2⟩

variable {j n : ℕ}

def house (m : Cell d.s.p n) := back d.c m.val

variable {d}

lemma housePlot (m : Cell d.s.p n) (le : j + 3 ≤ n) : Plots j d.house m := fun y w =>
  ⟨(joint_back m d.c y).trim le,
    ((joint_back m d.c y).continuousAt.tendsto.eventually_sliced w.sliced
      (.of_forall fun _ => Diapason.symm ..))⟩

structure Cast (d : Deck) (j : ℕ) (m : Cell d.s.p n) : Prop extends d.SetUp where
  level : j + 8 ≤ n
  val : m.val = d.s.g

namespace Cast

variable {m : Cell d.s.p n} (p : Cast d j m)
include p

lemma stage : Ribbon.Stage (j + 1) d.R d.house m :=
  ⟨housePlot _ (lt_of_lt_of_le (by omega) p.level).le, by rw [house, p.val]; rfl⟩

lemma read : Scan.Readout j d.a d.b (fun m => d.R.output (d.house m))
    (fun m => d.R.source (d.house m)) m d.e := p.stage.readout p.ready le_rfl

lemma cd : ContDiffAt ℝ 2 (reading n d.s (d.observe j)) m := Scan.cd p.read.joint

lemma emits {D : Dot m} {U : Slot j} (h : D.Has (reading n d.s (d.observe j)) U)
    {f : Phase → ℝ} (c : ContDiffAt ℝ j f d.e) (e : U.1 = taps j f d.e) :
    D.Jet j (fun m => beat d.g (d.house m) d.a d.t d.b) f d.e := by
  have t := p.read.joint
  have beatJ : Probe.Joint (j + 2) (fun m => beat d.g (d.house m) d.a d.t d.b) m d.e :=
    (contDiffAt_pi.mp t 0).congr_of_eventuallyEq
      ((continuousAt_snd.tendsto.eventually p.ready.near).mono fun _ k => (k.outBeat _).symm)
  apply taps_jet beatJ c
  rw [← e]
  refine (h.clm (ContinuousLinearMap.fst ..)).congr ?_
  filter_upwards [t.ev_param] with m t
  funext i
  refine (tap_congr _ (p.ready.near.mono fun _ k => (k.outBeat _).symm)).trans ?_
  exact tap_map _ ((t.trim (le_trans i.le (by omega))).baseline) (ContinuousLinearMap.proj 0)

omit p in
lemma spins {D : Dot m} {U : Slot j} (h : D.Has (reading n d.s (d.observe j)) U) (jpos : 0 < j) :
    D.Has (fun m => turnAngle d.k (d.house m) d.a (d.R.entrance d.e) d.b) U.2 := by
  rw [← add_zero U.2]
  refine ((h.clm (ContinuousLinearMap.snd ..)).add
    (.const (turnAngle d.k d.g d.a (d.R.entrance d.e) d.b))).congr (.of_forall fun m => ?_)
  show _ = (if 0 < j then _ else _) + _
  rw [ite_eq_left jpos, Ribbon.outSpin]
  exact (sub_add_cancel ..).symm

end Cast

def spatial (v : V 3) : Phase →L[ℝ] ℝ := (dotMap v).comp (ContinuousLinearMap.fst ..)

def tile (j : ℕ) (e : Phase) (v : V 3) (C : ℝ) (x : Phase) := C * (v ⬝ᵥ (x.1 - e.1)) ^ j

lemma tile_eq (j : ℕ) (e v C) : tile j e v C =
    (fun x => spatial v (x - e) ^ j • C) := funext fun _ => mul_comm ..

lemma tile_go (j : ℕ) (e v C σ) (z : 1 < j → σ = 0) : GoalSlot (j := j)
    (taps j (tile j e v C) e, if 0 < j then σ else 0) := by
  rw [tile_eq]
  refine ⟨⟨(j.factorial : ℝ) * C, v, funext fun t => ?_⟩, fun h => ?_⟩
  · dsimp only
    rw [taps, tap_power _ _ _ _ t.le, Pi.smul_apply, pattern]
    split
    · rw [smul_eq_mul, smul_eq_mul, mul_right_comm]; rfl
    · rw [smul_zero]
  · by_cases m : 0 < j
    · rw [ite_eq_left m, z (by omega)]
    · rw [ite_eq_right m]

variable {p k : ℕ} {α ν : ℝ} {m : Cell p n} {F : Cell p n → ℝ}

theorem rule (pass : Pass (Q j) n k) (pmt : Permit k α ν m F)
    {c : Ch} {a t b : ℝ} {e : Phase} {i : Fin 3} {Z : Set (V 4)}
    (ha : Aperture α p m.val ν (place c (tx t e.1)) (Probe.trace c m.val a t b e) Z)
    (ht : t ∈ uIoo a b) (hl : Lives (back c m.val) t e a) (hr : Lives (back c m.val) t e b)
    (hk : ∀ s ∈ uIcc a b, (ray (back c m.val) t e s).2 i ≠ 0)
    (hj : j + 8 ≤ n)
    (v : V 3) (C σ : ℝ) (hs : 1 < j → σ = 0) :
    ∃ D : Dot m, D.In (away Z) ∧ D.Has F 0 ∧
      D.Jet j (fun u => beat (back c m.val) (back c u.val) a t b)
        (fun y => C * (v ⬝ᵥ (y.1 - e.1)) ^ j) e ∧
      (0 < j → D.Has (fun u =>
        Spin.turnAngle i (back c u.val) a (ray (back c m.val) t e a) b) σ) := by
  let d : Deck := ⟨⟨c, a, t, b, i, e⟩, m.val, place c (tx t e.1),
    Probe.trace c m.val a t b e, Z, p, α, ν⟩
  have t := uIoo_subset_uIcc_self ht
  have h : d.SetUp :=
    ⟨rfl, ⟨⟨hl, fun _ x => hk _ (uIcc_subset_uIcc t left_mem_uIcc x)⟩,
      ⟨hr, fun _ x => hk _ (uIcc_subset_uIcc t right_mem_uIcc x)⟩⟩, ht, fun q x => ⟨q, x, rfl⟩, ha⟩
  have p : d.Cast j m := ⟨h, hj, rfl⟩
  have high : High d.s k := pmt.high ha (show d.s.x ∈ d.s.Y from h.path_t ▸ h.path _ h.mem)
    (by rintro _ ⟨_, _, rfl⟩; exact place_ne _ _)
  let u : Slot j := (taps j (tile j d.e v C) d.e, if 0 < j then σ else 0)
  obtain ⟨D, g, has, t⟩ := pass.dot
    (e := (d.toCue, u)) high ⟨h, tile_go _ _ _ _ _ hs⟩ pmt.level m rfl pmt.can p.cd
  change D.Has (reading n d.s (d.observe j)) u at t
  refine ⟨D, g, has, p.emits t
    (show ContDiffAt ℝ j (tile j d.e v C) d.e by rw [tile_eq]; fun_prop) rfl, fun pos => ?_⟩
  have e : u.2 = σ := ite_eq_left pos
  rw [← e]
  exact Cast.spins (d := d) (m := m) t pos

end Deck

/-! ## Mixed source in physical fields -/

namespace Deck

local notation "J" => Jet2 (Ten ℝ)
local notation "Ω" => Fin 2 → ℂ
variable {j n : ℕ}

def stretch (r : ℝ) : J →L[ℝ] J := LinearMap.toContinuousLinearMap
  { toFun := scaleJet2 r
    map_add' := by intros; simp [scaleJet2, scaleJet1]
    map_smul' := by intro a x; simp [scaleJet2, scaleJet1, smul_comm _ a] }

def packJet {p : ℕ} (le : 2 ≤ n) {y : V 4} (hy : y ≠ 0) : Cell p n →L[ℝ] J where
  toFun m := rj2 m.val y
  map_add' := by
    intro m k
    rw [Cyc.val_add, rj2_linear.add (m.isCd.of_le (by exact_mod_cast le))
      (k.isCd.of_le (by exact_mod_cast le))]
    rfl
  map_smul' := by intro r m; rw [Cyc.val_smul, rj2_linear.smul]; rfl
  cont := continuous_iff_continuousAt.mpr fun m =>
    (joint_rj2 (j := 0) (f := Cyc.val) ((m.joint hy).of_le (by exact_mod_cast le))
      hy).continuousAt.comp (f := fun a => (a, y)) (continuousAt_id.prodMk continuousAt_const)

def down (r : ℝ) : V 2 →L[ℝ] V 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, r⁻¹ • ContinuousLinearMap.proj 1]

structure Trio where
  u : CField
  v : CField
  w : CField

variable (d : Deck)

def key (r : ℝ) (z : State) : Pairing := chord d.c d.k (pos z) (mom z)
    (d.tail z) r (snap r d.s.g (d.point z))

/-- Primary mixed response (local, independent of bending), with
spin component multiplied by wavelength r. -/
def primary (r : ℝ) (m : Trio) (z : State) : Ω := bothNotes (d.key r z)
  (snap r m.u (d.point z)) (snap r m.v (d.point z)) (snap r m.w (d.point z))

def jump (f : Fabric) := Spring.jump d.g (back d.c f)

def bend (f g : Fabric) (q : ℝ) (x : Phase) : ℝ := tautB (d.R.exit x)
    (d.R.bendForce (d.jump f) (d.jump g) x q)

def bendBoth (f g : Fabric) (q : ℝ) (x : Phase) := d.bend f g q x + d.bend g f q x

def bendPair (m : Trio) (q : ℝ) (x : Phase) := d.bendBoth (red m.u)
    (red m.v) q x - d.bendBoth (blue m.u) (blue m.v) q x

def current (r : ℝ) (m : Trio) (q : ℝ) (x : Phase) : ℝ :=
  (d.primary r m (d.run q x) 0).re + d.bendPair m q x

/-- Slot integrand of the (real part) mixed response. Exact for r ≠ 0 under
`Score` (in particular, singles don't move phase on the arc at first order);
see `Score.reads`. -/
def feed (j : ℕ) (r : ℝ) (m : Trio) (q : ℝ) : Slot j :=
  (taps j (d.current r m q) d.e, if 0 < j then r⁻¹ * (d.primary r m (d.center q) 1).re else 0)

structure Stroke (n : ℕ) (f : Fabric) : Prop where
  loc : Local n d.s f
  rest : ∀ q ∈ d.arc, d.jump f (d.center q) = 0

structure StrokeC (n : ℕ) (u : CField) : Prop where
  cd : IsCd 2 u
  light : d.Stroke n (red u)
  dark : d.Stroke n (blue u)

abbrev E (n : ℕ) := Cell d.s.p n

abbrev home (n : ℕ) : d.E n := cell n d.s d.s.g

structure Score (n j : ℕ) (m : Trio) : Prop extends d.Cast j (d.home n) where
  left : d.StrokeC n m.u
  right : d.StrokeC n m.v
  pair : Local n d.s (red m.w)
  cd : IsCd 2 m.w

variable {d}

lemma Stroke.quiet {f} {q} (s : d.Stroke n f) (w : q ∈ d.arc) :
    d.R.integrate (d.jump f) d.e q = 0 := by
  rw [Ribbon.integrate, ← intervalIntegral.integral_zero (a := d.R.a) (b := q) (μ := volume)]
  refine intervalIntegral.integral_congr (fun t i => ?_)
  show phaseD _ _ _ _ (d.jump f (d.center t)) = 0
  rw [s.rest _ (uIcc_subset_uIcc left_mem_uIcc w i), map_zero]

lemma var_house (m u : d.E n) : Spring.var d.house m u = d.house u := by
  funext z
  let L : d.E n →L[ℝ] Mat 4 4 := (decode d.c z).comp (Cyc.eval (place d.c z))
  have e (v) : d.house v z = L v :=
    by unfold L; rw [ContinuousLinearMap.comp_apply, Cyc.eval_apply]; rfl
  simp_rw [Spring.var, e, ds, L.fderiv]

namespace Cast

variable {m : d.E n} (p : d.Cast j m)
include p

lemma two : 2 ≤ n := le_trans (by omega) p.level

lemma traces {f} (s : d.Stroke n f) : Ribbon.Stage.Traces d.R d.house m
    (cell n d.s f) (d.jump f) :=
  Spring.traces p.stage _ (by rw [var_house, house, cell_val s.loc])

def raw (r : ℝ) (b : Rect (d.E n)) (z : State) : V 2 :=
  (d.key r z).2 (snap r b.u.val (d.point z)) (snap r b.v.val (d.point z)) +
  (d.key r z).1 (snap r b.w.val (d.point z))

lemma core {z : State} (a : InPatch d.k d.g z.1 z.2 d.b) {r : ℝ} (hr : r ≠ 0) (b : Rect (d.E n)) :
    mix b (fun m => d.R.atSource z.1 z.2 (d.house m)) m = down r (raw r b z) := by
  have g : Bichar.Regular (d.house m) (pos z) := by rw [p.stage.base]; exact a.lives.start.1
  have h : d.point z ∈ X := place_ne _ _
  let L : d.E n →L[ℝ] J := (stretch r).comp (packJet p.two h)
  let f := atom d.c d.k (pos z) (mom z) (d.tail z) r
  have c : ContDiffAt ℝ 2 f (L m) :=
    (show ContDiffAt ℝ ∞ f (L m) from atom_cd _ contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_const contDiffAt_id g.sliced a.start).of_le (by decide)
  have e : (fun m => d.R.atSource z.1 z.2 (d.house m)) =ᶠ[𝓝 m] fun m => down r (f (L m)) := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (p.stage.plots _ g).sliced_near] with m s
    have mcd := ((m.isCd.of_le (show 2 ≤ _ by exact_mod_cast p.two)).contDiffAt h).differentiableAt
      (by decide)
    show _ = down r (atom _ _ _ _ _ _ (snap r m.val (place d.c (pos z))))
    rw [atom_snap (p := mom z) _ _ _ _ _ mcd s a.start]
    ext i; fin_cases i
    · rfl
    · show _ = r⁻¹ * (r * _)
      rw [inv_mul_cancel_left₀ hr]; rfl
  rw [mix, Rect.map_congr e, Rect.map_post (f := fun m => f (L m)) (c.comp _ L.contDiff.contDiffAt),
    Rect.map_pre L c,
    show L m = snap r d.s.g (d.point z) by rw [← p.val]; rfl]
  rfl

abbrev shadeBox (f g : Fabric) (u : d.E n) : Rect (d.E n) := ⟨cell n d.s f, cell n d.s g, u⟩

def muted (m : d.E n) (q : ℝ) (x : Phase) (b : Rect (d.E n)) :=
  mix b (fun m => d.R.source (d.house m) x q) m

variable {q r : ℝ} (w : q ∈ d.arc) (hr : r ≠ 0) {f g : Fabric}
    (s : d.Stroke n f) (t : d.Stroke n g) (u : d.E n)
include w hr s t

lemma at_first {x} (l : d.R.Ready x) :
    muted m q x (shadeBox f g u) 0 = raw r (shadeBox f g u) (d.run q x) 0 + d.bendBoth f g q x := by
  rw [muted, p.stage.mixed l w (by omega), p.core (z := (q, d.R.atTime q x)) (l.suffix w) hr]
  rw [Pi.add_apply]
  congr 1
  show tautB _ ((d.R.snag _ _ (cell n d.s f) (cell n d.s g) _ _).1 +
    (d.R.snag _ _ (cell n d.s g) (cell n d.s f) _ _).1) = _
  rw [p.stage.snag_first l w (by omega) (p.traces s) (p.traces t),
    p.stage.snag_first l w (by omega) (p.traces t) (p.traces s), map_add]; rfl

lemma at_spin : muted m q d.e (shadeBox f g u) 1 = r⁻¹ * raw r (shadeBox f g u) (d.center q) 1 := by
  rw [muted, p.stage.mixed p.ready w (by omega),
    p.core (z := (q, d.R.atTime q d.e)) (p.ready.suffix w) hr]
  dsimp only [shadeBox]
  rw [p.stage.snag_zero p.ready w _ (p.traces t) (t.quiet w),
    p.stage.snag_zero p.ready w _ (p.traces s) (s.quiet w), add_zero, map_zero, add_zero]; rfl

end Cast

lemma notes_re (P : Pairing) (u v w : Jet2 (Ten ℂ)) (i) :
    (bothNotes P u v w i).re =
    P.1 (reJ w) i + (P.2 (reJ u) (reJ v) i - P.2 (imJ u) (imJ v) i) := rfl

open Cast
namespace Score

abbrev ball (d : Deck) (n : ℕ) (m : Trio) : Rect (d.E n) := shadeBox
    (red m.u) (red m.v) (cell n d.s (red m.w))

abbrev shade (d : Deck) (n : ℕ) (m : Trio) : Rect (d.E n) := shadeBox (blue m.u) (blue m.v) 0

variable {m : Trio} (h : d.Score n j m)
include h

lemma diff (r z i) :
    raw r (ball d n m) z i - raw r (shade d n m) z i = (d.primary r m z i).re := by
  have nz : d.point z ∈ X := place_ne _ _
  have a := h.left.cd.contDiffAt nz
  have b := h.right.cd.contDiffAt nz
  have c := h.cd.contDiffAt nz
  have o : snap r (0 : d.E n).val (d.point z) = 0 := map_zero
    ((stretch r).comp (packJet h.two nz (p := d.s.p)))
  simp only [raw, Pi.zero_apply, cell_val h.left.light.loc, cell_val h.left.dark.loc,
    cell_val h.right.light.loc, cell_val h.right.dark.loc, cell_val h.pair,
    o, map_zero, add_zero, Pi.add_apply,
    primary, notes_re, reJ, imJ, ← snap_map a, ← snap_map b, ← snap_map c]
  rw [add_comm, add_sub_assoc]
  rfl

def delta (d : Deck) (n : ℕ) (m : Trio) (q : ℝ) (x : Phase) :=
  muted (d.home n) q x (ball d n m) - muted (d.home n) q x (shade d n m)

variable {q r : ℝ} (w : q ∈ d.arc) (hr : r ≠ 0)
include w

lemma delta_cd : ContDiffAt ℝ j (delta d n m q) d.e :=
  let a := h.read.joint_at q w
  (joint_mix a _).baseline.sub (joint_mix a _).baseline

include hr

lemma at_first {x} (l : d.R.Ready x) :
    delta d n m q x 0 = d.current r m q x := by
  rw [delta, Pi.sub_apply, h.toCast.at_first w hr h.left.light h.right.light _ l,
    h.toCast.at_first w hr h.left.dark h.right.dark _ l, current, ← h.diff, add_sub_add_comm]; rfl

lemma at_spin :
    delta d n m q d.e 1 = r⁻¹ * (d.primary r m (d.center q) 1).re := by
  rw [delta, Pi.sub_apply, h.toCast.at_spin w hr h.left.light h.right.light,
    h.toCast.at_spin w hr h.left.dark h.right.dark, ← h.diff, mul_sub]

lemma slot : Scan.scan j (delta d n m q) d.e = d.feed j r m q := by
  rw [Scan.scan, feed, h.at_spin w hr]
  congr 1
  funext t
  refine (tap_map _ ((h.delta_cd w).of_le (by exact_mod_cast t.le))
    (ContinuousLinearMap.proj 0)).symm.trans
      (tap_congr _ (h.ready.near.mono fun _ l => h.at_first w hr l))

omit w in
lemma reads : RelaySum d.a d.b (response n d.s (d.observe j) m.u m.v m.w) (d.feed j r m) :=
  (h.read.mixed_sub (ball d n m) (shade d n m)).congr fun _ t => h.slot t hr

end Score

/-! ## Off-path darkness -/

variable {z : State}

lemma point_cd (d : Deck) : ContDiff ℝ ∞ d.point := (contDiff_place _).comp pos.contDiff

lemma jump_zero {f : Fabric} (e : f =ᶠ[𝓝 (d.point z)] 0) : d.jump f z = 0 := by
  have k : Spring.charge d.g (back d.c f) =ᶠ[𝓝 z] fun _ => 0 :=
    ((d.point_cd.continuous.tendsto z).eventually e).mono fun y hy => by
      show hamVar _ _ (decode _ _ (f (d.point y))) = 0
      rw [hy, Pi.zero_apply, map_zero, hamVar_zero]
  rw [jump, Spring.jump, k.fderiv_eq]
  simp

lemma bend_off {q x} {f : Fabric} (e : f =ᶠ[𝓝 (d.point (d.run q x))] 0) (g) :
    d.bend f g q x = 0 := by
  have t : Tendsto (fun y => (q, y)) (𝓝 (d.R.atTime q x)) (𝓝 (d.run q x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h : d.R.carry (d.jump f) q d.R.b =ᶠ[𝓝 (d.R.atTime q x)] fun _ => 0 :=
    (((d.point_cd.continuous.tendsto _).comp t).eventually e.eventually_nhds).mono fun y ey => by
      rw [Ribbon.carry, jump_zero ey, map_zero]
  simp [bend, Ribbon.bendForce, ds, h.fderiv_eq]

structure Dark (m : Trio) (y : V 4) : Prop where
  left : m.u =ᶠ[𝓝 y] 0
  right : m.v =ᶠ[𝓝 y] 0
  both : m.w =ᶠ[𝓝 y] 0

lemma snap_dark {f : CField} {y} (e : f =ᶠ[𝓝 y] 0) (r) : snap r f y = 0 := by
  rw [snap, rj2_congr e, rj2_linear.zero]
  simp [scaleJet2, scaleJet1]

lemma red_dark {f : CField} {y} (e : f =ᶠ[𝓝 y] 0) : red f =ᶠ[𝓝 y] 0 :=
  e.mono fun _ k => (congrArg _ k).trans (map_zero _)

lemma blue_dark {f : CField} {y} (e : f =ᶠ[𝓝 y] 0) : blue f =ᶠ[𝓝 y] 0 :=
  e.mono fun _ k => (congrArg _ k).trans (map_zero _)

namespace Dark

variable {m : Trio} {q : ℝ}

lemma near {y} (e : Dark m y) : ∀ᶠ u in 𝓝 y, Dark m u := by
  filter_upwards [e.left.eventually_nhds, e.right.eventually_nhds,
    e.both.eventually_nhds] with _ a b c using ⟨a, b, c⟩

lemma gone (e : Dark m (d.point z)) (r) : d.primary r m z = 0 := by
  rw [primary, snap_dark e.left, snap_dark e.right, snap_dark e.both]
  simp [bothNotes, oneNote, polarize]
  show packC 0 + packC 0 = 0
  simp

lemma out {x} (e : Dark m (d.point (d.run q x))) (r) : d.current r m q x = 0 := by
  simp [current, e.gone, bendPair, bendBoth, bend_off (red_dark e.left),
    bend_off (red_dark e.right), bend_off (blue_dark e.left), bend_off (blue_dark e.right)]

lemma off (e : Dark m (d.path q)) (c : ContinuousAt (d.run q) d.e) (r) : d.feed j r m q = 0 := by
  have k : d.current r m q =ᶠ[𝓝 d.e] 0 :=
    (((d.point_cd.continuous.tendsto _).comp c).eventually e.near).mono fun _ k => k.out r
  rw [feed, e.gone (z := d.center q)]
  refine Prod.ext (funext fun t => ?_) (by simp)
  exact (tap_congr _ k).trans (by simp [tap])

end Dark

/-! ## Backdrop regularity and choosing the axis -/

variable (d)

def tangent (z : State) := tang (d.g (pos z)) (mom z)

def along (q : ℝ) := d.tangent (d.center q)

def spread (z : State) := d.tangent z - d.along z.1

def pole (y : V 4) := frame d.c y *ᵥ d.along (y 0)

def north : VField := fun y => d.pole (coords d.c y)

lemma axis (z : State) : d.north (d.point z) = d.pole (pos z) := by rw [north, point, coords_place]

def slide (z : State) (q : ℝ) := phaseD (ray d.g) z.1 z.2 q

structure Staff (n : ℕ) : Prop extends d.SetUp where
  cd : IsCd (n + 3 : ℕ) d.s.g

variable {d} {q : ℝ}

namespace SetUp

variable (h : d.SetUp)
include h

lemma part (w : q ∈ d.arc) : Lives d.g d.t d.e q := (h.ready.part w).lives

lemma dom (w : q ∈ d.arc) : d.center q ∈ domain d.g := (h.part w).finish

lemma along : d.along d.t = d.bell.l := by rw [Deck.along, center_t, tangent, Gong.l, h.bg]; rfl

lemma north : d.north d.s.x = d.bell.L :=
  by rw [← h.base, d.axis, pole, show pos d.z₀ 0 = d.t from rfl, h.along]; rfl
end SetUp

namespace Staff

variable (h : d.Staff n)
include h

lemma g : ContDiff ℝ (n + 3 : ℕ) d.g := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  exact ((decode_cd _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).clm_apply
    ((h.cd.contDiffAt (place_ne _ _)).comp y
      ((contDiff_place _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))

lemma plots : Plots n (fun _ : ℝ => d.g) 0 := fun x a => ⟨Joint.fixed h.g.contDiffAt,
    (continuousAt_snd (p := ((0 : ℝ), x))).tendsto.eventually a.sliced_near⟩

lemma run (w : q ∈ d.arc) : ContDiffAt ℝ n (Function.uncurry d.run) (q, d.e) :=
  contDiffAt_fst.prodMk
    ((((h.plots.joint (h.part w)).trim (by omega : n ≤ _)).baseline).comp (q, d.e)
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst)))

lemma center (w : q ∈ d.arc) : ContDiffAt ℝ n d.center q :=
  (h.run w).comp q (contDiffAt_id.prodMk contDiffAt_const)

lemma path_cd (w : q ∈ d.arc) : ContDiffAt ℝ n d.path q :=
  (d.point_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp q (h.center w)

lemma run_x (w : q ∈ d.arc) : ContDiffAt ℝ n (d.run q) d.e :=
  (h.run w).comp d.e (contDiffAt_const.prodMk contDiffAt_id)

lemma out : ContDiffAt ℝ n d.R.exit d.e := (h.run_x right_mem_uIcc).snd

lemma slide {b} (w : q ∈ d.arc) (l : b ∈ d.arc) : ContDiffAt ℝ n
    (Function.uncurry d.slide) (d.center q, b) :=
  ((Splice.phase_cd h.plots ((h.ready.part w).changeStart (h.ready.part l)).lives).of_le
    (show (n : ℕ∞ω) ≤ _ by norm_cast; omega)).comp (d.center q, b)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma tail (w : q ∈ d.arc) : ContDiffAt ℝ n d.tail (d.center q) :=
  ((Splice.tail_cd h.plots (h.ready.suffix w)).of_le (show (n : ℕ∞ω) ≤ _ by norm_cast; omega)).comp
    (d.center q) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

lemma ge : ContDiff ℝ n (fun z => d.g (pos z)) :=
  (h.g.of_le (by norm_cast; omega)).comp pos.contDiff

lemma tangent (w : q ∈ d.arc) : ContDiffAt ℝ n d.tangent (d.center q) :=
  let s := h.dom w
  contDiffAt_const.tx ((cd_vel s.1.sliced s.2).comp (f := fun z => (d.g (pos z), mom z))
    (d.center q) (h.ge.contDiffAt.prodMk mom.contDiff.contDiffAt))

lemma wind (w : q ∈ d.arc) : ContDiffAt ℝ n d.along q := (h.tangent w).comp q (h.center w)

lemma spread (w : q ∈ d.arc) : ContDiffAt ℝ n d.spread (d.center q) :=
  (h.tangent w).sub ((h.wind w).comp (f := Prod.fst) (d.center q) contDiffAt_fst)

lemma pole : ContDiffAt ℝ n d.pole d.y :=
  ((frame_cd _).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).matrix_mulVec
    ((h.wind h.mem).comp (f := fun y => y 0) d.y (contDiffAt_pi.mp contDiffAt_id 0))

lemma north_cd : ContDiffAt ℝ n d.north d.s.x := by
  rw [← h.base]
  exact (by rw [point, coords_place]; exact h.pole : ContDiffAt ℝ n d.pole (coords d.c
    (d.point d.z₀))).comp _
      ((contDiffAt_coords (place_mem _ _)).of_le (WithTop.coe_le_coe.mpr le_top))

end Staff

structure Rigged (d : Deck) (n : ℕ) (v : Voice) : Prop where
  script : Script d.s v
  axis : v.L =ᶠ[𝓝 d.s.x] d.north
  cd : VoiceCd n v

structure Listens (d : Deck) (n : ℕ) (L : Slot j →L[ℝ] ℝ) (a b : ℕ → Voice) : Prop where
  left i : Rigged d n (a i)
  right i : Rigged d n (b i)
  split i k : (a i).p ≠ (b k).p
  station i k : d.bell.speed (a i) + d.bell.speed (b k) = 0 ↔ i = k
  detects i : L (d.bell.rattle j (a i) (b i)) ≠ 0

lemma Staff.listens [CurvatureAPI] (h : d.Staff n) (gd : Good d.s.g)
    {L : Slot j →L[ℝ] ℝ} {y} (g : GoalSlot y) (l : L y ≠ 0) :
    ∃ a b, d.Listens n L a b := by
  obtain ⟨f, e, c⟩ := extendAxis (by rw [← h.base]; exact place_ne _ _) h.north_cd
  obtain ⟨a, b, v⟩ := (h.tuned gd).choir L h.aperture (e.self_of_nhds.trans h.north) g l
  have r {u : Voice} (k : Script d.s u ∧ u.L = f) : d.Rigged n u :=
    ⟨k.1, by rw [k.2]; exact e, by rw [VoiceCd, k.2]; exact c⟩
  exact ⟨a, b, fun _ => r (v.left _), fun _ => r (v.right _), v.split, v.station, v.detects⟩

/-! ## Linear clearance around a transverse hit -/

private lemma clear {K : Set ℝ} {f : ℝ → V 4} {b : ℝ → ℝ} {t} {v}
    (k : IsCompact K) (m : t ∈ K) (c : ContinuousOn f K) (cb : ContinuousOn b K)
    (z : f t = 0) (e : ∀ q ∈ K, f q = 0 → q = t) (d : HasDerivAt f v t) (n : v ≠ 0) :
    ∃ C : ℝ, ∀ q ∈ K, |q - t| * b q ≤ C * ‖f q‖ := by
  have s (q) (a : q ∈ K) : dslope f t q ≠ 0 := by
    intro h
    have p := sub_smul_dslope f t q
    rw [h, z, smul_zero, sub_zero] at p
    rw [e q a p.symm, dslope_same, d.deriv] at h
    exact n h
  have cd : ContinuousOn (dslope f t) K := fun q a => by
    by_cases h : q = t
    · rw [h]; exact (continuousAt_dslope_same.mpr d.differentiableAt).continuousWithinAt
    exact (continuousWithinAt_dslope_of_ne h).mpr (c q a)
  obtain ⟨x, _, h⟩ := k.exists_isMaxOn ⟨t, m⟩
    (cb.div cd.norm (fun q a => norm_ne_zero_iff.mpr (s q a)))
  refine ⟨b x / ‖dslope f t x‖, fun q a => ?_⟩
  have p := sub_smul_dslope f t q
  rw [z, sub_zero] at p
  rw [← p, norm_smul, Real.norm_eq_abs, mul_left_comm _ |q - t|]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (norm_pos_iff.mpr (s q a))).mp (h a)) (abs_nonneg _)

variable (d)

def lane (q : ℝ) := pos (d.center q)

def push := fderiv ℝ (place d.c) d.y d.bell.l

def clock (q : ℝ) := d.path q 0

def needle (v : Voice) (q : ℝ) := Gaussian.point d.s v (d.clock q)

variable {d}
namespace SetUp

variable (h : d.SetUp)
include h

lemma lane_deriv (w : q ∈ d.arc) : HasDerivAt d.lane (d.along q) q :=
  (hasDerivAt_id' _).tx (h.part w).deriv.fst

lemma path_deriv (w : q ∈ d.arc) : HasDerivAt d.path
    (fderiv ℝ (place d.c) (d.lane q) (d.along q)) q :=
  ((contDiff_place _).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt q (h.lane_deriv w)

lemma deriv_t : HasDerivAt d.path d.push d.t := by
  have r := h.path_deriv h.mem
  rw [h.along, lane, center_t] at r
  exact r

omit h in
lemma path_inj : Function.Injective d.path := by
  intro q r e
  change place _ _ = place _ _ at e
  replace e := congrArg (coords d.c) e
  rw [coords_place, coords_place] at e
  exact congrFun e 0

lemma clock_c (w : q ∈ d.arc) : ContinuousAt d.clock q :=
  continuousAt_pi.mp (h.path_deriv w).continuousAt 0

lemma clock_t : d.clock d.t = d.s.x 0 := congrFun h.path_t _

lemma needle_t (v) : d.needle v d.t = d.s.x := by simp [needle, h.clock_t]

variable {v : Voice} (s : Script d.s v)
include s

lemma needle_c (w : q ∈ d.arc) (l : d.s.α < 1 → d.clock q ≤ v.hi) : ContinuousAt (d.needle v) q :=
  ((hasDerivAt_id' _).tx (s.route _ l).1.lives.deriv.fst).continuousAt.comp (h.clock_c w)

lemma meets (w : q ∈ d.arc) (l : d.s.α < 1 → d.clock q ≤ v.hi) (e : d.path q = d.needle v q) : q = d.t := by
  have m := h.path q w
  rw [e] at m
  rw [needle, s.hit _ l m, Tape.point_event, ← h.path_t] at e
  exact path_inj e

lemma orthogonal : ∃ u : V 4, HasDerivAt (d.needle v) u d.t ∧ pitchCov d.s v ⬝ᵥ u = 0 := by
  have k : HasDerivAt d.clock (d.push 0) d.t :=
    (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h.deriv_t
  have a : HasDerivAt (Gaussian.point d.s v) (tang (met d.s.g d.s.x) v.p) (d.clock d.t) := by
    rw [h.clock_t]
    have b := (s.route _ (fun _ => s.hi.le)).1.lives.deriv
    simp only [ray_self, field, tx_sp] at b
    exact (hasDerivAt_id' _).tx b.fst
  refine ⟨_, a.scomp d.t k, ?_⟩
  have m := (s.route _ (fun _ => s.hi.le)).1.lives.start
  rw [pitchCov_eq, dotProduct_smul, smul_dotProduct, wav_tang ?_ m.2, smul_zero, smul_zero]
  simpa using m.1.sliced

omit s h in
lemma speed (v) : d.bell.speed v = pitchCov d.s v ⬝ᵥ d.push := d.bell.note_dot ..

lemma transverse (e : v.L d.s.x = d.north d.s.x) : pitchCov d.s v ⬝ᵥ d.push ≠ 0 := by
  intro z; apply s.pairing
  rw [e, h.north, Gong.L, Gong.F, frame, smul_mulVec, jacmat_mulVec, dotProduct_smul]
  show _ • (pitchCov d.s v ⬝ᵥ d.push) = 0
  rw [z, smul_zero]

lemma clearance (e : v.L d.s.x = d.north d.s.x) : ∃ C : ℝ, ∀ q ∈ d.arc,
    (d.s.α < 1 → d.clock q ≤ v.hi) →
    |q - d.t| * rad (d.needle v q) ≤ C * dist (d.path q) (d.needle v q) := by
  have k : IsCompact d.arc := isCompact_uIcc
  let S := {q | d.s.α < 1 → q ≤ v.hi}
  have hs : IsClosed S := by
    by_cases h : d.s.α < 1
    · simpa [S, h] using! isClosed_Iic (a := v.hi)
    · simp [S, h]
  let K := d.arc ∩ d.clock ⁻¹' S
  have kk : IsCompact K := k.of_isClosed_subset (
    (show ContinuousOn d.clock d.arc from fun _ m =>
      (h.clock_c m).continuousWithinAt).preimage_isClosed_of_isClosed k.isClosed hs)
    inter_subset_left
  obtain ⟨u, a, b⟩ := h.orthogonal s
  have n : d.push - u ≠ 0 := sub_ne_zero.mpr fun f => h.transverse s e (f ▸ b)
  have cp : ContinuousOn d.path K := fun _ m => (h.path_deriv m.1).continuousAt.continuousWithinAt
  have cn : ContinuousOn (d.needle v) K := fun _ m => (h.needle_c s m.1 m.2).continuousWithinAt
  have m : d.t ∈ K := ⟨h.mem, fun _ => show d.clock _ ≤ _ by rw [h.clock_t]; exact s.hi.le⟩
  obtain ⟨C, l⟩ := clear kk m (cp.sub cn) (continuous_rad.comp_continuousOn cn)
    (by simp [h.path_t, h.needle_t]) (fun _ m z => h.meets s m.1 m.2 (sub_eq_zero.mp z))
    (h.deriv_t.sub a) n
  exact ⟨C, fun _ m g => by rw [dist_eq_norm]; exact l _ ⟨m, g⟩⟩

end SetUp

/-! ## Straightness and stationary phase -/

section
open SmoothBranching.Coord (christApply IsMetricAt)

def Straight (H : Met) (y v : ℝ → V 4) (t : ℝ) : Prop :=
  ∃ r : ℝ, HasDerivAt v (r • v t - christApply H (y t) (v t) (v t)) t

variable {G H : Met} {y v : ℝ → V 4} {t : ℝ}

lemma Straight.conformal [ConformalAPI] {u : V 4 → ℝ} (h : Straight G y v t)
    (s : IsMetricAt 1 G (y t)) (e : IsMetricAt 1 H (y t)) (c : ContDiffAt ℝ 1 u (y t))
    (n : u (y t) ≠ 0) (l : bil (G (y t)) (v t) (v t) = 0)
    (eq : ∀ z, G z = u z ^ 2 • H z) : Straight H y v t := by
  obtain ⟨r, h⟩ := h
  have i := s.conformal_christApply e c n (.of_forall eq) (v t) (v t)
  rw [l, zero_smul, sub_zero, ← add_smul] at i
  refine ⟨r - (u (y t))⁻¹ * (fderiv ℝ u (y t) (v t) + fderiv ℝ u (y t) (v t)), ?_⟩
  rw [sub_smul, mul_smul, ← i, inv_smul_smul₀ n, sub_sub, sub_add_cancel]
  exact h

lemma Straight.push [CurvatureAPI] {p : V 4 → V 4}
    (h : Straight (Coord.pullback p H) y v t)
    (d : HasDerivAt y (v t) t) (c : ContDiffAt ℝ 2 p (y t)) (n : (jacmat p (y t)).det ≠ 0)
    (s : IsMetricAt 1 H (p (y t))) :
    Straight H (fun q => p (y q)) (fun q => jacmat p (y q) *ᵥ v q) t := by
  obtain ⟨r, h⟩ := h
  have j : ContDiffAt ℝ 1 (jacmat p) (y t) := c.jacmat le_rfl
  have a := ((j.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t d).matrix_mulVec h
  simp only [Function.comp_apply, mulVec_sub, mulVec_smul, s.christApply_pullback c n] at a
  rw [← add_sub_assoc, add_comm _ (r • _), add_sub_add_right_eq_sub] at a
  exact ⟨r, a⟩

lemma of_ray [CurvatureAPI] {p : ℝ → V 3} (h : Spin.RayJet G y p t) :
    Straight G y (fun q => tang (G (y q)) (p q)) t := by
  have a := h.straight.straight
  rw [Spin.proj, sub_eq_zero, Spin.covariant, h.dz.deriv, ← eq_sub_iff_add_eq] at a
  exact ⟨_, a ▸ h.diff_tang.hasDerivAt⟩

lemma Straight.chirp (h : Straight G y v t) (d : ∀ᶠ q in 𝓝 t, HasDerivAt y (v q) q)
    {φ : V 4 → ℂ} (c : ContDiffAt ℝ 2 φ (y t))
    (Hess : ∀ u w, (fderiv ℝ (fderiv ℝ φ) (y t) u w).re =
      (fderiv ℝ φ (y t) (christApply G (y t) u w)).re)
    (z : fderiv ℝ φ (y t) (v t) = 0) :
    (deriv (deriv (fun q => φ (y q))) t).re = 0 := by
  obtain ⟨r, h⟩ := h
  have a := (((c.fderiv_right (m := 1) le_rfl).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt t d.self_of_nhds).clm_apply h
  rw [(a.congr_of_eventuallyEq (f₁ := deriv (fun q => φ (y q))) ?_).deriv]
  · simp [z, Hess]
  · filter_upwards [d, d.self_of_nhds.continuousAt.eventually (c.eventually (by decide))] with q k m
    exact ((m.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt q k).deriv

variable [CurvatureAPI] [ConformalAPI]

def travel (d : Deck) (q : ℝ) := jacmat (place d.c) (d.lane q) *ᵥ d.along q

lemma straight (h : d.Staff n) (gd : Good d.s.g) :
    Straight (met d.s.g) d.path d.travel d.t := by
  let p := place d.c
  have a : Spin.RayJet d.g d.lane (fun q => (d.center q).2.2) d.t :=
    Spin.rayJet_of_lives (h.part h.mem)
  have g : IsMetricAt 1 d.g (d.lane d.t) := Spin.metric a.regular
  have m : IsMetricAt 1 (met d.s.g) (p (d.lane d.t)) := ⟨
    mat.contDiff.contDiffAt.comp _ (((h.cd.contDiffAt (place_ne _ _)).of_le (by norm_cast; omega))),
    .of_forall (fun _ => isSymm_mat _), (gd _ (place_ne _ _)).det_ne⟩
  have c : ContDiffAt ℝ 2 p (d.lane d.t) := (contDiff_place _).contDiffAt.of_le (by decide)
  have j := (jac_place_det d.c (d.lane d.t))
  refine Straight.push (p := p) (v := d.along) ?_ a.dz c j m
  let u z := Real.exp (-scaleLog d.c z)
  refine (of_ray a).conformal g ?_ ?_ (Real.exp_ne_zero _ : u _ ≠ 0) a.beam.null
    (fun z => pull_smul _ _ _)
  · exact ⟨(m.contDiffAt.comp _ (c.of_le (by decide))).pull (c.jacmat le_rfl),
      (c.continuousAt.tendsto.eventually m.eventually_isSymm).mono fun _ k => k.pull _,
      pull_det_ne m.det_ne j⟩
  · unfold scaleLog; fun_prop

end

structure Angle (d : Deck) (φ : PhaseFun) (β : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 φ d.s.x
  base : φ d.s.x = 0
  slope : fderiv ℝ φ d.s.x d.push = β
  flat : ∀ v w, (fderiv ℝ (fderiv ℝ φ) d.s.x v w).re =
    (fderiv ℝ φ d.s.x (Coord.christApply (met d.s.g) d.s.x v w)).re

namespace Angle

variable {φ ψ : PhaseFun} {β γ : ℝ} (h : d.Angle φ β)
include h

lemma diff : DifferentiableAt ℝ φ d.s.x := h.cd.differentiableAt (by decide)

lemma fd : DifferentiableAt ℝ (fderiv ℝ φ) d.s.x :=
  (h.cd.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)

lemma add (k : d.Angle ψ γ) : d.Angle (φ + ψ) (β + γ) := by
  have e : fderiv ℝ (φ + ψ) =ᶠ[𝓝 d.s.x] fderiv ℝ φ + fderiv ℝ ψ := by
    filter_upwards [h.cd.eventually (by decide), k.cd.eventually (by decide)] with _ a b
    exact fderiv_add (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  refine ⟨h.cd.add k.cd,
    by simp [h.base, k.base], by simp [e.self_of_nhds, h.slope, k.slope], fun _ _ => ?_⟩
  simp [e.fderiv_eq, fderiv_add h.fd k.fd, h.flat, k.flat, e.self_of_nhds]

lemma start (a : d.SetUp) : φ (d.path d.t) = 0 := by rw [a.path_t, h.base]

lemma rate (a : d.SetUp) : deriv (fun q => φ (d.path q)) d.t = β :=
  (((show DifferentiableAt ℝ φ (d.path d.t) by
    rw [a.path_t]; exact h.diff).hasFDerivAt.comp_hasDerivAt d.t a.deriv_t).deriv.trans
      (by rw [a.path_t, h.slope]))

lemma chirp [CurvatureAPI] [ConformalAPI] (a : d.Staff n) (gd : Good d.s.g) (e : β = 0) :
    (deriv (deriv (fun q => φ (d.path q))) d.t).re = 0 := by
  have l : ∀ᶠ q in 𝓝 d.t, HasDerivAt d.path (d.travel q) q :=
    ((show IsOpen (uIoo d.a d.b) from isOpen_Ioo).eventually_mem a.inside).mono fun q m => by
      rw [travel, jacmat_mulVec]; exact a.path_deriv (uIoo_subset_uIcc_self m)
  apply (straight a gd).chirp l
  · rw [a.path_t]; exact h.cd
  · rw [a.path_t]; exact h.flat
  · rw [l.self_of_nhds.unique a.deriv_t, a.path_t, h.slope, e, Complex.ofReal_zero]

end Angle

end Deck
end

/-! ## Two scales around the event -/

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom _root_.Filter
open _root_.Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open _root_.Set
variable [Zoom] [Depth] [Early] [Slow]

/-! ## Dew: smooth control throughout mist -/

scoped notation "δₘ" => r ^ (0.4 : ℝ)

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x y z : Hy E}

def Mist (x y : Hy E) : Prop := dist x y ≲[subp] δₘ
namespace Mist

section
omit [Early] [Slow] [NormedSpace ℝ E]

lemma bound (h : Mist x y) : dist x y ≲[subp] δₘ := h

lemma sub (h : Mist x y) : ‖x - y‖ ≲[subp] δₘ := by simpa [dist_eq_norm] using h.bound

lemma of_sub (h : ‖x - y‖ ≲[subp] δₘ) : Mist x y := by simpa [Mist, dist_eq_norm]

lemma of_eq (e : Ev (x = y)) : Mist x y := Budget.Bound.trans
    (.of_ev_eq (e.mono fun k => dist_eq_zero.mpr k)) (show 0 ≲[subp] δₘ by ugrow [])

lemma refl : Mist x x := of_eq (.of_forall rfl)

lemma symm (h : Mist x y) : Mist y x := by simpa [Mist, dist_comm] using h

lemma trans (h : Mist x y) (k : Mist y z) : Mist x z := by
  have m : Ev (0 ≤ dist x z ∧ dist x z ≤ dist x y + dist y z) :=
    .of_forall ⟨dist_nonneg, dist_triangle ..⟩
  unfold Mist at *; ugrow [h, k, m]

end

section
omit [Early] [Slow]

lemma pair (h : Mist x y) {u v : Hy F} (k : Mist u v) : Mist (x, u) (y, v) := by
  exact of_sub ((AllJetAt.const (x := fun [UIdx] => (0 : ℝ)) h.sub).prodMk (.const k.sub)).val

lemma fst {u v : Hy (E × F)} (h : Mist u v) : Mist u.1 v.1 := by
  exact of_sub (AllJetAt.const (x := fun [UIdx] => (0 : ℝ)) h.sub).fst.val

lemma snd {u v : Hy (E × F)} (h : Mist u v) : Mist u.2 v.2 := by
  exact of_sub (AllJetAt.const (x := fun [UIdx] => (0 : ℝ)) h.sub).snd.val

lemma pi {ι : Type} [Fintype ι] {u v : Hy (ι → E)}
    (h : ∀ i, Mist (u i) (v i)) : Mist u v := pi_dist h

end

omit [NormedSpace ℝ E] in
lemma tiny (h : Mist x y) : dist x y ≺[subp] 1 := by ugrow [h.bound, pitch]

omit [Early] [Slow] in
lemma seg (h : Mist y x) (m : Ev (z ∈ segment ℝ x y)) : Mist z x := by
  have e : Ev (0 ≤ dist z x ∧ dist z x ≤ dist y x) :=
    m.mono fun t => ⟨dist_nonneg, (convex_closedBall x (dist y x)).segment_subset
      (Metric.mem_closedBall_self dist_nonneg) (by simp) t⟩
  unfold Mist at *; ugrow [e, h]

omit [NormedSpace ℝ E] in
lemma of_nhds (h : Mist y x) (s : Std 2 x) {P : Hy (E → Prop)}
    (p : Std 2 P) (a : Ev (∀ᶠ z in 𝓝 x, P z)) : Ev (P y) := by
  choose! R pos ok using fun x (P : E → Prop)
    (h : ∀ᶠ z in 𝓝 x, P z) => Metric.eventually_nhds_iff.mp h
  have b : Ev (0 < R x P) := a.mono (fun e => pos _ _ e)
  have c : R x P ≐[subp] 1 := full (by ustd [s, p]) (b.mono (fun k => k.ne'))
  have l : Ev (dist y x < R x P) := by ugrow [c, b, h.tiny]
  exact (a.and l).mono fun t => ok x P t.1 t.2

end Mist

/-- All-orders bounds on the mist around x. -/
def Dew (x : Hy E) (f : Hy (E → F)) := ∀ ⦃y : Hy E⦄, Mist y x → AllJetAt subp 1 f y

namespace Dew

variable {f : Hy (E → F)}

lemma of_std (s : Std 2 x) (u : Std 2 f) (h : ∀ n : ℕ, Ev (ContDiffAt ℝ n f x)) : Dew x f := by
  intro y m n
  have z := h n
  have b := m.of_nhds s (P := fun y => jnorm n f y < jnorm n f x + 1) (by ustd [s, u])
    (z.mono fun a => a.continuousAt_jnorm.eventually (gt_mem_nhds (lt_add_one _)))
  refine ⟨m.of_nhds s (P := fun y => ContDiffAt ℝ n f y) (by ustd [u])
    (z.mono fun a => a.eventually (by simp)), ?_⟩
  have c : jnorm n f x ≲[subp] 1 := cheap (by ustd [s, u])
  have p : Ev (0 ≤ jnorm n f y) := .of_forall (jnorm_nonneg ..)
  ugrow [c, p, b]

lemma smooth (s : Std 2 x) (u : Std 2 f) (h : Ev (ContDiffAt ℝ ∞ f x)) : Dew x f :=
  of_std s u (fun _ => h.mono fun a => a.of_le (WithTop.coe_le_coe.mpr le_top))

omit [Early] [Slow]

lemma here (h : Dew x f) : AllJetAt subp 1 f x := h .refl

lemma shift (h : Dew x f) (m : Mist y x) : Dew y f := fun _ e => h (e.trans m)

lemma point (h : Dew x f) (e : Ev (x = y)) : Dew y f := h.shift (Mist.of_eq e).symm

lemma fd (h : Dew x f) : Dew x (fderiv ℝ f) := fun _ m => (h m).fderiv

lemma mist (h : Dew x f) (m : Mist y x) : Mist (f y) (f x) := by
  have k := meanValue (fun _ s =>
    let a := h (m.seg s)
    ⟨(a 1).1.mono (fun l => l.differentiableAt (by decide)), a.fderiv.val⟩)
  exact .of_sub (by ugrow [k, m.bound])

lemma prod (h : Dew x f) {g : Hy (E → G)} (k : Dew x g) : Dew x
    (fun y => (f y, g y)) := fun _ m => (h m).prodMk (k m)

lemma post (h : Dew x f) {g : Hy (F → G)} (k : Dew (f x) g) : Dew x (fun y => g (f y)) :=
  fun _ m => (h m).comp_left (k (h.mist m))

end Dew
end

/-! ## Fast jets -/
section
open scoped BJ
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {x : Hy E} {f : Hy (E → F)} {A : Hy ℝ}

abbrev Rapid (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop := AllJetAt subp A (lens r f x) 0

namespace Rapid

section
omit [Early] [Slow]

lemma germ (h : Rapid A f x) {g : Hy (E → F)} (e : Ev (g =ᶠ[𝓝 x] f)) : Rapid A g x :=
  h.congr (e.mono fun k => k.comp_tendsto (show Tendsto (fun y => x + r • y) (𝓝 (0 : E)) (𝓝 x) by
    simpa using! (((continuous_const (y := x)).add (continuous_id.const_smul r)).tendsto (0 : E))))

lemma move (h : Rapid A f x) {y : Hy E} (e : Ev (x = y)) : Rapid A f y :=
  h.congr (e.mono fun k => EventuallyEq.of_eq (congrArg _ k.symm))

lemma black (e : Ev (f =ᶠ[𝓝 x] 0)) : Rapid A f x := germ AllJetAt.zero e

end

lemma cd (h : Rapid A f x) (n : ℕ) : Ev (ContDiffAt ℝ n f x) :=
  ((h n).1.and pitch.1).mono fun t => of_lens_cd t.1 t.2.ne'

lemma fd (h : Rapid A f x) : Rapid (r⁻¹ * A) (fderiv ℝ f) x := by
  refine (h.fderiv.const_smul (c := r⁻¹) (by ugrow [])).congr ?_
  filter_upwards [h.cd 1, pitch.1] with _ c n
  filter_upwards [lens_deriv r (by simpa using c)] with y d
  rw [d.fderiv, inv_smul_smul₀ n.ne']

lemma small (h : AllJetAt subp 1 f x) (e : Ev (f x = 0)) : Rapid r f x :=
  (lens_freeze h).congr (e.mono fun k => .of_forall fun _ => by simp [k])

lemma pre {g : Hy (F → G)} (h : Rapid A g (f x)) (k : AllJetAt subp 1 f x) :
    Rapid A (fun y => g (f y)) x := by
  let t : Hy (E → F) := fun y => r⁻¹ • (lens r f x y - f x)
  have s : AllJetAt subp 1 t 0 := by unfold t; bjet [lens_freeze k, pitch]
  refine (s.comp_left (h.congr_point (.of_forall (by simp [t])))).congr ?_
  exact pitch.1.mono fun p => .of_forall fun _ => by simp [t, lens, smul_inv_smul₀ p.ne']

end Rapid

/-! ## Comparing fast jets -/

structure Mirror (f g : Hy (E → F)) : Prop where
  image : AllJetAt subp 1 g 0
  err : AllJetAt subp δₘ (fun x => f x - g x) 0

namespace Mirror

variable {g k : Hy (E → F)}

lemma real (h : Mirror f g) : AllJetAt subp 1 f 0 := by
  simpa using (h.err.mono (by ugrow [pitch])).add h.image

section
omit [Early] [Slow]

lemma refl (h : AllJetAt subp 1 f 0) : Mirror f f :=
  ⟨h, by simp only [sub_self]; exact AllJetAt.zero⟩

lemma trans (h : Mirror f g) (a : Mirror g k) : Mirror f k :=
  ⟨a.image, by simpa using h.err.add a.err⟩

lemma plus (h : Mirror f g) (e : AllJetAt subp δₘ k 0) : Mirror (fun y => f y + k y) g :=
  ⟨h.image, by simpa only [sub_add_eq_add_sub] using h.err.add e⟩

lemma err_more (h : Mirror f g) (e : AllJetAt subp δₘ (fun y => k y - f y) 0) : Mirror k g :=
  by simpa using h.plus e

lemma same (h : Mirror f g) (e : Ev (k =ᶠ[𝓝 0] f)) : Mirror k g :=
  ⟨h.image, h.err.congr (e.mono fun k => k.sub (.refl _ _))⟩

lemma image_eq (h : Mirror f g) (e : Ev (k = g)) : Mirror f k := h.trans ⟨h.image.congr
    (e.mono EventuallyEq.of_eq),
      AllJetAt.zero.congr (e.mono fun m => .of_forall fun _ => by dsimp; rw [m, sub_self])⟩

lemma add (h : Mirror f g) {u v : Hy (E → F)} (a : Mirror u v) : Mirror
    (fun y => f y + u y) (fun y => g y + v y) :=
  ⟨h.image.add a.image, by simpa only [add_sub_add_comm] using h.err.add a.err⟩

lemma map (h : Mirror f g) (L : F →L[ℝ] G) : Mirror (fun y => L (f y)) (fun y => L (g y)) :=
  ⟨h.image.map L, by simpa using h.err.map L⟩

lemma neg (h : Mirror f g) : Mirror (fun y => -f y) (fun y => -g y) :=
  h.map (-ContinuousLinearMap.id ℝ F)

lemma sub (h : Mirror f g) {u v : Hy (E → F)} (a : Mirror u v) : Mirror
    (fun y => f y - u y) (fun y => g y - v y) :=
  by simpa [sub_eq_add_neg] using h.add a.neg

lemma prod (h : Mirror f g) {u v : Hy (E → G)} (a : Mirror u v) : Mirror (fun y => (f y, u y))
    (fun y => (g y, v y)) := ⟨h.image.prodMk a.image, h.err.prodMk a.err⟩

end

lemma ap {u v : Hy (E → F →L[ℝ] G)} (a : Mirror u v) (h : Mirror f g) : Mirror
    (fun y => u y (f y)) (fun y => v y (g y)) := by
  refine ⟨by simpa using a.image.clm_apply h.image, ?_⟩
  simpa using (show AllJetAt subp δₘ
    (fun y => (u y - v y) (f y) + v y (f y - g y)) 0 by bjet [a.err, h.real, a.image, h.err])

lemma bil {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : Mirror f g) {u v : Hy (E → G)} (a : Mirror u v)
    (L : F →L[ℝ] G →L[ℝ] H) : Mirror (fun y => L (f y) (u y)) (fun y => L (g y) (v y)) :=
      (h.map L).ap a

lemma cs [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {u v : Hy (E → ℂ)} (a : Mirror u v) (h : Mirror f g) : Mirror
      (fun y => u y • f y) (fun y => v y • g y) := by
  refine ⟨by bjet [a.image, h.image], ?_⟩
  simpa [smul_sub, sub_smul] using (show AllJetAt subp δₘ
    (fun y => (u y - v y) • f y + v y • (f y - g y)) 0 by bjet [a.err, h.real, a.image, h.err])

omit [Early] [Slow] in
lemma value (h : Mirror f g) : Mist (f 0) (g 0) := .of_sub h.err.val

lemma freeze (h : AllJetAt subp 1 f x) {v : Hy F} (m : Mist (f x) v) :
    Mirror (lens r f x) (fun _ => v) := by
  have b : ‖v‖ ≲[subp] 1 := by
    have l := (show AllJetAt subp 1 (fun _ : E => f x) 0 from .const h.val).sub
      (.const (m.sub.trans (by ugrow [pitch])))
    simpa using l.val
  refine ⟨.const b, ?_⟩
  simpa using ((lens_freeze h).mono (by ugrow [pitch])).add (.const m.sub)

end Mirror

def lineWave (c : ℂ) (L : E →L[ℝ] ℂ) (y : E) := c * Complex.exp (Complex.I * L y)

private lemma exp_mist {φ : Hy (E → ℂ)} (h : AllJetAt subp δₘ φ x) (z : Ev (φ x = 0)) :
    AllJetAt subp δₘ (fun y => Complex.exp (φ y) - 1) x := by
  have k := exp_jet (h.mono (by ugrow [pitch])) z
  apply all_deriv (g := fun y => Complex.exp (φ y) • fderiv ℝ φ y)
  · bjet [k, h.fderiv]
  · exact Budget.Bound.trans (.of_ev_eq (z.mono fun e => by rw [e]; simp))
      (show 0 ≲[subp] δₘ by ugrow [])
  filter_upwards [(h 1).1] with _ c
  filter_upwards [c.eventually (by decide)] with y d
  exact (d.differentiableAt (by decide)).hasFDerivAt.cexp.sub_const 1

lemma Chiaroscuro.mirror {φ : Hy (E → ℂ)} (h : Chiaroscuro φ x)
    {L : Hy (E →L[ℝ] ℂ)} (m : Mist (fderiv ℝ φ x) L) :
    Mirror (fun y => cis r (lens r φ x y)) (lineWave (cis r (φ x)) L) := by
  apply Mirror.err_more _ (h.error.mono (by ugrow [pitch]))
  let l : Hy (E → ℂ) := fun y => Complex.I * (L - fderiv ℝ φ x) y
  have k : AllJetAt subp δₘ l 0 := by unfold l; bjet [m.symm.sub]
  have e : AllJetAt subp δₘ (fun y => photo r φ x y * (Complex.exp (l y) - 1)) 0 :=
    by bjet [h.photo_jet, exp_mist k (.of_forall (by simp [l]))]
  have t : AllJetAt subp δₘ (fun y => lineWave (cis r (φ x)) L y - photo r φ x y) 0 := by
    refine e.congr (.of_forall (.of_forall fun y => ?_))
    dsimp only
    rw [mul_sub, mul_one, photo, lineWave, mul_assoc, ← Complex.exp_add]
    simp [l, mul_sub]
  exact ⟨((Mirror.refl h.photo_jet).err_more t).real, by simpa using t.neg⟩
end

/-! ## Set up standard deck -/

open Spring (State pos mom)
namespace Deck

structure Session (d : Hy Deck) : Prop where
  std : Std 2 d
  lab : Lab d.s
  ok : Ev (d.SetUp)

variable {d : Hy Deck} {q : Hy ℝ}

namespace Session

variable (h : Session d)
include h

omit [Depth] [Slow] in
lemma staff (n : ℕ) : Ev (d.Staff n) := (h.ok.and (h.lab.cd _)).mono fun t => ⟨t.1, t.2⟩

omit [Depth] [Early] [Slow] in
lemma gd : Ev (Good d.s.g) := h.lab.reg.mono (·.good)

omit [Depth] [Slow] in
lemma cast {n j} (l : j + 8 ≤ n) : Ev (d.Cast j (d.home n)) :=
  (h.ok.and (h.lab.prep n)).mono fun t => ⟨t.1, l, t.2.val⟩

lemma in_arc (m : Mist q d.t) : Ev (q ∈ d.arc) :=
  m.of_nhds (by ustd [h.std]) (P := fun q => q ∈ d.arc) (by ustd [h.std]) (h.ok.mono fun a =>
    ((show IsOpen (uIoo d.a d.b) from isOpen_Ioo).eventually_mem a.inside).mono
      fun _ k => uIoo_subset_uIcc_self k)

lemma run : Dew (d.t, d.e) (Function.uncurry d.run) :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n => (h.staff n).mono fun a => a.run a.mem

lemma path : Dew d.t d.path :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n => (h.staff n).mono fun a => a.path_cd a.mem

lemma out : Dew d.e d.R.exit :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n => (h.staff n).mono fun a => a.out

lemma slide : Dew (d.z₀, d.t) (Function.uncurry d.slide) :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n =>
    (h.staff n).mono fun a => by rw [← d.center_t]; exact a.slide a.mem a.mem

lemma walk : Dew (d.z₀, d.b) (Function.uncurry d.slide) :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n =>
    (h.staff n).mono fun a => by rw [← d.center_t]; exact a.slide a.mem right_mem_uIcc

lemma tail : Dew d.z₀ d.tail :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n =>
    (h.staff n).mono fun a => by rw [← d.center_t]; exact a.tail a.mem

lemma spread : Dew d.z₀ d.spread :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n =>
    (h.staff n).mono fun a => by rw [← d.center_t]; exact a.spread a.mem

lemma tangent : Dew d.z₀ d.tangent :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n =>
    (h.staff n).mono fun a => by rw [← d.center_t]; exact a.tangent a.mem

lemma ge : Dew d.z₀ (fun z => d.g (pos z)) :=
  .of_std (by ustd [h.std]) (by ustd [h.std]) fun n => (h.staff n).mono fun a => a.ge.contDiffAt

lemma point : Dew d.z₀ d.point := .smooth (by ustd [h.std])
    (by ustd [h.std]) (.of_forall d.point_cd.contDiffAt)

omit [Depth] [Early] [Slow] in
lemma base : Ev (d.point d.z₀ = d.s.x) := h.ok.mono (·.base)

lemma center (m : Mist q d.t) : Mist (d.center q) d.z₀ :=
  (h.run.mist (m.pair .refl)).trans (.of_eq (.of_forall d.center_t))

lemma on_path (m : Mist q d.t) : Mist (d.path q) d.s.x :=
  (h.point.mist (h.center m)).trans (.of_eq h.base)

omit [Depth] [Early] [Slow] in
lemma seen (w : Ev (q ∈ d.arc)) : Ev (d.path q ∈ d.s.Y) := (h.ok.and w).mono fun t => t.1.path q t.2

omit [Depth] [Slow] in
lemma run_c (w : Ev (q ∈ d.arc)) : Ev (ContinuousAt (d.run q) d.e) :=
  ((h.staff 0).and w).mono fun t => (t.1.run_x t.2).continuousAt

end Session
end Deck

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [Depth] [Early] [Slow] in
lemma freeze_right {f : Hy (E → F → G)} {x : Hy E} {y : Hy F} {A : Hy ℝ}
    (h : AllJetAt subp A (Function.uncurry f) (x, y)) : AllJetAt subp A (f x) y := by
  apply h.comp_centered (f := fun y => (x, y))
  simp only [Prod.mk_sub_mk, sub_self]
  have i : AllJetAt subp 1 (fun z => -y + z) y := AllJetAt.comp_add_left
    (-y) (AllJetAt.id (by simp; ugrow []))
  exact AllJetAt.zero.prodMk
    (i.congr (.of_forall (.of_forall (fun _ => (sub_eq_add_neg ..).trans (add_comm ..)))))

end

lemma Mist.width {x y : Hy (V 4)} (m : Mist x y) : dist x y ≺[subp] width r :=
  by unfold Gaussian.width; ugrow [m.bound, pitch]

namespace Deck

variable {d : Hy Deck} {q : Hy ℝ}

lemma Session.run_x (h : Session d) (m : Mist q d.t) : AllJetAt subp 1
    (d.run q) d.e := freeze_right (h.run (m.pair .refl))

/-! ## The mist interval absorbs supports -/

structure Play (d : Hy Deck) (v : Hy Voice) (a : Hy Recording) : Prop extends Session d where
  tape : Tape d.s v a
  axis : Ev (v.L =ᶠ[𝓝 d.s.x] d.north)

def Ring (d : Deck) (r : ℝ) := Icc (d.t - r ^ (0.4 : ℝ)) (d.t + r ^ (0.4 : ℝ))

omit [Early] [Slow] in
lemma ring_mist (w : Ev (q ∈ d.Ring r)) : Mist q d.t := by
  have e : Ev (dist q d.t ≤ δₘ ∧ 0 ≤ dist q d.t) := w.mono fun k => ⟨by
    rw [Real.dist_eq]; exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr k.2, sub_le_comm.mp k.1⟩,
      dist_nonneg⟩
  unfold Mist; ugrow [e]

namespace Play

variable {v : Hy Voice} {a : Hy Recording} (h : Play d v a)
include h

lemma supported (w : Ev (q ∈ d.arc)) (m : Ev (d.path q ∈ tsupport a.u)) : Ev (q ∈ d.Ring r) := by
  choose! c k using fun (d : Deck) (h : d.SetUp) (v : Voice) (s : Script d.s v)
    (e : v.L d.s.x = d.north d.s.x) => h.clearance s e
  have b : c d v ≲[subp] 1 := cheap (by ustd [h.std, h.tape.std])
  have e : Ev (|q - d.t| ≤ |c d v| * r ^ (0.49995 : ℝ)) := by
    filter_upwards [w, m, h.ok, h.axis, h.tape.script, h.tape.played.support] with _ w m ok ax s u
    have t := u m
    have l : d.s.α < 1 → d.clock q ≤ v.hi := path_hi t.1.2.le
    have z := k d ok v s ax.self_of_nhds q w l
    have g : dist (d.path q) (d.needle v q) < r ^ (0.49995 : ℝ) * rad (d.needle v q) := t.2
    have yr : 0 < rad (d.needle v q) := lt_of_le_of_ne (rad_nonneg _)
      (by intro e; rw [← e, mul_zero] at g; exact not_lt_of_ge dist_nonneg g)
    apply le_of_mul_le_mul_right _ yr
    rw [mul_assoc]
    exact z.trans (mul_le_mul (le_abs_self _) g.le dist_nonneg (abs_nonneg _))
  have t : Ev (|q - d.t| ≤ δₘ) := by ugrow [b, e, pitch]
  exact t.mono fun k => ⟨sub_le_comm.mp (abs_sub_le_iff.mp k).2,
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp k).1⟩

variable [Flight.TrailTheory]

lemma model (m : Mist q d.t) : Model (d.path q) a.φ a.A (concert d.s a) :=
  h.tape.replay_model (h.seen (h.in_arc m)) (h.on_path m).width

omit [Flight.TrailTheory] in
lemma misses (w : Ev (q ∈ d.arc)) (m : Ev (q ∉ d.Ring r)) : Ev (d.path q ∉ tsupport a.u) :=
  ev_not.mpr fun y => ev_not.mp m (h.supported w y)

lemma off (w : Ev (q ∈ d.arc)) (m : Ev (q ∉ d.Ring r)) : Ev (concert d.s a =ᶠ[𝓝 (d.path q)] 0) :=
  ((h.tape.clean (h.seen w)).and (h.misses w m)).mono fun t => t.1.trans
    (notMem_tsupport_iff_eventuallyEq.mp t.2)

end Play

/-- Lower-binder-count metadata for pair readings. -/
structure KeyPair where
  v : Voice
  w : Voice
  a : Recording
  b : Recording
  c : Chord

def piece (d : Deck) (p : KeyPair) : Trio := ⟨concert d.s p.a, concert d.s p.b, p.c.w⟩

def KeyPair.phase (p : KeyPair) := p.a.φ + p.b.φ

section
variable (d : Deck) (p : KeyPair)

def speed := d.bell.speed p.v + d.bell.speed p.w

def pitch3 := sp (d.bell.note p.v + d.bell.note p.w)

def hit := d.bell.hit p.v p.w

def sound (j : ℕ) := d.bell.rattle j p.v p.w
end

/-- A pair of probes through our event, using the chosen gauge axis. -/
structure Live (d : Hy Deck) (p : Hy KeyPair) : Prop extends Session d where
  release : Released d.s p.v p.w p.a p.b p.c
  left : Play d p.v p.a
  right : Play d p.w p.b

variable [Flight.TrailTheory] {p : Hy KeyPair}

namespace Live

variable (h : Live d p)
include h

omit [Early] [Slow] [Flight.TrailTheory] in
lemma duet : Duet d.s p.v p.w p.a p.b p.c := h.release.toDuet

lemma model (m : Mist q d.t) : Model (d.path q) p.phase (overtone r d.s p.a p.b) p.c.w :=
  h.release.model (h.seen (h.in_arc m)) (h.on_path m).width

lemma dark (w : Ev (q ∈ d.arc)) (m : Ev (q ∉ d.Ring r)) : Ev (Dark (d.piece p) (d.path q)) := by
  have k : Ev (d.path q ∉ tsupport p.c.w) := ev_not.mpr fun a =>
    ev_not.mp (h.left.misses w m) ((h.duet.mem (h.seen w) a).mono fun z => z.1)
  filter_upwards [h.left.off w m, h.right.off w m, k] with _ a b c
  exact ⟨a, b, notMem_tsupport_iff_eventuallyEq.mp c⟩

lemma off (w : Ev (q ∈ d.arc)) (m : Ev (q ∉ d.Ring r)) (j) : Ev (d.feed j r (d.piece p) q = 0) :=
  ((h.dark w m).and (h.run_c w)).mono fun t => t.1.off t.2 r

omit [Early] [Slow] [Flight.TrailTheory]

lemma speed_std : Std 2 (d.speed p) :=
  (show Std 2 (d.bell.speed p.v + d.bell.speed p.w) by
    ustd [h.std, h.left.tape.std, h.right.tape.std])

lemma pitch_std : Std 2 (d.pitch3 p) :=
  (show Std 2 (sp (d.bell.note p.v + d.bell.note p.w)) by
    ustd [h.std, h.left.tape.std, h.right.tape.std])

lemma hit_std : Std 2 (d.hit p) :=
  (show Std 2 (d.bell.hit p.v p.w) by ustd [h.std, h.left.tape.std, h.right.tape.std])

end Live

/-! ## Phase through arc and cut -/

section
variable (d : Deck)

def cut (q : ℝ) (x : Phase) := d.point (d.run q x)

def ink (φ : PhaseFun) (q : ℝ) := φ (d.path q)

def scrollPhase (φ : PhaseFun) (q : ℝ) (x : Phase) := φ (d.cut q x)

def stamp (v : V 3) : Phase →L[ℝ] ℂ := Complex.ofRealCLM.comp (spatial v)

end

namespace Session

variable (h : Session d)
include h

omit [Flight.TrailTheory]

lemma cut_dew : Dew (d.t, d.e) (Function.uncurry d.cut) :=
  h.run.post (h.point.point (.of_forall (d.center_t.symm)))

lemma view (m : Mist q d.t) : View (d.path q) (d.cut q) d.e :=
  ⟨.of_forall rfl, h.lab.openScene.near_size (h.on_path m).tiny,
    freeze_right (h.cut_dew (m.pair .refl))⟩

lemma state (m : Mist q d.t) : View (d.path q) d.point (d.center q) :=
  ⟨.of_forall rfl, (h.view m).size, h.point (h.center m)⟩

lemma track (m : Mist q d.t) : View (d.path q) d.path q := ⟨.of_forall rfl,
    (h.view m).size, h.path m⟩

end Session

structure Melody (d : Hy Deck) (φ : Hy PhaseFun) (v : Hy (V 3))
    (β : Hy ℝ) : Prop extends Session d where
  angle : Ev (d.Angle φ β)
  sharp : Ev (fderiv ℝ (d.scrollPhase φ d.t) d.e = stamp v)
  sign {q : Hy ℝ} : Mist q d.t → Ev (0 ≤ (d.ink φ q).im)
  joint : Dew (d.t, d.e) (Function.uncurry (d.scrollPhase φ))

omit [Flight.TrailTheory] [Early] [Slow] in
lemma Mist.map_std {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Hy E} (m : Mist x y) (L : E →L[ℝ] F) : Mist (L x) (L y) := .of_sub (by
  simp only [← map_sub]
  exact ((AllJetAt.const (x := fun [UIdx] => (0 : ℝ)) m.sub).map L).val)

namespace Melody

variable {φ ψ : Hy PhaseFun} {v w : Hy (V 3)} {β γ : Hy ℝ} (h : Melody d φ v β)
include h

omit [Flight.TrailTheory] in
lemma dew : Dew d.t (d.ink φ) := by
  have k : Dew d.t (fun q => (q, d.e)) := .smooth (by ustd [h.std]) (by ustd [h.std])
    (.of_forall (contDiffAt_id.prodMk contDiffAt_const))
  exact k.post h.joint

section
omit [Flight.TrailTheory] [Early] [Slow]

lemma stage (m : Mist q d.t) : Chiaroscuro (d.scrollPhase φ q) d.e :=
  ⟨freeze_right (h.joint (m.pair .refl)), h.sign m⟩

lemma diff : Ev (DifferentiableAt ℝ (d.scrollPhase φ d.t) d.e) :=
  ((h.stage .refl).slow 1).1.mono fun c => c.differentiableAt (by decide)

lemma add (k : Melody d ψ w γ) : Melody d (φ + ψ) (v + w) (β + γ) := by
  refine ⟨h.toSession, (h.angle.and k.angle).mono (fun t => t.1.add t.2), ?_, fun m =>
    ((h.sign m).and (k.sign m)).mono (fun t => add_nonneg t.1 t.2),
      fun _ m => (h.joint m).add (k.joint m)⟩
  filter_upwards [h.diff, k.diff, h.sharp, k.sharp] with _ a b c e
  show fderiv ℝ (d.scrollPhase φ d.t + d.scrollPhase ψ d.t) d.e = _
  rw [fderiv_add a b, c, e]
  apply DFunLike.ext; intro x
  show Complex.ofReal (v ⬝ᵥ x.1) + Complex.ofReal (w ⬝ᵥ x.1) = Complex.ofReal ((v + w) ⬝ᵥ x.1)
  rw [add_dotProduct, Complex.ofReal_add]

end

omit [Flight.TrailTheory] in
lemma mirror (m : Mist q d.t) :
    Mirror (fun y => cis r (lens r (d.scrollPhase φ q) d.e y))
      (lineWave (cis r (d.ink φ q)) (stamp v)) := by
  let L := (ContinuousLinearMap.compL ℝ _ _ ℂ).flip (ContinuousLinearMap.inr ℝ ℝ Phase)
  have p {q : Hy ℝ} (m : Mist q d.t) : Ev (fderiv ℝ (d.scrollPhase φ q) d.e = L
      (fderiv ℝ (Function.uncurry (d.scrollPhase φ)) (q, d.e))) :=
    (h.joint (m.pair .refl) 1).1.mono fun c =>
      ((c.differentiableAt (by decide)).hasFDerivAt.comp d.e
        ((hasFDerivAt_const q _).prodMk (hasFDerivAt_id _))).fderiv
  have t := Mist.map_std (h.joint.fd.mist (m.pair .refl)) L
  exact (h.stage m).mirror
    ((Mist.of_eq (p m)).trans (t.trans ((Mist.of_eq (p .refl)).symm.trans (.of_eq h.sharp))))

end Melody

namespace Play

variable {v : Hy Voice} {a : Hy Recording} (h : Play d v a)
include h

lemma angle : Ev (d.Angle a.φ (d.bell.speed v)) := by
  have m := h.tape.model (Mist.width .refl)
  filter_upwards [h.tape.phase_event, h.tape.played.phase.hess,
    m.slow.cd (.one m.mem) 2] with _ p e c
  refine ⟨c, p.1, by rw [grad_eq p.2, SetUp.speed], fun v w => ?_⟩
  rw [grad_eq p.2, Complex.ofReal_re]
  exact e v w

lemma sharp : Ev (fderiv ℝ (d.scrollPhase a.φ d.t) d.e = stamp (sp (d.bell.note v))) := by
  filter_upwards [h.angle, h.tape.phase_event, h.ok] with _ c p u
  let L : Phase →L[ℝ] V 4 := pos.comp (ContinuousLinearMap.inr ℝ ℝ Phase)
  have j := ((contDiff_place d.c).differentiable (by decide) d.y).hasFDerivAt.comp d.e
    (pos.hasFDerivAt.comp d.e ((hasFDerivAt_const d.t _).prodMk (hasFDerivAt_id _)))
  have j' : HasFDerivAt (d.cut d.t) ((fderiv ℝ (place d.c) d.y).comp L) d.e := by
    refine j.congr_of_eventuallyEq (.of_forall fun x => ?_)
    rw [cut, run_t]; rfl
  have y : d.cut d.t d.e = d.s.x := u.path_t
  have t : HasFDerivAt a.φ (fderiv ℝ a.φ d.s.x) (d.cut d.t d.e) :=
    by rw [y]; exact c.diff.hasFDerivAt
  show fderiv ℝ (a.φ ∘ d.cut d.t) d.e = _
  rw [(t.comp _ j').fderiv]
  apply DFunLike.ext; intro x
  simp only [ContinuousLinearMap.comp_apply, grad_eq p.2]
  exact congrArg Complex.ofReal
    ((d.bell.note_dot v (tx 0 x.1)).symm.trans (by rw [dot_tx, mul_zero, zero_add]; rfl))

lemma melody : Melody d a.φ (sp (d.bell.note v)) (d.bell.speed v) := by
  refine ⟨h.toSession, h.angle, h.sharp, fun m => (h.model m).im, ?_⟩
  intro z m
  let y : Hy (V 4) := d.cut z.1 z.2
  have k : Mist y d.s.x := (h.cut_dew.mist m).trans (.of_eq (h.ok.mono fun a => a.path_t))
  have v : View y (Function.uncurry d.cut) z :=
    ⟨.of_forall rfl, h.lab.openScene.near_size k.tiny, h.cut_dew m⟩
  exact v.slow (h.tape.model k.width).slow

end Play

lemma Live.melody (h : Live d p) : Melody d p.phase (d.pitch3 p) (d.speed p) := by
  have m := h.left.melody.add h.right.melody
  simpa only [pitch3, sp_add] using! m

/-! ## Fast snapshot through a cut at fixed q -/

omit [Flight.TrailTheory] in
lemma Melody.snapshot {φ : Hy PhaseFun} {v : Hy (V 3)} {β : Hy ℝ}
    (h : Melody d φ v β) {A u : Hy CField} {t : Hy (Jet2 (Ten ℂ))}
    (a : ∀ {q : Hy ℝ}, Mist q d.t → Model (d.path q) φ A u)
    (b : Mist (foil r φ A d.s.x) t)
    (m : Mist q d.t) :
    Mirror (lens r (fun x => snap r u (d.cut q x)) d.e)
    (fun x => lineWave (cis r (d.ink φ q)) (stamp v) x • t) := by
  have k : Dew d.t (fun q => foil r φ A (d.path q)) := fun _ m => (h.track m).slow (a m).foil_jet
  have l : Mist (foil r φ A (d.cut q d.e)) t :=
    (k.mist m).trans ((Mist.of_eq (h.ok.mono fun a => congrArg _ a.path_t)).trans b)
  exact ((h.mirror m).cs (Mirror.freeze ((h.view m).slow (a m).foil_jet) l)).err_more
    ((h.view m).fast (a m).snap_model)

/-! ## Abstract final test -/

variable {j n : ℕ}

/-- The measured slot response, before multiplying through by the jth power. -/
def measured (d : Deck) (n j : ℕ) (p : KeyPair) : Slot j :=
  response n d.s (d.observe j) (d.piece p).u (d.piece p).v (d.piece p).w

scoped notation "δₕ" => r ^ (0.55 : ℝ)

/-- For each pair: destroyed if speeds don't sum to zero; otherwise detects
if the detector sees the predicted flash. -/
structure Win (d : Hy Deck) (n : ℕ) (L : Hy (Slot j →L[ℝ] ℝ)) (p : Hy KeyPair) : Prop where
  diag : Ev (d.speed p = 0) → Ev (L (d.sound p j) ≠ 0) → δₕ ≲[subp] r ^ j * L (d.measured n j p)
  off : Ev (d.speed p ≠ 0) → r ^ j * L (d.measured n j p) ≺[subp] δₕ

namespace Test

variable {y : Hy (Slot j)} {D : Hy (Detector (Slot j))}
  (h : Session d) (m : Hidden n d.s (d.observe j) y D)

include h m in
omit [Flight.TrailTheory] [Depth] [Slow] in
lemma select [CurvatureAPI] (s : Std 2 y) (g : Ev (GoalSlot y)) :
    ∃ a b : Hy (ℕ → Voice), Std 2 a ∧ Std 2 b ∧ Ev (d.Listens (S - 3) D.L a b) := by
  choose! a b l using fun (d : Deck) (k : ℕ) (h : d.Staff k) (gd : Good d.s.g) (y : Slot j)
    (g : GoalSlot y) (D : Detector (Slot j)) (e : D.L y ≠ 0) => h.listens gd g e
  have u := Early.Sstd.mono (by decide : 1 ≤ 2)
  refine ⟨a d (S - 3) y D, b d (S - 3) y D,
    by ustd [h.std, u, s, m.std], by ustd [h.std, u, s, m.std], ?_⟩
  filter_upwards [g, m.blind, h.gd, h.ok, h.lab.high, Lab.late 3] with _ g v gd k r e
  exact l _ _ ⟨k, by simpa only [Nat.sub_add_cancel e] using r.cd⟩ gd _ g _ v.sees

include h in
omit [Depth] [Slow] [Flight.TrailTheory] in
lemma audition {a : Hy Voice} (s : Std 2 a) (l : Ev (d.Rigged (S - 3) a)) : Audition d.s a :=
  ⟨h.lab.openScene, s, l.mono (·.script), fun n =>
    (l.and (Lab.late (n + 3))).mono fun t => t.1.cd.of_le (Nat.le_sub_of_add_le t.2)⟩

include h m

lemma block [Gravity.API] [CurvatureAPI] [GeometryAPI] [PacketAPI]
    (s : Std 2 y) (g : Ev (GoalSlot y))
    (test : ∀ p : Hy KeyPair, Live d p → Win d n D.L p) : False := by
  obtain ⟨a, b, u, v, l⟩ := select h m s g
  obtain ⟨f, c, t⟩ := ensemble d.s
  let p : Hy (ℕ → ℕ → KeyPair) := fun i k => ⟨a i, b k, f (a i), f (b k), c (a i) (b k)⟩
  have idx {i : Hy ℕ} (e : Ev (i < D.d)) : Std 2 i := .of_mem_finite (s := Iio D.d)
    (by ustd [m.std]) (.of_forall (finite_Iio _)) e
  have z {i k : Hy ℕ} (e : Ev (i < D.d)) (r : Ev (k < D.d)) : Live d (p i k) := by
    have x := l.mono (·.left i); have y := l.mono (·.right k)
    have a := t.release (audition h (by ustd [u, idx e]) x)
      (audition h (by ustd [v, idx r]) y) (l.mono (·.split i k))
    exact ⟨h, a, ⟨h, a.left, x.mono (·.axis)⟩, h, a.right, y.mono (·.axis)⟩
  have rp : Ev (r ^ j ≠ 0) := pitch.1.mono fun n => pow_ne_zero _ n.ne'
  have bnd : r ^ j ≲[subp] 1 := by simpa using (show r ≲[subp] 1 by ugrow [pitch]).pow j
  refine m.impossible (fun i => f (a i)) (fun k => f (b k)) (fun i k => c (a i) (b k))
    (fun i k e r => ⟨_, _, (z e r).duet⟩) (A := δₕ / r ^ j) 1 (by ugrow [pitch, bnd, rp]) ?_ ?_
  · intro i e
    have k := (test _ (z e e)).diag (l.mono fun t => (t.station i i).mpr rfl) (l.mono (·.detects i))
    show _ ≲[subp] D.L (d.measured n j (p i i))
    ugrow [k, rp]
  · intro i k e f ne
    have j := (test _ (z e f)).off ((l.and ne).mono fun t => mt (t.1.station i k).mp t.2)
    show D.L (d.measured n _ (p i k)) ≺[subp] _
    ugrow [j, rp]

end Test

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
