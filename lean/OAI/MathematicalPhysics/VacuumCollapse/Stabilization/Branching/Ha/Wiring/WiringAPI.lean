module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring

open scoped Names

open_stabilization_methods

/-!
# Wiring estimates

`Wiring.API`: cubical estimates in the gauges on the channel profiles,
the signal sequences and the environment (including the contribution
from feedback). Also quadratic errors in their linearization, and
bounds for delay coefficients of linear wave operators.

## Guide

* Use `[Ha.Wiring.API]` (no parameters).
* Given `mix : Mix B b k base s` (wires controlled), get the bounds in
  `mix.bounds`. Then e.g.
  `mix.bounds.act hT hm` is the actuation bound for arbitrary signals,
  `mix.env hc hu hT` is the environment bound,
  `mix.denv hc hu hv hT` is its counterpart for the derivative.
  `hT` is a condition on the time interval for estimates; e.g.
  `Ev.of_forall Time.univ`. `hu`, `hv` are field estimates (`Touch`)
  on a set `R`, and `hc` says this covers the sensors and we are in a
  compact where the needed constraint function is smooth.
* `score_shrink`, `score_expand`, `touch_of_iso`, `CReady.of_smooth`,
  etc., help assemble inputs. See also `WiringGauge`.
* `mix.bounds.sensor_ws` and `sender_ws`: delay coefficients in mixed
  spacetime regularity gauges; also isotropic variants.
* `mix.signals_taylor`, `mix.env_taylor`, `mix.denv_point`, etc. use just
  a constant cube of scenes and no cube in the fields.
* For algebraic properties, timing, and regularity (in particular
  `Shape.env`, `Shape.denvξ`), see `Wiring` and `WiringAct`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching

open Set SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra
open SmoothBranching.Ground (Span Iso WS)
open scoped ContDiff ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

/-! ### Hypotheses -/

/-- Time domain suitable for actuation estimates. -/
structure Time (span : ℝ) (T : Set ℝ) : Prop where
  len : Span T
  listens : Listens span T

/-- Wires priced in a box. Controls self-produced profiles through
order `k`. Keep discrete keys and short-slab width fixed across a box. -/
structure Mix (B : Budget) (b : Hy Box) (k : ℕ)
    (base : Hy Setup) (s : HC Scene) : Prop where
  dim : Std 0 b.dim
  keys : Ev (b.At (base.Keys s.setup))
  shape : Ev (b.At (Shape ((k : ℕ∞) + 1) s))
  size : base.total + base.span ≲[B] 1
  score : s.sheet ≲g[B, (Score (k+1)).box b] 1

/-- `R` covers the sensors in `T` at every vertex. We use a single set across the box. -/
def Cover (b : Hy Box) (s : HC Scene) (T : Hy (Set ℝ)) (R : Hy (Set (V 4))) : Prop :=
  Ev (b.At (s.region T ⊆ R))

/-- Value box control and continuity on a sensor set. -/
structure Contact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Budget) (b : Hy Box) (R : Hy (Set (V 4))) (f : HC (Ground E)) (r : Hy ℝ) : Prop where
  cont : Ev (b.At (ContNear R f))
  value : ∀ z : Hy (V 4), Ev (z ∈ R) →
    f.uncurry z ≲g[B, Gauge.ofNorm.box b] r

/-- Field control through first derivatives. -/
structure Touch (B : Budget) (b : Hy Box) (R : Hy (Set (V 4)))
    (u : HC (Ground G)) (r : Hy ℝ) : Prop where
  cd : Ev (b.At (OneNear R u))
  jet : ∀ z : Hy (V 4), Ev (z ∈ R) →
    u.j1.uncurry z ≲g[B, Gauge.ofNorm.box b] r

/-- Constraint sensors only need the constraint function on bare environment
(before actuation) and first jet. Use an ordinary compact even for budgets allowing
infinite losses. -/
structure CReady (D : Doctrine) (b : Hy Box) (T : Hy (Set ℝ))
    (s : HC Scene) (R : Hy (Set (V 4))) (u : HC (Ground G)) : Prop where
  cover : Cover b s T R
  safe : ∃ K, IsCompact K ∧ (∀ y ∈ K, ContDiffAt ℝ ∞ D.C y) ∧
    Ev (b.At (∀ z ∈ R, (s.envBase.uncurry z, u.j1.uncurry z) ∈ K))

/-- Point (as opposed to box) readiness. -/
structure PointReady (D : Doctrine) (T : Hy (Set ℝ))
    (s : Hy Scene) (u : Hy (Ground G)) : Prop where
  cd : Ev (OneNear (s.region T) u)
  safe : ∃ K, IsCompact K ∧ (∀ y ∈ K, ContDiffAt ℝ ∞ D.C y) ∧
    Ev (∀ z ∈ s.region T, (s.envBase.uncurry z, u.j1.uncurry z) ∈ K)

/-- Point control (for a variation). -/
structure PointTouch (B : Budget) (R : Hy (Set (V 4))) (v : Hy (Ground G)) (r : Hy ℝ) :
    Prop where
  cd : Ev (OneNear R v)
  jet : ∀ z : Hy (V 4), Ev (z ∈ R) → ‖v.j1.uncurry z‖ ≲[B] r

/-! ### Bounds -/

structure Bounds (B : Budget) (b : Hy Box) (k : ℕ) (base : Hy Setup) (s : HC Scene) : Prop where
  envBase : s.envBase ≲g[B, (Iso k univ).box b] 1
  XWire (i : Hy ℕ) : s.XWire i ≲g[B, (Iso k univ).box b] 1
  CWire (i : Hy ℕ) : s.CWire i ≲g[B, (Iso k univ).box b] 1
  AWire (i : Hy ℕ) : s.AWire i ≲g[B, (Iso k univ).box b] 1
  scaleWire : s.scaleWire ≲g[B, (Iso k univ).box b] 1
  actuator (i : Hy ℕ) : s.actuator i ≲g[B, (Iso k univ).box b] 1

  act {T : Hy (Set ℝ)} (hT : Ev (Time base.span T))
      {m : HC (Signals ℝ)} {r : Hy ℝ}
      (hm : m ≲g[B, (level base.span T).box b] r) :
      s.act m ≲g[B, (Iso k T).box b] r

  collect {T : Hy (Set ℝ)} {R : Hy (Set (V 4))} (hR : Cover b s T R)
      {u : HC (Ground G)} {c : HC (Ground X)} {r : Hy ℝ}
      (hu : Contact B b R u r) (hc : Contact B b R c r) :
      s.collect u c ≲g[B, (level base.span T).box b] r

  localC {T : Hy (Set ℝ)} {R : Hy (Set (V 4))} {D : Doctrine} {u : HC (Ground G)}
      (hc : CReady D b T s R u) (hu : Touch B b R u 1) :
      Contact B b R (D.localC s u) 1

  dlocalC {T : Hy (Set ℝ)} {R : Hy (Set (V 4))} {D : Doctrine} {u v : HC (Ground G)}
      (hc : CReady D b T s R u) (hu : Touch B b R u 1)
      {r : Hy ℝ} (hv : Touch B b R v r) :
      Contact B b R (D.dlocalC s u v) r

  sensor_iso (d : HC Duty) {T : Hy (Set ℝ)} (hd : d.feed ≲g[B, (Iso k T).box b] 1)
      (i : Hy ℕ) :
      (d.delay s).sensor i ≲g[B, (Iso k T).box b] 1

  sender_iso (d : HC Duty) {T : Hy (Set ℝ)} {r : Hy ℝ}
      (hd : d.recv ≲g[B, (Iso k T).box b] r) (i : Hy ℕ) :
      (d.delay s).sender i ≲g[B, (Iso k T).box b] r

  sensor_ws (d : HC Duty) {T : Hy (Set ℝ)} {q : ℝ} {j : ℕ}
      (hd : d.feed ≲g[B, (WS q j T).box b] 1)
      (hq : 8 ≤ q) (hk : q + j + 1 ≤ k) (i : Hy ℕ) :
      (d.delay s).sensor i ≲g[B, (WS q j T).box b] 1

  sender_ws (d : HC Duty) {T : Hy (Set ℝ)} {q : ℝ} {j : ℕ} {r : Hy ℝ}
      (hd : d.recv ≲g[B, (WS q j T).box b] r)
      (hq : 8 ≤ q) (hk : q + j + 1 ≤ k) (i : Hy ℕ) :
      (d.delay s).sender i ≲g[B, (WS q j T).box b] r

/-- The wiring estimates. -/
class API : Prop where
  bounds {B : Budget} {b : Hy Box} {k : ℕ} {base : Hy Setup} {s : HC Scene}
      (mix : Mix B b k base s) :
      Bounds B b k base s

  /-- Taylor bound on signals. There is no restriction on allocator variation
  since it enters additively. -/
  signals_taylor {B : Budget} {b : Hy Box} {k : ℕ} {base : Hy Setup} {s : Hy Scene}
      (mix : Mix B b k base s) {T : Hy (Set ℝ)} {D : Doctrine} {u v : Hy (Ground G)}
      (hu : PointReady D T s u) (hv : PointTouch B (s.region T) v 1)
      {δ : Hy ℝ} (hδ : δ ≺[B] 1) (ξ : Hy (Slots ℝ)) :
      D.signals {(s : Scene) with xi := s.xi + δ • ξ} (u + δ • v)
        - D.signals s u - δ • D.dsignalsξ s u v ξ ≲g[B, level base.span T] δ^2

  touch_of_iso {B : Budget} {b : Hy Box} {T : Hy (Set ℝ)}
      {u : HC (Ground G)} {r : Hy ℝ}
      (hu : u ≲g[B, (Iso 1 T).box b] r)
      (hc : Ev (b.At (u.Class 1 T))) (ht : Ev (Span T)) :
      Touch B b {z | z 0 ∈ T} u r

namespace Mix

export API (bounds signals_taylor)
end Mix

export API (touch_of_iso)

variable {B : Budget} {b : Hy Box} {k : ℕ} {base : Hy Setup} {s : HC Scene}
variable {D : Doctrine} {T : Hy (Set ℝ)} {R : Hy (Set (V 4))}
variable {u v : HC (Ground G)} {r : Hy ℝ}

/-! ### Packing estimates -/

theorem Time.univ {span : ℝ} : Time span Set.univ :=
  ⟨.univ, .univ⟩

private theorem const_box {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {x : E} (hp : p.Valid) (hx : p.mem x) :
    x ≲g[B, p.box b] 1 :=
  ⟨_, Ev.of_forall (hp.box_const (hp.self hx) b), B.of_bound (.const _)⟩

theorem Mix.fixed (hb : Std 0 b.dim) {s : Scene} (hs : Shape ((k : ℕ∞) + 1) s)
    {P : ℝ} (hp : s.Periodic P) :
    Mix B b k s.setup s where
  dim := hb
  keys := Ev.of_forall fun _ => Setup.Keys.refl _
  shape := Ev.of_forall fun _ => hs
  size := B.of_bound (.const _)
  score := const_box Score_valid ((show Shape ((k+1 : ℕ) : ℕ∞) s by simpa using hs).score hp)

theorem Mix.of_le (mix : Mix B b k base s) {j : ℕ} (h : j ≤ k) : Mix B b j base s :=
  { mix with
    shape := mix.shape.mono fun hs _ hx =>
      (hs hx).of_le (add_le_add_left (by exact_mod_cast h) _)
    score := score_box_of_le mix.score (.of_forall (Nat.succ_le_succ h)) }

theorem Mix.vertex_const (mix : Mix B b k base s) {a : Hy (Finset ℕ)}
    (ha : Ev (a ⊆ b.axes)) : Mix B b k base (vertex a s) where
  dim := mix.dim
  keys := (mix.keys.and ha).mono fun h _ _ => h.1.vertex h.2
  shape := (mix.shape.and ha).mono fun h _ _ => h.1.vertex h.2
  size := mix.size
  score := (mix.score.vertex ha).const_box score_ev b

theorem score_basic {s : HC Setup} (hs : s.wires ≲g[B, (Setup.iso k).box b] 1)
    {ξ : HC (Slots ℝ)} (hξ : ξ ≲g[B, slotsGauge.box b] 1) (rate : ℝ) :
    Scene.sheet ⟨s, .basic rate, ξ⟩ ≲g[B, (Score k).box b] 1 := by
  refine score_box_iff.mpr ⟨hs, ?_, ?_, hξ⟩
  · change (Paint.basic rate).wires ≲g[B, (Iso k univ).box b] 1
    exact const_box Ground.Iso_valid
      ((Paint.basic_smooth rate).wires.iso (fun _ => rfl) zero_lt_one)
  · have hv : EvValid (Gauge.pi fun _ : ℤ => (Gauge.ofNorm : Gauge ℝ)) :=
      Ev.of_forall (Gauge.pi_valid fun _ => Gauge.ofNorm_valid)
    exact (hv.box b).zero

theorem score_shrink {s : HC Setup} (hs : s.wires ≲g[B, (Setup.iso k).box b] 1) :
    s.shrink.sheet ≲g[B, (Score k).box b] 1 :=
  score_basic hs (slots_ev.box b).zero _

theorem score_expand {s : HC Setup} (hs : s.wires ≲g[B, (Setup.iso k).box b] 1)
    {ξ : HC (Slots ℝ)} (hξ : ξ ≲g[B, slotsGauge.box b] 1) :
    (s.expand ξ).sheet ≲g[B, (Score k).box b] 1 :=
  score_basic hs hξ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_ev : EvValid (Gauge.ofNorm (E := E)) :=
  Ev.of_forall Gauge.ofNorm_valid

theorem box_value {f : HC (Ground E)} (h : f ≲g[B, (Iso k T).box b] r)
    {z : Hy (V 4)} (hz : Ev (z 0 ∈ T)) :
    f.uncurry z ≲g[B, Gauge.ofNorm.box b] r :=
  h.map (hz.mono fun hz _ h =>
    Gauge.box_map h ({ toFun := fun g : Ground E => g.uncurry z
                       map_add' := fun _ _ => rfl
                       map_smul' := fun _ _ => rfl } : Ground E →ₗ[ℝ] E)
      (fun _ h => Ground.Iso_eval h hz _))

theorem Touch.of_jet (hc : Ev (b.At (u.Class 1 T)))
    (hu : u.j1 ≲g[B, (Iso 0 T).box b] r) :
    Touch B b {z | z 0 ∈ T} u r where
  cd := hc.mono fun h _ hx _ hz => (h hx).at hz
  jet _ hz := box_value hu hz

theorem Touch.mono (h : Touch B b R u r) {R' : Hy (Set (V 4))} (he : Ev (R' ⊆ R)) :
    Touch B b R' u r where
  cd := (h.cd.and he).mono fun h _ hx => (h.1 hx).mono h.2
  jet z hz := h.jet z ((hz.and he).mono fun h => h.2 h.1)

theorem Touch.j1 (h : Touch B b R u r) : Contact B b R u.j1 r :=
  ⟨h.cd.mono fun h _ hx => (h hx).jet, h.jet⟩

theorem Touch.contact (h : Touch B b R u r) : Contact B b R u r where
  cont := h.cd.mono fun h _ hx => (h hx).cont
  value z hz :=
    (h.jet z hz).box_map norm_ev (LinearMap.fst ℝ _ _) fun _ h =>
      h.map (.of_forall fun _ h => (norm_fst_le _).trans h)

theorem Contact.zero : Contact B b R (0 : HC (Ground E)) r where
  cont := Ev.of_forall fun _ _ _ => continuousAt_const
  value _ _ := (norm_ev.box b).zero

theorem Cover.full : Cover b s T {z | z 0 ∈ T} :=
  Ev.of_forall fun _ _ h => h.2

/-! ### Environment bounds -/

namespace Mix

variable (mix : Mix B b k base s)

include mix in
theorem offset : s.offset ≲g[B, (level base.span T).box b] 1 := by
  obtain ⟨_,_,hb,hξ⟩ := score_box_iff.mp mix.score
  have hb' : s.paint.bias ≲g[B, (seqOn base.span T).box b] 1 :=
    hb.map (.of_forall fun _ h f hf => onFirst_of_pi (h f hf))
  exact level_box_iff.mpr
    ⟨(slotsOn_ev.box b).zero, (slotsOn_ev.box b).zero, slotsOn_box_of_slots hξ,
      (seqOn_ev.box b).neg hb'⟩

variable [API]
include mix

theorem readA (hR : Cover b s T R) (hu : Contact B b R u r) :
    s.setup.readA u ≲g[B, (slotsOn base.span T).box b] r :=
  (level_box_iff.mp (mix.bounds.collect hR hu Contact.zero)).2.2.1

variable (hc : CReady D b T s R u) (hu : Touch B b R u 1)
include hc hu

theorem signals :
    D.signals s u ≲g[B, (level base.span T).box b] 1 := by
  have hg := mix.bounds.collect hc.cover hu.contact (mix.bounds.localC hc hu)
  simp only [Doctrine.signals_eq]
  exact (level_ev.box b).add hg mix.offset

theorem env (hT : Ev (Time base.span T)) :
    D.env s u ≲g[B, (Iso k T).box b] 1 := by
  have hg := mix.bounds.act hT (mix.signals hc hu)
  have hbase : s.envBase ≲g[B, (Iso k T).box b] 1 :=
    mix.bounds.envBase.map (.of_forall fun _ h f hf =>
      Ground.Iso_mono (h f hf) (subset_univ _))
  exact (EvValid.box (Ev.of_forall Ground.Iso_valid) b).add hbase hg

variable (hv : Touch B b R v r)
include hv

theorem dsignals :
    D.dsignals s u v ≲g[B, (level base.span T).box b] r := by
  simp only [Doctrine.dsignals_eq]
  exact mix.bounds.collect hc.cover hv.contact (mix.bounds.dlocalC hc hu hv)

theorem denv (hT : Ev (Time base.span T)) :
    D.denv s u v ≲g[B, (Iso k T).box b] r :=
  mix.bounds.act hT (mix.dsignals hc hu hv)

variable {ξ : HC (Slots ℝ)} (hξ : ξ ≲g[B, (slotsOn base.span T).box b] r)
include hξ

theorem dsignalsξ :
    D.dsignalsξ s u v ξ ≲g[B, (level base.span T).box b] r := by
  have ha : Signals.alloc ξ ≲g[B, (level base.span T).box b] r :=
    level_box_iff.mpr
      ⟨(slotsOn_ev.box b).zero, (slotsOn_ev.box b).zero, hξ, (seqOn_ev.box b).zero⟩
  -- `dsignals` in the expansion is itself an abbreviation.
  exact ((level_ev.box b).add (mix.dsignals hc hu hv) ha).box_congr
    (.of_forall fun _ => (D.dsignalsξ_eq s u v ξ).symm)

theorem denvξ (hT : Ev (Time base.span T)) :
    D.denvξ s u v ξ ≲g[B, (Iso k T).box b] r :=
  mix.bounds.act hT (mix.dsignalsξ hc hu hv hξ)

end Mix

/-! ### Ordinary compact sets -/

/-- A vertexwise absolute bound (not just bounded to some budget). -/
def SafeValues (b : Hy Box) (R : Hy (Set (V 4))) (f : HC (Ground E)) : Prop :=
  ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) → ∀ z : Hy (V 4), Ev (z ∈ R) →
    ‖(vertex a f).uncurry z‖ ≲ 1

theorem SafeValues.compact [FiniteDimensional ℝ E] {f : HC (Ground E)}
    (h : SafeValues b R f) :
    ∃ K, IsCompact K ∧ Ev (b.At (∀ z ∈ R, f.uncurry z ∈ K)) := by
  obtain ⟨t,ht,_,hv⟩ := norm_ev.uniform_const
    (fun p : Finset ℕ × V 4 => p.1 ⊆ b.axes ∧ p.2 ∈ R)
    (fun p => (vertex p.1 f).uncurry p.2) 1
    (fun p hp => gbound_ofNorm_iff.mpr (Budget.bound_base.mpr
      (h p.1 (hp.mono fun h => h.1) p.2 (hp.mono fun h => h.2))))
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp ht)
  refine ⟨_, isCompact_closedBall (0 : E) C, ?_⟩
  filter_upwards [hv,hC] with i hv hC
  intro _ hx z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [vertex_bits] using le_trans (hv (bits,z) ⟨hx,hz⟩) ((le_abs_self t).trans hC)

theorem Contact.safeValues {f : HC (Ground E)} (h : Contact .base b R f 1) :
    SafeValues b R f :=
  fun _ ha z hz => Budget.bound_base.mp (gbound_ofNorm_iff.mp ((h.value z hz).vertex ha))

theorem CReady.of_smooth (hd : ContDiff ℝ ∞ D.C) (hc : Cover b s T R)
    (he : SafeValues b R s.envBase) (hu : SafeValues b R u.j1) :
    CReady D b T s R u := by
  obtain ⟨K,hK,h₁⟩ := he.compact
  obtain ⟨L,hL,h₂⟩ := hu.compact
  refine ⟨hc, _, hK.prod hL, fun _ _ => hd.contDiffAt, ?_⟩
  exact (h₁.and h₂).mono fun h _ hx z hz => ⟨h.1 hx z hz, h.2 hx z hz⟩

theorem Mix.envBase_safe [API] (mix : Mix .base b k base s) : SafeValues b R s.envBase :=
  fun _ ha z _ => Budget.bound_base.mp (gbound_ofNorm_iff.mp
    ((box_value mix.bounds.envBase (z := z) (.of_forall trivial)).vertex ha))

/-! ### Single-vertex estimates -/

variable {s : Hy Scene} {u v : Hy (Ground G)}

theorem PointReady.ready (h : PointReady D T s u) :
    CReady D b T s (s.region T) u := by
  obtain ⟨K,hK,hK',hs⟩ := h.safe
  exact ⟨Ev.of_forall fun _ => Subset.rfl, K, hK, hK', hs.mono fun h _ _ => h⟩

theorem PointReady.point (h : PointReady D T s u) :
    PointTouch B (s.region T) u 1 := by
  refine ⟨h.cd, fun z hz => ?_⟩
  obtain ⟨K,hK,_,hs⟩ := h.safe
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine B.of_bound (bound_one_iff.mpr ⟨C, ?_⟩)
  filter_upwards [hs,hz] with i hs hz
  rw [abs_norm]
  exact hC (s.envBase.uncurry z, u.j1.uncurry z) (hs z hz)

theorem PointTouch.touch (h : PointTouch B R u r) :
    Touch B b R u r :=
  ⟨h.cd.mono fun h _ _ => h, fun z hz =>
    (gbound_ofNorm_iff.mpr (h.jet z hz)).const_box norm_ev b⟩

namespace Mix

variable [API] (mix : Mix B b k base s)
include mix

theorem act_point (hT : Ev (Time base.span T)) {m : Hy (Signals ℝ)}
    (hm : m ≲g[B, level base.span T] r) :
    s.act m ≲g[B, Iso k T] r :=
  (mix.bounds.act hT (hm.const_box level_ev b)).of_const_box

theorem env_point (hT : Ev (Time base.span T)) (hu : PointReady D T s u) :
    D.env s u ≲g[B, Iso k T] 1 :=
  (mix.env hu.ready hu.point.touch hT).of_const_box

theorem denv_point (hT : Ev (Time base.span T)) (hu : PointReady D T s u)
    (hv : PointTouch B (s.region T) v r) :
    D.denv s u v ≲g[B, Iso k T] r :=
  (mix.denv hu.ready hu.point.touch hv.touch hT).of_const_box

theorem denvξ_point (hT : Ev (Time base.span T)) (hu : PointReady D T s u)
    (hv : PointTouch B (s.region T) v r)
    {ξ : Hy (Slots ℝ)} (hξ : ξ ≲g[B, slotsOn base.span T] r) :
    D.denvξ s u v ξ ≲g[B, Iso k T] r :=
  (mix.denvξ hu.ready hu.point.touch hv.touch (hξ.const_box slotsOn_ev b) hT).of_const_box

theorem env_taylor (hT : Ev (Time base.span T)) (hu : PointReady D T s u)
    (hv : PointTouch B (s.region T) v 1)
    {δ : Hy ℝ} (hδ : δ ≺[B] 1) (ξ : Hy (Slots ℝ)) :
    D.env {(s : Scene) with xi := s.xi + δ • ξ} (u + δ • v)
      - D.env s u - δ • D.denvξ s u v ξ ≲g[B, Iso k T] δ^2 := by
  refine (mix.act_point hT (mix.signals_taylor hu hv hδ ξ)).congr (.of_forall ?_)
  intro
  rw [Scene.act_sub, Scene.act_sub, Scene.act_smul]
  let t := {(s : Scene) with xi := s.xi + δ • ξ}
  change _ = s.envBase + s.act (D.signals t (u + δ • v)) -
    (s.envBase + s.act (D.signals s u)) - _
  rw [add_sub_add_left_eq_sub]
  rfl

end Mix

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
