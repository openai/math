module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationEquipment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Middle-stage station solver

Internal API separating the construction of the raw shots and finite
solve from the actual applications. `Ready` is the desk correctness
predicate, assembled later from the rank condition. We prove the
tuning/frequency part of the desk theorem here from this predicate
(`Desk.api`).

Also common infrastructure: hit the meter estimates already with
the weaker station hypotheses in `Wiring`; varying, sizing and
centering desk input; measuring cubes with one axis; estimates for
column combinations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

section
namespace Stab
open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {n : ℕ} {B : Finset Meter}

namespace Feed

/-- External controls, in coordinates that are continuous at cold playback. -/
abbrev Socket :=
  (Frame.Rates × ℝ) × (Code.Node → ℝ) × (Hb.TiltKey → ℝ)

def socket (x : Feed) : Socket :=
  ((x.rates, x.k⁻¹), x.slip, x.tilt)

def charge : Gauge Socket :=
  .prod (.prod .ofNorm .ofNorm) (dialGauge.prod dialGauge)

lemma charge_valid : charge.Valid :=
  (Gauge.ofNorm_valid.prod Gauge.ofNorm_valid).prod (dialGauge_valid.prod dialGauge_valid)

end Feed

namespace Shot

/-- Variables of a shot, apart from the hardware, the external controls
and the auxiliary site data. -/
abbrev Pose (θ : Turf) (n : ℕ) (B : Finset Meter) :=
  ((V n × Volts B) × Entry) × Take.Image θ × Ground (EAlg.Ten ℝ)

def pose [Cusp.Engine] (t : Shot θ n B) : Pose θ n B :=
  (((t.delta, t.z), t.input), t.image, t.v)

def focus (θ : Turf) : Gauge (Pose θ n B) :=
  .prod (.prod (.prod .ofNorm .ofNorm) (Entry.gauge θ))
    ((Take.brightness θ).prod (Ground.Iso θ.pitch Set.univ))

theorem focus_valid : (focus (n := n) (B := B) θ).Valid :=
  ((Gauge.ofNorm_valid.prod Gauge.ofNorm_valid).prod (Entry.gauge_valid _)).prod
    ((Take.brightness_valid _).prod Ground.Iso_valid)

end Shot

namespace Desk

variable (d : Desk θ)

/-- Cubes for station estimates: take vertices near the reference,
setups and columns of recipe fixed across the cube, at most two
frequencies (only need two for first differences). -/
structure Panel (b : Hy Ultra.Box) (x : HC Feed) : Prop where
  dim : Ev (b.dim ≤ 6)
  variant {s : Hy (Finset ℕ)} : Ev (s ⊆ b.axes) → d.Variant (vertex s x)
  west : Ev (b.At (x.west = (vertex ∅ x).west))
  east : Ev (b.At (x.east = (vertex ∅ x).east))
  wires : Ev (b.At (x.recipe.wires = (vertex ∅ x).recipe.wires))
  rods : Ev (b.At (x.recipe.rods = (vertex ∅ x).recipe.rods))
  bias : Ev (b.At (x.recipe.bias = (vertex ∅ x).recipe.bias))
  two : Ev (∃ u v : ℝ, b.At (x.k = u ∨ x.k = v))
  seed : x.recipe.seed ≲g[(Entry.gauge θ).box b] 1
  socket : x.socket ≲g[Feed.charge.box b] 1

def Flat (b : Hy Ultra.Box) (x : HC Feed) : Prop :=
  Ev (b.At (x.slip = (vertex ∅ x).slip))

structure Sparks (b : Hy Ultra.Box) (z : HC (Volts B)) : Prop where
  small {s : Hy (Finset ℕ)} : Ev (s ⊆ b.axes) → ‖vertex s z‖ ≺₀ 1
  cube : z ≲g[Gauge.ofNorm.box b] 1

/-- Estimates on the raw solve. A secant estimate in the finite
parameters; mixed differences with slip fixed (otherwise no estimate
for readings). -/
structure RawLaw [Cusp.Engine] : Prop where
  center : d.deck.raw (d.base.center d.recipe) 0 = ⟨d.base, 0, 0⟩
  raw {x : Hy Feed} {z : Hy (Volts d.B)} :
    d.Variant x → ‖z‖ ≺₀ 1 → Ev ((d.deck.raw x z).z = z) ∧
      ‖(d.deck.raw x z).read‖ ≺₀ 1 ∧
      d.Flow x (d.deck.raw x z).read (d.deck.raw x z)
  cube {b : Hy Ultra.Box} {x : HC Feed} {z : HC (Volts d.B)} :
    d.Panel b x → Sparks b z →
    (d.deck.raw x z).pose ≲g[(Shot.focus θ).box b] 1 ∧
    (Flat b x → (d.deck.raw x z).read ≲g[Gauge.ofNorm.box b] 1)
  secant {x : Hy Feed} {z w : Hy (Volts d.B)} :
    d.Variant x → ‖z‖ ≺₀ 1 → ‖w‖ ≺₀ 1 →
    ‖(d.deck.raw x w).read - (d.deck.raw x z).read - (w - z)‖ ≺₀ ‖w - z‖

structure Resolve : Prop where
  small {x : Hy Feed} {y : Hy (Volts d.B)} :
    d.Variant x → ‖y‖ ≺₀ 1 →
    ‖d.deck.solve x y‖ ≺₀ 1 ∧ Ev ((d.deck.play x y).read = y)
  cube {b : Hy Ultra.Box} {x : HC Feed} {y : HC (Volts d.B)} :
    d.Panel b x → Flat b x → Sparks b y →
    d.deck.solve x y ≲g[Gauge.ofNorm.box b] 1

end Desk

/-! ## The solver role -/

namespace Desk

variable [Cusp.Engine] [Tracks] [Gear.Climate]

structure Ready (d : Desk θ) : Prop where
  equipped : Equipped d.base d.n d.r d.recipe d.plant
  air : d.base.OnAir
  raw : d.RawLaw
  resolve : d.Resolve

@[instance_reducible] def service : DeskService where
  Works := Ready

end Desk

end Stab
end

/-! ## Shortcuts for projections -/

section
namespace Ultra.GBound
open SmoothBranching SmoothBranching.Ultra SmoothBranching.Ultra.GBound

open Filter Topology

variable {E F : Type*} {p : Gauge E} {q : Gauge F} {R : Hy ℝ → Hy ℝ → Prop}
    {w : Budget} {b : Hy Box} {r : Hy ℝ}

section

variable {x : Hy (E × F)}

lemma deskF (h : GBound R (p.prod q) x r) : GBound R p x.1 r :=
  h.map (.of_forall fun _ hu => hu.1)

lemma deskS (h : GBound R (p.prod q) x r) : GBound R q x.2 r :=
  h.map (.of_forall fun _ hu => hu.2)

end

lemma deskEval {ι : Type*} {x : Hy (ι → E)}
    (h : GBound R (Gauge.pi (fun _ => p)) x r) (i : Hy ι) :
    GBound R p (x i) r :=
  h.map (.of_forall fun _ hu => hu.2 i)

section

variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma deskPair [GRel R w] (hp : p.Valid) (hq : q.Valid) {x : Hy (E × F)}
    (hf : GBound R p x.1 r) (hs : GBound R q x.2 r) :
    GBound R (p.prod q) x r :=
  (hp.evValid.prod_iff hq.evValid).mpr ⟨hf, hs⟩

variable {x : HC (E × F)}

lemma boxF (h : GBound R ((p.prod q).box b) x r) : GBound R (p.box b) x.1 r :=
  h.map (.of_forall fun _ hu => (Gauge.box_prod_iff.mp hu).1)

lemma boxS (h : GBound R ((p.prod q).box b) x r) : GBound R (q.box b) x.2 r :=
  h.map (.of_forall fun _ hu => (Gauge.box_prod_iff.mp hu).2)

lemma boxElt {ι : Type*} {y : HC (ι → E)}
    (h : GBound R ((Gauge.pi (fun _ => p)).box b) y r) (i : Hy ι) :
    GBound R (p.box b) (y i) r :=
  h.map (.of_forall fun _ hu => (Gauge.box_pi_iff.mp hu).2 i)

lemma boxPair [GRel R w] (hp : p.Valid) (hq : q.Valid)
    (hf : GBound R (p.box b) x.1 r) (hs : GBound R (q.box b) x.2 r) :
    GBound R ((p.prod q).box b) x r :=
  (hp.evValid.box_prod_iff hq.evValid).mpr ⟨hf, hs⟩

end

variable [SeminormedAddCommGroup E] {x : Hy E}

lemma deskOG : x ≲g[Gauge.ofNorm] r ↔ ‖x‖ ≲ r :=
  gbound_ofNorm_iff.trans Budget.bound_base

lemma deskLG : x ≺₀g[Gauge.ofNorm] r ↔ ‖x‖ ≺₀ r :=
  gbound_ofNorm_iff.trans Budget.little_base

lemma deskNear {v : E} :
    x - v ≺₀g[Gauge.ofNorm] 1 ↔ Near (𝓝 v) x :=
  deskLG.trans (little_one_iff.trans (by simp only [near_nhds_iff, dist_eq_norm]))

end Ultra.GBound
end

section
namespace Stab
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} {n : ℕ} {B : Finset Meter}

/-! ## Wiring -/

namespace Solver
open scoped SmoothBranching.Ultra.UPar

lemma near_dial {ι : Type*} {x : Hy (ι → ℝ)} {a : ι → ℝ} (h : x - a ≺₀g[dialGauge] 1)
    (i : ι) : Near (𝓝 (a i)) (x i) :=
  GBound.deskNear.mp (h.deskEval i)

lemma near_slots {x : Hy (Ha.Slots ℝ)} {a : Ha.Slots ℝ} (h : x - a ≺₀g[slotGauge] 1) :
    Near (𝓝 a) x :=
  near_pi.mpr fun i => near_pi.mpr fun j => near_dial (h.deskEval i) j

lemma pitch_le_sound : θ.pitch ≤ θ.sound := Nat.sub_le ..

lemma S_large (hθ : θ.Valid) : 100000000000 ≤ θ.S := by upar at hθ.tower

lemma sound_sub (hθ : θ.Valid) : θ.sound ≤ θ.S - 10000 := by
  have := S_large hθ
  unfold Turf.sound
  omega

lemma pitch_sound (hθ : θ.Valid) : θ.pitch + 1000000 ≤ θ.sound := by
  have := S_large hθ
  unfold Turf.pitch Turf.sound Turf.cash
  omega

lemma pitch_S (hθ : θ.Valid) : θ.pitch ≤ θ.S - 100 := by
  exact pitch_le_sound.trans ((sound_sub hθ).trans (Nat.sub_le_sub_left (by decide) _))

open Branching.Stab.MR SmoothBranching.Stab.MR Branching.EAlg SmoothBranching.EAlg

private theorem recv_clean {s : Console θ} (he : s.Union ⊤ θ.pitch) (i : ℕ) :
    Clean 6 Set.univ (s.east.recvA i) :=
  fun _ _ => (he.studio.setup.smooth.recvA i).cd.contDiffAt.of_le (by
    simp)

theorem makeWiring [Cusp.Engine] [IsoAPI] [MeterAPI] : WiringAPI where
  arms hw hon he :=
    { toReads := hw.reads
      works := hw.works
      period := by rw [hw.period]; exact hon.period
      east_works := hw.east_works
      slicedI := fun x hx => (Reduced.sliced_decode _).mpr
        (hon.studio.good _ _ (hw.west _ hx))
      slicedE := fun x hx => (Reduced.sliced_decode _).mpr
        (he.studio.good _ _ (hw.east _ hx))
      u := IsoAPI.clean (hw.depth.trans pitch_le_sound) hon.sound
      v := IsoAPI.clean hw.depth he.iso
      recvA := recv_clean he }
  following h hon he hp hd hair :=
    { job := h.job
      kit := h.kit
      device := h.device
      P := h.near.period
      span := h.east.keys.mono (fun hk => hk.span.symm)
      period := by
        filter_upwards [h.near.period, hair] with i hP ha
        rw [hp, ← hP]
        exact ha.on.period
      u := IsoAPI.small_approach (hd.trans (pitch_S hon.valid))
        (IsoAPI.clean (hd.trans pitch_le_sound) hon.sound) h.near.image.deskF
      v := IsoAPI.small_approach hd (IsoAPI.clean hd he.iso) h.v
      recvA := MeterAPI.recvA (recv_clean he) (by have := S_large hon.valid; omega) h.east.wires
      xi := near_slots h.xi
      knobs := fun i _ => near_dial h.knobs i
      slip := fun i _ => ⟨near_dial h.slip i, hair.mono fun ha => ha.nonneg i⟩
      tilt := fun i _ => near_dial h.tilt i }

end Solver

namespace Console.Wired

variable [Cusp.Engine] [MR.MeterAPI] [WiringAPI]
variable {s : Console θ} {U} (h : s.Wired U) (hon : s.On) (he : s.Union ⊤ θ.pitch)
include h hon he

lemma read_tends {t : Hy (Shot θ n B)} (hb : s.board = B)
    (hc : s.Close t.toConsole) (ha : Ev t.OnAir) :
    Near (𝓝 (fun i : B => s.outputs i)) t.read :=
  near_pi.mpr fun i => (h.arms hon he).tends (hc.following hon he h.period h.depth ha)
    (show i.val ∈ s.board by rw [hb]; exact i.prop)

end Console.Wired

/-! ## Finiteness and centering -/

section
open Branching.Ha SmoothBranching.Ha

section
open scoped VacuumCollapse.Extensions.Matrix
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

lemma Solver.same_setup (s : Setup) (k : ℕ) : Setup.Approx k s s where
  keys := Ev.of_forall ⟨rfl, rfl, rfl, rfl⟩
  wires := by
    simp only [sub_self]
    have hp : (Setup.iso k).Valid := Gauge.pi_valid fun _ => Ground.Iso_valid
    exact ⟨0, Ev.of_forall hp.zero, GRel.zero⟩
  upper ε h := Ev.of_forall (by intro; constructor <;> exact Metric.self_subset_thickening h _)

end

lemma Entry.Ready.finite {P} {s : Setup} {keys} {e : Entry}
    (h : e.Ready P s keys) (hs : s.Periodic P) (θ : Turf) : (Entry.gauge θ).mem e := by
  obtain ⟨K, hK⟩ := Finite.exists_le
    (fun j : s.cells P => ‖e.2.1 j.val.1 j.val.2‖)
  obtain ⟨M, hM⟩ := Finite.exists_le (fun k : keys => ‖e.2.2 k‖)
  let r := max (Weyl.size (Page.cost θ) e.1) (max K M)
  have hr : 0 ≤ r := (Weyl.size_nonneg _ _).trans (le_max_left ..)
  have hx : slotGauge e.2.1 r := by
    refine ⟨hr, fun j => ⟨hr, fun i => ?_⟩⟩
    change ‖e.2.1 j i‖ ≤ r
    rcases lt_or_ge i s.na with hi|hi
    · rw [← h.valid.emod j]
      exact (hK ⟨_, Setup.emod_cell hs hi j⟩).trans
        ((le_max_left ..).trans (le_max_right ..))
    · rwa [h.valid.2 j i hi, norm_zero]
  have hy : dialGauge e.2.2 r := by
    refine ⟨hr, fun k => ?_⟩
    change ‖e.2.2 k‖ ≤ r
    by_cases hk : k ∈ keys
    · exact (hM ⟨k, hk⟩).trans ((le_max_right ..).trans (le_max_right ..))
    · rwa [h.off k hk, norm_zero]
  exact ⟨r, le_max_left .., hx, hy⟩

end

namespace Solver

lemma size_of_small {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    (hp : p.Valid) {a : E} (ha : p.mem a)
    {x : Hy E} (hx : x - a ≺₀g[p] 1) : x ≲g[p] 1 := by
  simpa only [sub_add_cancel] using hp.evValid.add hx.bound (hp.bound_const ha)

lemma scalar_little {x r : Hy ℝ} : x ≺₀g[Gauge.ofNorm] r ↔ x ≺₀ r := by
  rw [GBound.deskLG]
  simp only [Real.norm_eq_abs]
  constructor
  · exact (abs_same x).2.trans_little
  · exact (abs_same x).1.trans_little

end Solver

namespace Desk

open Solver

variable [Cusp.Engine] [Tracks] [Gear.Climate]

abbrev Safe (d : Desk θ) : Prop :=
  Equipped d.base d.n d.r d.recipe d.plant

variable {d : Desk θ}

namespace Safe

variable (h : d.Safe)
include h

lemma valid : θ.Valid := h.tuned.on.valid

lemma period : d.base.east.Periodic d.base.P := h.union.cipher.east.periodic

lemma coldStart {c : Hy Recipe} (hc : d.recipe.Faint d.base d.n d.r c) :
    d.Variant (d.base.center c) where
  cipher := Ev.of_forall h.union.cipher
  west := same_setup ..
  east := same_setup ..
  recipe := hc
  rates := by
    simp only [Console.center, sub_self, norm_zero]
    exact .zero
  range := Ev.of_forall (Or.inl ⟨h.cold.1, h.cold.2.1⟩)
  baffled he := by
    obtain ⟨_, hx⟩ := he.exists
    exact (hx h.cold.1).elim
  freq := by
    simp only [Console.center, h.cold.1, inv_zero]
    exact .zero
  slip := by
    simp only [Console.center, h.cold.2.1]
    exact dialGauge_valid.evValid.zero
  tilt := by
    simp only [Console.center, h.cold.2.2]
    exact dialGauge_valid.evValid.zero

lemma center : d.Variant (d.base.center d.recipe) :=
  h.coldStart (h.legal.faint _)

end Safe

namespace Variant

variable {x : Hy Feed} (hx : d.Variant x) (h : d.Safe)
include hx

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma rates_size : x.rates ≲g[Gauge.ofNorm] 1 :=
  size_of_small Gauge.ofNorm_valid ⟨_, le_rfl⟩ (GBound.deskLG.mpr hx.rates)

omit [Cusp.Engine] [Tracks] [Gear.Climate] in
lemma socket_size : x.socket ≲g[Feed.charge] 1 :=
  .deskPair (Gauge.ofNorm_valid.prod Gauge.ofNorm_valid) (dialGauge_valid.prod dialGauge_valid)
    (.deskPair Gauge.ofNorm_valid Gauge.ofNorm_valid hx.rates_size
      (scalar_little.mpr hx.freq).bound)
    (.deskPair dialGauge_valid dialGauge_valid hx.slip.bound hx.tilt.bound)

include h

lemma seed_size : x.recipe.seed ≲g[Entry.gauge θ] 1 :=
  size_of_small (Entry.gauge_valid _) (h.legal.1.seed.finite h.period _) hx.recipe.seed

lemma rod_size (i : d.B) : x.recipe.rods i ≲g[Entry.gauge θ] 1 :=
  size_of_small (Entry.gauge_valid _) ((h.legal.1.rods i).finite h.period _) (hx.recipe.rods i)

lemma panel {b : Hy Ultra.Box} (hd : Ev (b.dim ≤ 6)) : d.Panel b x where
  dim := hd
  variant _ := hx
  west := Ev.of_forall (fun _ => rfl)
  east := Ev.of_forall (fun _ => rfl)
  wires := Ev.of_forall (fun _ => rfl)
  rods := Ev.of_forall (fun _ => rfl)
  bias := Ev.of_forall (fun _ => rfl)
  two := Ev.of_forall ⟨x.k, x.k, fun _ _ => Or.inl rfl⟩
  seed := (hx.seed_size h).const_box (Entry.gauge_valid _).evValid b
  socket := hx.socket_size.const_box Feed.charge_valid.evValid b

end Variant
end Desk

namespace Desk

lemma flat_const (b : Hy Ultra.Box) (x : Hy Feed) : Flat b x :=
  Ev.of_forall (fun _ => rfl)

/-! ## Running the solver -/

section

private lemma clip {E : Type*} [SeminormedAddCommGroup E] {x y : Hy E}
    (h : ‖x - y‖ ≺₀ ‖y‖) : Ev (‖y‖ ≤ 2 * ‖x‖) := by
  filter_upwards [h (show (0 : ℝ) < 1/2 by norm_num)] with i hi
  simp only [abs_norm] at hi
  linarith only [hi, norm_sub_norm_le y x, norm_sub_rev y x]

variable [Cusp.Engine] {d : Desk θ}

lemma RawLaw.secant_clip (h : d.RawLaw) {x : Hy Feed} {z w : Hy (Volts d.B)}
    (hx : d.Variant x) (hz : ‖z‖ ≺₀ 1) (hw : ‖w‖ ≺₀ 1) :
    Ev (‖w - z‖ ≤ 2 * ‖(d.deck.raw x w).read - (d.deck.raw x z).read‖) :=
  clip (h.secant hx hz hw)

namespace Ready

variable [Tracks] [Gear.Climate] (h : d.Ready)
include h

lemma safe : d.Safe := h.equipped

lemma run {x : Hy Feed} {y : Hy (Volts d.B)}
    (hx : d.Variant x) (hy : ‖y‖ ≺₀ 1) :
    d.Flow x y (d.deck.play x y) ∧ Ev ((d.deck.play x y).z = d.deck.solve x y) :=
  let g := h.resolve.small hx hy
  let f := h.raw.raw hx g.1
  ⟨{ f.2.2 with read := g.2 }, f.1⟩

lemma returns {x : Hy Feed} {z : Hy (Volts d.B)}
    (hx : d.Variant x) (hz : ‖z‖ ≺₀ 1) :
    Ev (d.deck.solve x (d.deck.raw x z).read = z) := by
  have g := h.resolve.small hx (h.raw.raw hx hz).2.1
  filter_upwards [h.raw.secant_clip hx hz g.1, g.2] with i hi hg
  rw [Deck.play] at hg
  simpa [hg, sub_eq_zero] using hi

lemma solve_zero : d.deck.solve (d.base.center d.recipe) 0 = 0 := by
  have e : (d.deck.raw (d.base.center d.recipe) 0).read = 0 := by
    rw [h.raw.center]
    exact funext h.safe.readings
  obtain ⟨_, he⟩ := (h.returns h.safe.center (z := 0)
    (by simp only [norm_zero]; exact .zero)).exists
  rwa [e] at he

lemma solve_sparks {b : Hy Ultra.Box} {x : HC Feed} {y : HC (Volts d.B)}
    (hx : d.Panel b x) (hf : Flat b x) (hy : Sparks b y) :
    Sparks b (d.deck.solve x y) where
  small hs := (h.resolve.small (hx.variant hs) (hy.small hs)).1
  cube := h.resolve.cube hx hf hy

end Ready
end

variable [Cusp.Engine] [Tracks] [Gear.Climate]

attribute [local instance] service

theorem api : @DeskAPI service _ where
  legal h := (Ready.equipped h).legal
  seed h := (Ready.equipped h).seed
  cold h := (Ready.equipped h).cold
  air h := Ready.air h
  play h hx hy := (Ready.run h hx hy).1

end Desk

/-! ## Recovering closeness at points off center -/

namespace Solver
open scoped SmoothBranching.FilterAll

open Branching.Ha SmoothBranching.Ha

lemma near_setup {s : Setup} {t : Hy Setup} (he : Ev (t = s)) {k} :
    Setup.Approx k s t where
  keys := filter_all _i => (¡he).symm ▸ ¡(same_setup s k).keys
  wires := (same_setup s k).wires.congr (by
    filter_upwards [he] with _ h
    rw [h])
  upper ε h := by
    filter_upwards [he, (same_setup s k).upper ε h] with _ h hu
    rwa [h]

lemma close_cast [Cusp.Engine] {s : Console θ} {t₀ : Shot θ n B} {x₀}
    (h₀ : t₀.Cast s x₀) {t : Hy (Shot θ n B)} {x : Hy Feed} (h : Ev (t.Cast s x))
    (hw : Ev (x.west = x₀.west)) (he : Ev (x.east = x₀.east))
    (hx : x.socket - x₀.socket ≺₀g[Feed.charge] 1)
    (ht : t.pose - t₀.pose ≺₀g[Shot.focus θ] 1)
    {R} (hR : 0 < R) (hr₀ : Page.In R t₀.tape) (hr : Ev (Page.In R t.tape)) :
    t₀.Close t.toConsole where
  near :=
    { period := h.mono fun c => c.period.trans h₀.period.symm
      damp := h.mono fun c => c.damp.trans h₀.damp.symm
      cut := h.mono fun c => c.cut.trans h₀.cut.symm
      setup := near_setup (by
        filter_upwards [h, hw] with i c hw
        rw [Take.setup, Take.setup, c.scene, hw, h₀.scene])
      freq := scalar_little.mp (hx.deskF.deskS.congr (by
        filter_upwards [h] with i c
        rw [c.k, h₀.k]
        rfl))
      rates := GBound.deskLG.mp (hx.deskF.deskF.congr (by
        filter_upwards [h] with i c
        rw [c.rates, h₀.rates]
        rfl))
      tape := ⟨R, hR, ht.deskF.deskS.deskF.map (hr.mono fun g _ hle => ⟨g.sub hr₀, hle⟩)⟩
      image := ht.deskS.deskF }
  v := ht.deskS.deskS
  cap := h.mono fun c => c.cap.trans h₀.cap.symm
  east := near_setup (filter_all _i => (¡h).east.trans ((¡he).trans h₀.east.symm))
  job := h.mono fun c => c.job.trans h₀.job.symm
  kit := h.mono fun c => c.kit.trans h₀.kit.symm
  device := h.mono fun c => c.device.trans h₀.device.symm
  xi := ht.deskF.deskS.deskS.deskF
  knobs := ht.deskF.deskS.deskS.deskS
  slip := hx.deskS.deskF.congr (by
    filter_upwards [h] with i c
    rw [c.slip, h₀.slip]
    rfl)
  tilt := hx.deskS.deskS.congr (by
    filter_upwards [h] with i c
    rw [c.tilt, h₀.tilt]
    rfl)

end Solver

/-! ## One-axis estimates -/

namespace Solver

def cwidth (r : ℝ) : ℝ := if 0 < r ∧ r ≤ 1 then r else 1

lemma width_in (r : ℝ) : cwidth r ∈ Set.Ioc 0 1 := by
  unfold cwidth
  split
  · assumption
  · exact ⟨one_pos, le_rfl⟩

def ruler (r : ℝ) : Ultra.Box :=
  (Box.unit ∅).extend 0 (cwidth r) (width_in r).1 (width_in r).2

lemma ruler_dim (r : ℝ) : (ruler r).dim ≤ 6 := by
  change ({0} : Finset ℕ).card ≤ 6
  simp

lemma axis {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {r : Hy ℝ} (hr : Ev (r ∈ Set.Ioc 0 1)) {x : HC E} :
    x ≲g[p.box (ruler r)] 1 ↔
      vertex ∅ x ≲g[p] 1 ∧ vertex {0} x - vertex ∅ x ≲g[p] r := by
  have hi : Ev (0 ∉ (Box.unit ∅).axes) := Ev.of_forall (Finset.notMem_empty _)
  have h₀ : Ev ((Box.unit ∅).At (x = vertex ∅ x)) := Ev.of_forall (by
    intro _ i hi
    rw [← (Finset.subset_empty.mp hi)]
    rfl)
  have h₁ : Ev ((Box.unit ∅).At (cshift {0} x = vertex {0} x)) := Ev.of_forall (by
    intro _ i hi
    beta_reduce
    rw [cshift, Finset.subset_empty.mp hi, Finset.empty_union])
  have e : cwidth r ≐ r :=
    SameOrder.of_ev_eq (hr.mono fun h => ite_eq_left h)
  unfold ruler
  rw [hp.evValid.box_extend_faces_iff hi (x := vertex ∅ x) (y := vertex {0} x) h₀ h₁]
  simp only [one_mul]
  exact ⟨fun ⟨h, g⟩ => ⟨h.of_const_box, g.of_const_box.trans_base e.1⟩,
    fun ⟨h, g⟩ => ⟨h.const_box hp.evValid _, (g.const_box hp.evValid _).trans_base e.2⟩⟩

def arc {E : Type*} (x y : E) : Cu E := if 0 ∈ bits then y else x

lemma arc_ev {E : Type*} (x y : Hy E) (s : Hy (Finset ℕ)) :
    Ev (vertex s (arc x y) = x) ∨ Ev (vertex s (arc x y) = y) := by
  by_cases h : Ev (0 ∈ s)
  · exact .inr (h.mono fun hs => ite_eq_left hs)
  · exact .inl ((ev_not.mpr h).mono fun hs => ite_eq_right hs)

lemma near_arc {E : Type*} {x y : Hy E} {l} (hx : Near l x) (hy : Near l y)
    (s : Hy (Finset ℕ)) : Near l (vertex s (arc x y)) := by
  rcases arc_ev x y s with e|e
  · exact hx.congr (e.mono fun he => he.symm)
  · exact hy.congr (e.mono fun he => he.symm)

lemma near_nil {E : Type*} [SeminormedAddCommGroup E] {x : Hy E} :
    Near (𝓝 0) x ↔ ‖x‖ ≺₀ 1 := by
  simp only [near_nhds_iff, dist_zero_right, little_one_iff]

lemma sparks_arc {r : Hy ℝ} (hr : Ev (r ∈ Set.Ioc 0 1)) {x y : Hy (Volts B)}
    (hx : ‖x‖ ≺₀ 1) (hy : ‖y‖ ≺₀ 1) (hxy : ‖y - x‖ ≲ r) :
    Desk.Sparks (ruler r) (arc x y) where
  small _ := near_nil.mp (near_arc (near_nil.mpr hx) (near_nil.mpr hy) _)
  cube := (axis Gauge.ofNorm_valid hr).mpr ⟨GBound.deskOG.mpr hx.bound, GBound.deskOG.mpr hxy⟩

/-! ## Estimates on recipes -/

open Recipe

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid)
    {ι : Type*} [Fintype ι]

include hp

lemma columns_big {w : Budget} {v : Hy (ι → E)} {x : Hy (ι → ℝ)}
    (hv : ∀ i, v i ≲g[w, p] 1)
    (hx : x ≲g[w, Gauge.ofNorm] 1) :
    columns v x ≲g[w, p] 1 := by
  simp only [columns_apply]
  refine hp.evValid.sum (z := fun i => x i • v i) (fun i _ => ?_)
  have h : x i ≲[w] 1 :=
    (w.of_bound (.of_abs_le (.of_forall (by
      intro
      rw [abs_norm]
      exact norm_le_pi_norm x i)))).trans (gbound_ofNorm_iff.mp hx)
  simpa only [one_mul] using hp.evValid.smul h (hv i)

lemma columns_box {w : Budget} {b : Hy Ultra.Box} {v : Hy (ι → E)} {x : HC (ι → ℝ)}
    (hv : ∀ i, v i ≲g[w, p] 1) (hx : x ≲g[w, Gauge.ofNorm.box b] 1) :
    columns v x ≲g[w, p.box b] 1 :=
  hx.box_map hp.evValid (columns v) (fun _ => columns_big hp hv)

lemma columns_cont {v : Hy (ι → E)} {x : Hy (ι → ℝ)} {u : ι → E} {a : ι → ℝ}
    (hv : ∀ i, v i ≲g[p] 1) (hd : ∀ i, v i - u i ≺₀g[p] 1)
    (hx : Near (𝓝 a) x) :
    columns v x - columns u a ≺₀g[p] 1 := by
  simp only [columns_apply, ← Finset.sum_sub_distrib]
  refine hp.evValid.sum (z := fun i => x i • v i - a i • u i) (fun i _ => ?_)
  have hi := near_pi.mp hx i
  have : x i - a i ≺₀[Budget.base] 1 :=
    Budget.little_base.mpr (scalar_little.mp (GBound.deskNear.mpr hi))
  simpa only [sub_smul, smul_sub, sub_add_sub_cancel, one_mul] using
    hp.evValid.add (hp.evValid.smul_left this (hv i))
      (hp.evValid.smul (Budget.base.of_bound (.const (a i))) (hd i))

end

/-- Bias columns restricted to the active range. -/
def tabs (c : Recipe) (r : ℕ) (i : Meter) : V r := fun j => c.bias i j

lemma tabs_eq (c : Recipe) (r : ℕ) (z : Volts B) :
    columns (fun i : B => tabs c r i) z = c.jolt r z := by
  rw [columns_apply]
  ext j
  simp [tabs, jolt, boost, columns_apply, Finset.sum_apply]

end Solver

namespace Desk

open Solver

namespace Variant

variable {d : Desk θ} {x : Hy Feed} (hx : d.Variant x)
include hx

lemma tab_near (i : d.B) : Near (𝓝 (tabs d.recipe d.r i)) (tabs x.recipe d.r i) := by
  refine near_pi.mpr fun j => GBound.deskNear.mp (scalar_little.mpr ?_)
  exact (hx.recipe.bias i j).little

lemma tab_size (i : d.B) : tabs x.recipe d.r i ≲g[Gauge.ofNorm] 1 :=
  size_of_small Gauge.ofNorm_valid ⟨_, le_rfl⟩ (GBound.deskNear.mpr (hx.tab_near i))

lemma wire_size (i : Fin d.n) :
    x.recipe.wires i ≲g[Page.gauge (Page.cost θ)] 1 :=
  size_of_small (Page.gauge_valid _) ⟨_, le_rfl⟩ (hx.recipe.wires i)

variable {z : Hy (Volts d.B)} {a : Volts d.B}

lemma jolt (hz : Near (𝓝 a) z) :
    Near (𝓝 (d.recipe.jolt d.r a)) (x.recipe.jolt d.r z) := by
  simp only [← tabs_eq]
  exact GBound.deskNear.mp (columns_cont Gauge.ofNorm_valid hx.tab_size
    (fun i => GBound.deskNear.mpr (hx.tab_near i)) hz)

variable [Cusp.Engine] [Tracks] [Gear.Climate] (h : d.Safe)
include h

lemma blade (hz : Near (𝓝 a) z) :
    x.recipe.blade d.B z - d.recipe.blade d.B a ≺₀g[Entry.gauge θ] 1 :=
  columns_cont (Entry.gauge_valid _) (hx.rod_size h) hx.recipe.rods hz

lemma blend (hz : ‖z‖ ≺₀ 1) :
    x.recipe.blend z - d.base.input ≺₀g[Entry.gauge θ] 1 := by
  have hb : x.recipe.blade d.B z ≺₀g[Entry.gauge θ] 1 := by
    simpa only [map_zero, sub_zero] using hx.blade h (near_nil.mpr hz)
  rw [← h.seed]
  refine ((Entry.gauge_valid _).evValid.add hx.recipe.seed hb).congr (Ev.of_forall ?_)
  intro
  rw [Recipe.blend, add_sub_right_comm]

end Variant

namespace Panel

variable {d : Desk θ} {b : Hy Ultra.Box} {x : HC Feed} (hx : d.Panel b x)
variable {z : HC (Volts d.B)}
include hx

lemma first : d.Variant (vertex ∅ x) :=
  hx.variant (Ev.of_forall (by intro; exact Finset.empty_subset _))

lemma jolt (hz : Sparks b z) : x.recipe.jolt d.r z ≲g[Gauge.ofNorm.box b] 1 := by
  refine (columns_box Gauge.ofNorm_valid hx.first.tab_size hz.cube).box_congr ?_
  filter_upwards [hx.bias] with i e j hj
  beta_reduce
  rw [← tabs_eq]
  unfold tabs
  rw [e hj]

lemma wires_box (j : Fin d.n) :
    x.recipe.wires j ≲g[(Page.gauge (Page.cost θ)).box b] 1 := by
  refine ((hx.first.wire_size j).const_box (Page.gauge_valid _).evValid b).box_congr ?_
  exact hx.wires.mono fun e _ hk => congrFun (e hk).symm j

lemma wind {v : HC (V d.n)} (hv : v ≲g[Gauge.ofNorm.box b] 1) :
    x.recipe.wind d.n v ≲g[(Page.gauge (Page.cost θ)).box b] 1 := by
  refine (columns_box (Page.gauge_valid _) hx.first.wire_size hv).box_congr ?_
  filter_upwards [hx.wires] with i e j hj
  beta_reduce
  rw [Recipe.wind, e hj]

lemma blend [Cusp.Engine] [Tracks] [Gear.Climate] (h : d.Safe) (hz : Sparks b z) :
    x.recipe.blend z ≲g[(Entry.gauge θ).box b] 1 := by
  refine ((Entry.gauge_valid _).evValid.box b).add hx.seed ?_
  refine (columns_box (Entry.gauge_valid _) (hx.first.rod_size h) hz.cube).box_congr ?_
  filter_upwards [hx.rods] with i e j hj
  beta_reduce
  rw [Recipe.blade, e hj]

end Panel
end Desk
end Stab
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Solver.makeWiring
  Stabilization.Branching.Stab.Desk.service
  Stabilization.Branching.Stab.Desk.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
