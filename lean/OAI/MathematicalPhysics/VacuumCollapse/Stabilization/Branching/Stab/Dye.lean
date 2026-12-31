module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskMove
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskPaint
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskPose
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.RecordApprox
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiCloth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.RenderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RankSpin
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Dye

open scoped Names

open_stabilization_methods

/-!
# Painting

Construct the first station from a high-regularity site
with full rank; by gauge correction and stable extension this
provides the ranks needed for rendering a palette into an actual
paired station. This file handles the assembly into `PaintAPI`:
the initial pose, ingredients of the ranks, renderer and geometric
landing are contracted in other modules.

* Stand: output rows
* Trial: approximation estimates
* Transfer: station from a successful rendering
* Paint: tangent rank ⇒ hypotheses for rendering
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Branching.EAlg SmoothBranching.EAlg Cal Branching.Ha SmoothBranching.Ha Play Branching.Stab.MR SmoothBranching.Stab.MR Set Filter Branching.Ultra SmoothBranching.Ultra
open scoped SmoothBranching.Cx SmoothBranching.FastInstances SmoothBranching.Weyl.Fast Topology ENat

variable {θ : Turf}

local notation "F" => Ground (Ten ℝ)

/-!
# Rows for rendering a palette

The station construction. Use functions on finitely many slots to
coordinate allocator and knob variations. For complex rows, tile the allocator
variation with the *inverse* twist. Tune, optical, allocator and pin outputs
give real rows and allocator outputs give complex rows; here and below
the west (shrinking chamber) field is the independent variable. The east
field comes from extension, eliminating the east wave equation before we
invoke the renderer.

We also show that filled rows at a rendered deck imply playability, even
if the rows were laid out using an earlier station with the same slots.
-/

section Stand

/-! ## Layout -/

abbrev cells (s : Console θ) := s.east.cells s.P
abbrev Nodes (s : Console θ) := s.cmd.job.c.nodes
abbrev knobs (s : Console θ) := s.cmd.adjust

abbrev J (s : Console θ) := cells s → ℝ
abbrev A (s : Console θ) := J s × (knobs s → ℝ)
abbrev B (s : Console θ) := (Nodes s → ℝ) × (s.board → ℝ)

open Classical in
def fill {ι : Type} (l : Finset ι) : (l → ℝ) →ₗ[ℝ] ι → ℝ :=
  LinearMap.pi fun i => if h : i ∈ l then LinearMap.proj ⟨i, h⟩ else 0

theorem fill_mem {ι : Type} {l : Finset ι} {i : ι} (h : i ∈ l) (x : l → ℝ) :
    fill l x i = x ⟨i, h⟩ := by
  rw [fill, LinearMap.pi_apply, dite_eq_left h]; rfl

theorem fill_off {ι : Type} {l : Finset ι} {i : ι} (h : i ∉ l) (x : l → ℝ) :
    fill l x i = 0 := by
  rw [fill, LinearMap.pi_apply, dite_eq_right h]; rfl

/-- Allocator input on one period only. -/
def blank (s : Console θ) : A s →ₗ[ℝ] Slots ℝ :=
  LinearMap.pi fun n => LinearMap.pi fun i =>
    LinearMap.proj (n, i) ∘ₗ fill (cells s) ∘ₗ LinearMap.fst ..

theorem blank_cell {s : Console θ} (x : A s) {n i} (h : (n, i) ∈ cells s) :
    blank s x n i = x.1 ⟨(n, i), h⟩ :=
  fill_mem h _

def slot (s : Console θ) : A s →ₗ[ℝ] Slots ℝ where
  toFun a := s.east.tile s.P (blank s a)
  map_add' a b := by funext n i; simp [Setup.tile, ite_add_ite]
  map_smul' r a := by funext n i; simp [Setup.tile]

def twist (s : Console θ) (z : ℂ) : Cx (A s) →ₗ[ℝ] Cx (Slots ℝ) where
  toFun a := s.east.tileTwist s.P z⁻¹ (Cx.map (blank s) a)
  map_add' a b := by
    ext w n i
    simp [Setup.tileTwist_apply, ite_add_ite]
  map_smul' r a := by
    ext w n i
    simp [Setup.tileTwist_apply, Cx.map_apply]

def knobsMap (s : Console θ) : A s →ₗ[ℝ] Hb.Knob → ℝ :=
  fill (knobs s) ∘ₗ LinearMap.snd ..

variable {s : Console θ} {z : ℂ}

theorem knobs_off (a : A s) {k} (hk : k ∉ knobs s) :
    knobsMap s a k = 0 := fill_off hk _

theorem slot_valid (a : A s) : s.east.Valid s.P (slot s a) :=
  Setup.valid_tile _

theorem slot_cell (a : A s) {n i} (h : (n, i) ∈ cells s) :
    slot s a n i = a.1 ⟨(n, i), h⟩ :=
  (Setup.tile_cell _ h).trans (blank_cell a h)

theorem realize (hp : s.east.Periodic s.P)
    {ξ : Slots ℝ} (hx : s.east.Valid s.P ξ)
    {dk : Hb.Knob → ℝ} (hk : ∀ k, k ∉ knobs s → dk k = 0) :
    ∃ a : A s, slot s a = ξ ∧ knobsMap s a = dk := by
  refine ⟨⟨fun i => ξ i.val.1 i.val.2, fun k => dk k⟩,
    (slot_valid _).eq_of_cell hx hp (fun _ _ h => slot_cell _ h), ?_⟩
  funext k
  by_cases h : k ∈ knobs s
  · exact fill_mem h (fun k => dk k)
  · exact (knobs_off _ h).trans (hk k h).symm

theorem nz (hz : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.mp (hz ▸ one_ne_zero)

theorem twist_valid (hp : s.east.Periodic s.P) (hz : ‖z‖ = 1) (a : Cx (A s)) :
    s.east.ValidTwist s.P z⁻¹ (twist s z a) :=
  Setup.validTwist_tileTwist hp.reps_pos (inv_ne_zero (nz hz)) _

theorem twist_cell (z : ℂ) (a : Cx (A s)) (w : ℂ) {n i} (h : (n, i) ∈ cells s) :
    twist s z a w n i = (a w).1 ⟨(n, i), h⟩ :=
  (Setup.tileTwist_cell h _ _ _).trans (blank_cell (a w) h)

def readSlot (s : Console θ) : Slots ℝ →ₗ[ℝ] J s :=
  LinearMap.pi fun i => LinearMap.proj i.val.2 ∘ₗ LinearMap.proj i.val.1

theorem realizeTwist (hp : s.east.Periodic s.P) (hz : ‖z‖ = 1)
    {ξ : Cx (Slots ℝ)} (hx : s.east.ValidTwist s.P z⁻¹ ξ) :
    ∃ a, twist s z a = ξ :=
  ⟨Cx.map ((readSlot s).prod 0) ξ,
    (twist_valid hp hz _).eq_of_cells hx hp.reps_pos (inv_ne_zero (nz hz))
      (fun _ _ _ h => twist_cell _ _ _ h)⟩

/-! ## Convergence at the inputs -/

theorem slot_bound (hp : s.east.Periodic s.P) (a : A s) :
    slotsGauge (slot s a) ‖a‖ := by
  refine ⟨norm_nonneg _, fun n => ⟨norm_nonneg _, fun i => ?_⟩⟩
  change ‖slot s a n i‖ ≤ _
  by_cases hi : i < s.east.na
  · rw [← (slot_valid a).emod, slot_cell _ (Setup.emod_cell hp hi _)]
    exact (norm_le_pi_norm _ _).trans (norm_fst_le _)
  · rw [(slot_valid a).2 n i (not_lt.mp hi), norm_zero]; exact norm_nonneg _

theorem near_little {E : Type} [NormedAddCommGroup E] {x : E} {x' : Hy E} :
    Near (𝓝 x) x' ↔ ‖x' - x‖ ≺₀ 1 := by
  simp only [near_nhds_iff, dist_eq_norm, little_one_iff]

theorem ltd {x : ℝ} {x' : Hy ℝ} (h : Near (𝓝 x) x') : x' ≲[.base] 1 := by
  obtain ⟨C, hC, h⟩ := h.bounded
  exact Budget.base.of_bound ⟨C, hC, h.mono fun he => by simpa using he.le⟩

theorem near_linear {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup N] [Module ℝ N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
    (L : E →ₗ[ℝ] N) {x : E} {x' : Hy E} (h : Near (𝓝 x) x') : Near (𝓝 (L x)) (L x') :=
  h.map_nhds L.continuous_of_finiteDimensional.continuousAt

theorem slot_little (hp : s.east.Periodic s.P)
    {a : Hy (A s)} (ha : Near (𝓝 0) a) :
    slot s a ≺₀g[slotsGauge] 1 :=
  ⟨_, .of_forall (slot_bound hp a),
    Budget.little_base.mpr (by simpa only [sub_zero] using near_little.mp ha)⟩

theorem slot_size (hp : s.east.Periodic s.P)
    {a : A s} {a' : Hy (A s)} (ha : Near (𝓝 a) a') :
    slot s a' ≲g[slotsGauge] 1 :=
  ⟨_, .of_forall (slot_bound hp _), ltd ha.norm⟩

theorem twist_bound (hp : s.east.Periodic s.P) (hz : ‖z‖ = 1) (a : Cx (A s)) (w : ℂ) :
    slotsGauge (twist s z a w) (‖w‖ * ‖a‖) := by
  have hw := mul_nonneg (norm_nonneg w) (norm_nonneg a)
  refine ⟨hw, fun n => ⟨hw, fun i => Setup.tileTwist_bound hp.reps_pos
    (show ‖z⁻¹‖ = 1 by simp [hz]) (norm_nonneg _) ?_ w n i⟩⟩
  intro v n i hi
  rw [Cx.map_apply, blank_cell _ hi, mul_comm]
  exact (norm_le_pi_norm _ _).trans ((norm_fst_le _).trans (Cx.norm_probe_le a v))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem probe_bound (x : Hy (Cx E)) :
    ‖x‖ ≲ ‖x 1‖ + ‖x (-Complex.I)‖ :=
  Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (show ‖x‖ ≤ ‖x.re‖ + ‖x.im‖ from
      (congrArg norm (Cx.pair_self x)).symm.le.trans (Cx.norm_pair_le ..)))

theorem probe_little {x : Cx E} {x' : Hy (Cx E)} :
    ‖x' - x‖ ≺₀ 1 ↔ ∀ w, Near (𝓝 (x w)) (x' w) := by
  simp only [near_little, ← Cx.sub_apply]
  refine ⟨fun h w => ?_, fun h =>
    (probe_bound _).trans_little ((h _).add (h _))⟩
  exact (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((x' - x).norm_probe_le w))).trans_little
      (by simpa using h.mul_bound (.const ‖w‖))

theorem twist_size (hp : s.east.Periodic s.P) {z' : Hy ℂ} (hz : Ev (‖z'‖ = 1))
    {a : Cx (A s)} {a' : Hy (Cx (A s))}
    (ha : ∀ w, Near (𝓝 (a w)) (a' w)) (w : ℂ) :
    twist s z' a' w ≲g[slotsGauge] 1 :=
  ⟨_, hz.mono fun he => twist_bound hp he _ _,
    Budget.base.of_bound (((probe_bound _).trans
      (Budget.bound_base.mp (ltd ((ha _).norm.add (ha _).norm)))).const_mul _)⟩

theorem twist_near (hz : ‖z‖ = 1) {z' : Hy ℂ} (hz' : Near (𝓝 z) z')
    {a : Cx (A s)} {a' : Hy (Cx (A s))}
    (ha : ∀ w, Near (𝓝 (a w)) (a' w)) (w : ℂ) :
    Near (𝓝 (twist s z a w)) (twist s z' a' w) :=
  Setup.tendsto_tileTwist (inv_ne_zero (nz hz)) (hz'.inv (nz hz)) tendsto_const_nhds
    (fun v => near_linear (blank s) (ha v))

/-! ## Outputs and rows -/

/-- The finite-dimensional outputs. -/
def outputs (s t : Console θ) : B s :=
  (fun i => t.cmd.rack.detune (met t.u) i, fun i => t.outputs i)

def restrictRows (s : Console θ) :
    (Code.Node → ℝ) × (Meter → ℝ) →ₗ[ℝ] B s where
  toFun p := (fun i => p.1 i, fun i => p.2 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sources (s t : Console θ) :
    F × A s →ₗ[ℝ] F × F × Slots ℝ × (Hb.Knob → ℝ) :=
  let u := LinearMap.fst ℝ F (A s)
  let x := slot s ∘ₗ LinearMap.snd ℝ F _
  u.prod ((t.nextE ∘ₗ u.prod x).prod
    (x.prod (knobsMap s ∘ₗ LinearMap.snd ..)))

def echo (s t : Console θ) : F × Slots ℝ →ₗ[ℝ] J s :=
  readSlot s ∘ₗ t.alloc ∘ₗ t.nextE.prod (LinearMap.snd ..)

-- Bundle the two inputs as a Cx of a product

def combined {E N : Type} [AddCommGroup E] [AddCommGroup N]
    [Module ℝ E] [Module ℝ N] : Cx E × Cx N →ₗ[ℝ] Cx (E × N) where
  toFun p := Cx.ofLinear (p.1.toLinear.prod p.2.toLinear)
  map_add' _ _ := Cx.ext fun _ => rfl
  map_smul' _ _ := Cx.ext fun _ => rfl

def rows (s t : Console θ) : Rows (A s) (B s) (J s) where
  periodic := restrictRows s ∘ₗ t.desk t.cmd ∘ₗ sources s t
  circle z :=
    ((Cx.map (echo s t)).restrictScalars ℝ) ∘ₗ
    combined ∘ₗ LinearMap.id.prodMap (twist s z)

variable {t : Console θ}

/-! ## Transport across setups -/

structure Fits (s t : Console θ) : Prop where
  period : t.P = s.P
  keys : s.east.Keys t.east
  job : t.cmd.job = s.cmd.job
  device : t.cmd.device = s.cmd.device

namespace Fits

theorem refl (s : Console θ) : Fits s s := ⟨rfl, .refl _, rfl, rfl⟩

variable (h : Fits s t)
include h

theorem nodes : Nodes s = Nodes t := by unfold Nodes; rw [h.job]
theorem cells_eq : cells s = cells t := by unfold cells; rw [h.keys.cells, h.period]

theorem board : s.board = t.board := by
  change Stab.board s.cmd.job (cells s) s.cmd.device.rows =
    Stab.board t.cmd.job (cells t) t.cmd.device.rows
  rw [h.cells_eq, h.job, h.device]

theorem slot_ok (a : A s) : t.east.Valid t.P (slot s a) := by
  rw [h.period]
  exact h.keys.valid (slot_valid _)

theorem knobs_ok (a : A s) (k) (hk : k ∉ t.cmd.adjust) :
    knobsMap s a k = 0 :=
  knobs_off a (by rw [Cmd.adjust_congr h.job h.device] at hk; exact hk)

theorem twist_ok (hp : s.east.Periodic s.P) (hz : ‖z‖ = 1) (a : Cx (A s)) :
    t.east.ValidTwist t.P z⁻¹ (twist s z a) := by
  have ha := twist_valid hp hz a
  constructor
  · rw [h.period, ← h.keys.reps]; exact ha.shift
  · rw [← h.keys.na]; exact ha.zero

end Fits

/-! ## Row evaluation -/

/-- Certifies identification of periodic rows with desk outputs. -/
structure Match (s t : Console θ) (y : F × A s) (v : F) (ξ : Slots ℝ)
    (dk : Hb.Knob → ℝ) : Prop where
  fit : Fits s t
  arms : ∃ U, Arms U t.toRun t.cmd
  west : Clean (depth t.cmd) univ y.1
  east : Clean (depth t.cmd) univ v
  periodic : Function.Periodic y.1 t.cmd.job.P
  response : v = t.nextE (y.1, ξ)
  slot : slot s y.2 = ξ
  knobs : knobsMap s y.2 = dk

namespace Match

variable {y : F × A s} {v : F} {ξ : Slots ℝ} {dk : Hb.Knob → ℝ}
    (h : Match s t y v ξ dk)
include h

theorem sources_eq : sources s t y = (y.1, v, ξ, dk) := by
  rw [h.response, ← h.slot, ← h.knobs]; rfl

theorem fst (i : Nodes s) (hi : i.val ∈ Nodes t) :
    ((rows s t).periodic y).1 i = t.dtune t.cmd.rack y.1 ⟨i, hi⟩ := by
  change (t.desk t.cmd (sources s t y)).1 i = _
  rw [h.sources_eq]
  obtain ⟨_, ha⟩ := h.arms
  exact Run.desk_fst ha.licensed (h.west.of_le (depth_ge _)) v ξ dk ⟨i, hi⟩

theorem snd [MeterAPI] (i : s.board) :
    ((rows s t).periodic y).2 i = t.doutputs y.1 v ξ dk i := by
  change (t.desk t.cmd (sources s t y)).2 i = _
  rw [h.sources_eq]
  obtain ⟨_, ha⟩ := h.arms
  exact Run.desk_snd ha h.west h.east h.periodic _ _
    (show (i : Meter) ∈ t.board from h.fit.board ▸ i.2)
end Match

theorem circle_eq {y : Cx F × Cx (A s)} {w : ℂ} {v : F} {ξ : Slots ℝ}
    (hr : ∀ i, Continuous (t.east.recvA i).uncurry)
    (hv : Continuous v.uncurry)
    (he : v = t.nextE (y.1 w, ξ))
    (hx : twist s z y.2 w = ξ)
    (i : cells s) :
    (rows s t).circle z y w i =
      (t.east.expand ξ).output v i.val.1 i.val.2 := by
  rw [← Run.alloc_apply hr hv, he, ← hx]
  rfl

/-! ## Filled rows -/

variable [Tracks]

structure Filled (s t : Console θ) : Prop where
  fit : Fits s t
  circle : t.Circle
  periodicRank (b : B s) :
    ∃ (p : Page) (g : Song θ) (c : A s), Page.Built θ p ∧ t.Loop p g ∧
      (rows s t).periodic (g.u, c) = b
  circleRank {z : ℂ} (hz : ‖z‖ = 1) (h : z ≠ 1) (j : Cx (J s)) :
    ∃ (p : Cx Page) (g : Cx (Song θ)) (c : Cx (A s)), (∀ w, Page.Built θ (p w)) ∧
      t.Wind z p g ∧ (rows s t).circle z (voice g, c) = j

namespace Filled

variable (h : Filled s t) (hh : t.Poised t.cmd)
include h hh

theorem joint [MeterAPI] : t.Joint t.cmd := by
  intro a b
  let target : B s :=
    (fun i => fill (Nodes t) a i, fun i => b i)
  obtain ⟨p, g, c, hp, hg, he⟩ := h.periodicRank target
  let e : Entry := (p, slot s c, knobsMap s c)
  let v := t.nextE (g.u, slot s c)
  have hit : t.Hit t.cmd e g v :=
    hh.mk_hit hp (h.fit.slot_ok c) (h.fit.knobs_ok c) hg
  have hm : Match s t (g.u, c) v (slot s c) (knobsMap s c) :=
    ⟨h.fit, hh.arms, hit.clean_u hh, hit.clean_v hh,
      by rw [hh.period]; exact hit.periodic_u, rfl, rfl, rfl⟩
  refine ⟨_, _, _, hit, ?_, ?_⟩
  · funext i
    have hi : i.val ∈ Nodes s := by rw [h.fit.nodes]; exact i.2
    have e := hm.fst ⟨i, hi⟩ i.2
    rw [he] at e
    exact e.symm.trans (fill_mem i.2 _)
  · intro i hi
    have hi : i ∈ s.board := by rw [h.fit.board]; exact hi
    have e := hm.snd ⟨i, hi⟩
    rw [he] at e
    exact e.symm

theorem sweeps (hp : s.east.Periodic s.P) (hz : ‖z‖ = 1) (hz' : z ≠ 1) :
    t.Sweeps z := by
  intro b
  let j : Cx (J s) := Cx.pack fun i => Cx.probeReal (b i)
  obtain ⟨p, g, c, ht, hg, he⟩ := h.circleRank hz hz' j
  let ξ := twist s z c
  let v := t.nextZ (g, ξ)
  have hs : t.Sustained z p g v ξ :=
    hh.mk_sustained hz ht (h.fit.twist_ok hp hz c) hg
  refine ⟨_, _, _, _, hs, ?_⟩
  intro w i hi
  have hi : i ∈ cells s := by rw [h.fit.cells_eq]; exact hi
  have e := circle_eq (s := s) (t := t) (y := (voice g, c)) (z := z)
    hh.recv (hs.continuous_v hh w) (t.nextZ_apply ..) rfl ⟨i, hi⟩
  rw [he] at e
  exact e.symm.trans (Cx.probeReal_apply ..)

theorem playable [MeterAPI] (hp : s.east.Periodic s.P) :
    t.Playable t.cmd := by
  have hj := h.joint hh
  refine ⟨h.circle, hj, fun z hz => ?_⟩
  by_cases hz' : z = 1
  · rw [hz']; exact hj.sweeps_one hh
  exact h.sweeps hh hp hz hz'

end Filled

end Stand

/-!
# Edit for the renderer

Eliminating E from the nonlinear problem. The west and
auxiliary inputs determine changed knob positions and allocator
schedule; the east field is set by extension even on trials off
the solution set. Take the linear rows at trials in the same way
as at the seed, so they will mean something on any trial that
really is a play.

In the lower topology used here we get both secant and row
convergence, including twisted rows. The gauges used for the
renderer have ample room for an isotropic topology at many
derivatives, which makes the meter estimates inexpensive.
-/

section Trial

open SmoothBranching.Ground (Iso)

variable {s : Console θ}

def pair (s : Console θ) : Extension.Pair :=
  ⟨⟨s.east, s.xi, s.u⟩, s.v⟩

def input (s : Console θ) (east : Setup) (y : F × A s) : Extension.Input :=
  ⟨east, s.xi + slot s y.2, y.1⟩

/-- Only the fields and setup in E, the knob settings, and `u` in I are
needed for the outputs here. Keep unneeded data as at the seed. -/
def trial (s : Console θ) (east : Setup) (y : F × A s) : Console θ :=
  { s with
    u := y.1
    east
    xi := (input s east y).ξ
    v := Extension.extend s.cap s.v (input s east y)
    cmd := { s.cmd with knobs := s.cmd.knobs + knobsMap s y.2 } }

def cut (s : Console θ) (west east : Setup) : Play.Cut (A s) (B s) (J s) where
  setup := west
  output y := outputs s (trial s east y)
  rows y := rows s (trial s east y)

/-! ## Analytic inputs -/

structure Ink (s : Console θ) : Prop where
  params : θ.Valid
  pairing : Pairing s.east s.xi s.cap s.u s.v
  base : Extension.Base θ s.cap s.P θ.xt (pair s)
  good : ∀ t x, x ∈ ki → Reduced.Good (s.u t x)
  period : s.cmd.job.P = s.P
  wired : ∃ U, s.Wired U ∧ Arms U s.toRun s.cmd
  depth : depth s.cmd + 10002 ≤ θ.xt
  zero : outputs s s = 0

structure Start (s : Console θ) (east : Hy Setup) : Prop extends Ink s where
  approx : Setup.Approx θ.xt s.east east
  right : Ev (east.RightE ⊤ s.P)

/-! ### Lowering the background level -/

lemma iso_down {v : F} {k m : ℕ} (h : (Iso k univ).mem v) (hle : m ≤ k) :
    (Iso m univ).mem v :=
  let ⟨_, h⟩ := h; ⟨_, Ground.Iso_of_le h hle⟩

lemma studio_down {e : Setup} {ξ r v k P} (h : StudioE e ξ r v k P)
    {m} (hle : m ≤ k) : StudioE e ξ r v m P :=
  { h with setup := h.setup.of_le hle }

lemma base_down {r P k b} (h : Extension.Base θ r P k b)
    {m} (hle : m ≤ k) : Extension.Base θ r P m b :=
  { h with
    iso := iso_down h.iso hle
    safe := { h.safe with
      studio := studio_down h.safe.studio (Nat.cast_le.mpr hle)
      iso := iso_down h.safe.iso hle } }

lemma rack_eq (s : Console θ) (h : s.cmd.slip = 0) (i : Code.Node) :
    s.cmd.rack.detune (met s.u) i = s.detune i := by
  change _ = _ + Hb.opening s.cmd.knobs s.cmd.slip i ^ 2
  rw [h, Hb.opening_zero, Pi.zero_apply, zero_pow (by decide), add_zero]
  rfl

theorem ink [SiteCore] [SiteData] [Cusp.Engine] [KeyAPI]
    [IsoAPI] [Extension.Coupling]
    {e : Env} {laser} {s : Console e.θ} (h : Palette e laser s) : Ink s := by
  have p := h.outline.live
  have d : e.θ.xt ≤ e.θ.palette := by unfold Turf.xt; upar at p.valid.tower
  have m : 100 ≤ e.θ.palette := by upar at p.valid.tower
  have U := h.outline.union
  refine {
    params := p.valid
    pairing := U.pairing
    good := p.studio.good
    period := h.wired.period
    wired := ⟨_, h.wired, h.arms⟩
    depth := ?_
    base := ?_
    zero := ?_
  }
  · apply base_down _ d
    exact {
      safe := ⟨U.studio, h.outline.shielded.east.guard, U.iso, U.per, U.period⟩
      transfer := Extension.Coupling.transfer
        (studio_down U.studio (by exact_mod_cast m))
        (iso_down h.outline.iso m) (iso_down U.iso m) U.pairing
      canon := U.canon
      iso := h.outline.iso
      periodic := p.period
    }
  · rw [depth, h.stereo.job, h.outline.story.legit.job_loss]
    unfold Turf.xt
    upar at p.valid.tower
  · exact Prod.ext (funext fun i => (rack_eq _ h.keyed.slip _).trans
      (h.zero.detune i i.2)) (funext h.outputs)

namespace Ink

variable (h : Ink s)
include h

theorem east : s.east.Periodic s.P :=
  h.base.safe.studio.setup.periodic

theorem arms : ∃ U, Arms U s.toRun s.cmd :=
  let ⟨_, _, ha⟩ := h.wired; ⟨_, ha⟩

end Ink

theorem xt_range (p : θ.Valid) : Extension.Range θ θ.xt := by
  constructor <;> unfold Turf.xt <;> upar at p.tower

/-! ### West proximity at isotropic level -/

variable {east : Hy Setup}

structure Local (s : Console θ) (y : Hy (F × A s)) : Prop where
  periodic : Ev (Function.Periodic y.1 s.P)
  west : y.1 - s.u ≺₀g[Iso θ.xt univ] 1
  aux : Near (𝓝 0) y.2

variable {y : Hy (F × A s)}

theorem Ink.local_self (h : Ink s) : Local s (s.u, 0) where
  periodic := .of_forall h.base.periodic
  west := by
    change s.u - s.u ≺₀g[Iso θ.xt univ] 1
    simp only [sub_self]
    exact Ground.Iso_valid.evValid.zero
  aux := .const _

section
open Phi

variable [Ground.RegAPI]

theorem to_local (p : θ.Valid) (hy : NearPoint s.toTake 0 y) : Local s y where
  periodic := hy.actual.mono fun h => h.periodic
  west := (hy.field.ws_tri.tri_of_le (by
    unfold Turf.xt Turf.xhi; upar at p.tower) le_rfl).tri_iso
  aux := near_little.mpr hy.aux

end

structure Strike (θ : Turf) (u : F) (u' : Hy F) (ξ : Slots ℝ) (ξ' : Hy (Slots ℝ)) :
    Prop where
  west : u' ≲g[Iso θ.xt univ] 1
  slot : ξ' ≲g[slotsGauge] 1
  west_near : Near (𝓝 u) u'
  slot_near : Near (𝓝 ξ) ξ'

theorem Strike.size {u : F} {u' : Hy F} {ξ : Slots ℝ} {ξ' : Hy (Slots ℝ)}
    (h : Strike θ u u' ξ ξ') {k} (hle : k ≤ θ.xt) :
    (u', ξ') ≲g[Extension.gauge k] 1 :=
  (Ground.Iso_valid.evValid.prod_iff slotsGauge_valid.evValid).mpr
    ⟨h.west.iso_of_le hle, h.slot⟩

section
open Phi

variable {T : Set ℝ} {u : F} {u' : Hy F}

theorem iso_near (h : u' - u ≺₀g[Iso θ.xt T] 1) {t : ℝ} (ht : t ∈ T) (x) :
    Near (𝓝 (u t x)) (u' t x) :=
  near_little.mpr (Budget.little_base.mp
    (gbound_ofNorm_iff.mp (h.map (.of_forall fun _ g => Ground.Iso_eval g ht x))))

variable [Ground.RegAPI]

theorem low_bound {R} [GRel R .base] (p : θ.Valid)
    (h : GBound R (Low θ θ.xlo T) u' 1) : GBound R (Iso θ.xt T) u' 1 :=
  (h.ws_tri.tri_of_le (by unfold Turf.xt Turf.xlo; upar at p.tower) le_rfl).tri_iso

abbrev Along (s : Console θ) :=
  PairNear (A := A s) (Low θ θ.xlo univ) s.P

theorem Ink.strike {v : F × A s} {v' : Hy (F × A s)} (h : Ink s)
    (hv : Along s v v') : Strike θ v.1 v'.1 (slot s v.2) (slot s v'.2) := by
  have hu := low_bound h.params hv.field
  have ha := near_little.mpr hv.aux
  refine ⟨?_, slot_size h.east ha, near_pi.mpr fun _ => near_pi.mpr (iso_near hu trivial),
    near_linear (slot s) ha⟩
  apply low_bound h.params
  simpa only [sub_add_cancel] using Ground.WS_valid.evValid.add hv.field.bound
    (Ground.WS_valid.bound_const hv.seed.mem)

theorem probe_low {R} [GRel R .base] (p : θ.Valid) {u' : Hy (Cx F)}
    (h : GBound R (Low θ θ.xlo T).cx u' 1) (w : ℂ) :
    GBound R (Iso θ.xt T) (u' w) 1 := by
  apply low_bound p
  exact h.map_constant ‖w‖ (.of_forall fun b => by
    rw [mul_comm]; exact Gauge.cx_apply b w)

theorem Ink.bend {z : ℂ} {z' : Hy ℂ} {v : Cx F × Cx (A s)}
    {v' : Hy (Cx F × Cx (A s))} (h : Ink s) (hz : ‖z‖ = 1)
    (hz' : Ev (‖z'‖ = 1)) (hn : Near (𝓝 z) z')
    (hv : WindNear (Low θ θ.xlo) s.P z z' v v') (w : ℂ) :
    Strike θ (v.1 w) (v'.1 w) (twist s z v.2 w) (twist s z' v'.2 w) := by
  have ha := probe_little.mp hv.aux
  refine ⟨probe_low h.params hv.size _, twist_size h.east hz' ha _,
    near_pi.mpr fun t => near_pi.mpr ?_, twist_near hz hn ha _⟩
  exact iso_near (probe_low h.params (hv.field t (t+1) (lt_add_one _)) w)
    ⟨le_rfl, (lt_add_one _).le⟩

end

/-! ## Extension and meters at trials -/

namespace Start

variable (h : Start s east)
include h

theorem fits (y : Hy (F × A s)) : Ev (Fits s (trial s east y)) :=
  h.approx.keys.mono fun he => ⟨rfl, he, rfl, rfl⟩

theorem close (hy : Local s y) {k} (hle : k ≤ θ.xt) :
    Extension.Close s.P k (pair s).toInput (input s east y) where
  keys := h.approx.keys
  right := h.right.mono fun hr => hr.of_le le_top
  valid := h.approx.keys.mono fun he =>
    he.valid (h.base.safe.studio.valid.add (slot_valid _))
  periodic := hy.periodic
  wires := (h.approx.of_le hle).wires
  xi := by
    change s.xi + slot s y.2 - s.xi ≺₀g[slotsGauge] 1
    simpa only [add_sub_cancel_left] using slot_little h.east hy.aux
  u := hy.west.iso_of_le hle

local notation "k₁" => θ.xt - 1000

variable [Extension.API]

theorem survives (hy : Local s y) :
    Ev (Extension.Base θ s.cap s.P k₁ (pair (trial s east y))) :=
  (Extension.API.extend_close (xt_range h.params) h.base (h.close hy le_rfl)).1

theorem tiny (hy : Local s y) :
    (trial s east y).v - s.v ≺₀g[Iso k₁ univ] 1 :=
  (Extension.API.extend_close (xt_range h.params) h.base (h.close hy le_rfl)).2

theorem genuine (hy : Local s y) :
    Extension.ClosePair s.cap s.P k₁ (pair s) (pair (trial s east y)) :=
  ⟨h.close hy (Nat.sub_le ..), (h.survives hy).mono fun b =>
    ⟨b.transfer, b.safe.per, b.canon⟩, h.tiny hy⟩

omit [Extension.API] in
theorem west_good (hy : Local s y) :
    Ev (∀ t x, x ∈ ki → Reduced.Good (y.1 t x)) := by
  obtain ⟨_, ha⟩ := h.arms
  have hc : Continuous s.u.uncurry :=
    continuous_iff_continuousAt.mpr fun _ => (ha.u _ trivial).continuousAt
  let f : ℝ × V 3 → Ten ℝ := fun p => s.u.uncurry (tx p.1 p.2)
  have hf : Continuous f := hc.comp (txCLE 3).continuous
  let K := f '' (Icc 0 s.P ×ˢ ki)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_ki).image hf
  have hk : K ⊆ {g | Reduced.Good g} := by
    rintro _ ⟨⟨t, x⟩, ht, rfl⟩
    simpa only [f, Ground.uncurry_tx, mem_ofPred_eq] using h.good t x ht.2
  obtain ⟨δ, hδ, hg⟩ := hK.exists_thickening_subset_open Reduced.isOpen_good hk
  filter_upwards [Ground.Iso_valid.evValid.little_one.mp hy.west (δ/2) (half_pos hδ)]
    with _ hd t x hx
  apply hg
  refine Metric.mem_thickening_iff.mpr ⟨s.u t x, ?_, ?_⟩
  · obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico h.east.pos t 0
    rw [zero_add] at hn
    refine ⟨(t - n • s.P, x), ⟨Ico_subset_Icc_self hn, hx⟩, ?_⟩
    simp only [f, Ground.uncurry_tx]
    exact congrFun (h.base.periodic.sub_zsmul_eq (x := t) n) x
  · rw [dist_eq_norm]
    exact (Ground.Iso_eval hd (mem_univ t) x).trans_lt (half_lt_self hδ)

variable [IsoAPI] [MeterAPI]

theorem follows (hy : Local s y) :
    Following s.toRun s.cmd (trial s east y).toRun (trial s east y).cmd := by
  obtain ⟨_, ha⟩ := h.arms
  have hd := h.depth
  refine {
    job := .of_forall rfl
    kit := .of_forall rfl
    device := .of_forall rfl
    P := .of_forall rfl
    span := h.approx.keys.mono fun he => he.span.symm
    period := h.period.symm ▸ hy.periodic
    u := IsoAPI.small_approach (by omega) ha.u hy.west
    v := IsoAPI.small_approach (by omega) ha.v (h.tiny hy)
    recvA := MeterAPI.recvA ha.recvA (by omega) h.approx.wires
    xi := ?_
    knobs := ?_
    slip := ha.following.slip
    tilt := ha.following.tilt
  }
  · change Near (𝓝 s.xi) (s.xi + slot s y.2)
    simpa only [map_zero, add_zero] using (Near.const s.xi).add
      (near_linear (slot s) hy.aux)
  · have hn : Near (𝓝 s.cmd.knobs) (s.cmd.knobs + knobsMap s y.2) := by
      simpa only [map_zero, add_zero] using (Near.const s.cmd.knobs).add
        (near_linear (knobsMap s) hy.aux)
    exact fun i _ => hn.apply i

theorem armed (hy : Local s y) :
    Ev (∃ U, Arms U (trial s east y).toRun (trial s east y).cmd) := by
  obtain ⟨U, hw, ha⟩ := h.wired
  have hf := h.follows hy
  have hd : depth s.cmd + 2 ≤ k₁ := by have := h.depth; omega
  filter_upwards [ha.persists hf, hf.period, h.west_good hy,
    h.survives hy, h.right] with _ hr hp hg hb he
  exact ⟨U, {
    toReads := hr
    works := ha.works
    east_works := ha.east_works
    period := hp
    slicedI := fun x hx => (Reduced.sliced_decode _).mpr
      (hg _ _ (hw.west _ hx))
    slicedE := fun x hx => (Reduced.sliced_decode _).mpr
      (hb.safe.studio.good _ _ (hw.east _ hx))
    u := IsoAPI.clean hd hb.iso
    v := IsoAPI.clean hd hb.safe.iso
    recvA := fun i _ _ => (he.smooth.recvA i).cd.contDiffAt.of_le (by
      exact WithTop.coe_le_coe.mpr (le_top : (↑(6 : ℕ) : ℕ∞) ≤ ⊤))
  }⟩

end Start

/-! ## Tangent convergence -/

structure Trend (s : Console θ) (v : F) (v' : Hy F) : Prop where
  follows : Approach (depth s.cmd) univ uf @v' v
  clean : Ev (Clean (depth s.cmd) univ v')

lemma trend [IsoAPI] (h : Ink s) {v : F} {v' : Hy F} {k}
    (hk : θ.xt - 10000 ≤ k) (hv : v' ≲g[Iso k univ] 1) (hn : Near (𝓝 v) v') :
    Trend s v v' :=
  let hle : depth s.cmd + 2 ≤ k := by have := h.depth; omega
  ⟨IsoAPI.of_pointwise hle hv (fun t x => (hn.apply t).apply x),
    hv.mem.mono fun he => IsoAPI.clean hle he⟩

lemma to_rack {v : F} {v' : Hy F}
    (h : Approach (depth s.cmd) univ uf @v' v) :
    Approach 100 s.cmd.rack.keep uf @v' v :=
  (h.of_le (depth_ge _)).mono (subset_univ _)

lemma near_pair {E L : Type} [TopologicalSpace E] [TopologicalSpace L]
    {x : E × L} {x' : Hy (E × L)} (h₁ : Near (𝓝 x.1) x'.1) (h₂ : Near (𝓝 x.2) x'.2) :
    Near (𝓝 x) x' := h₁.prodMk h₂

def response (s t : Console θ) (v : F × A s) : F :=
  t.nextE (v.1, slot s v.2)

theorem near_periodic [MeterAPI] {b : Hy (B s)} {v : F × A s} (h : Ink s)
    (hp : Function.Periodic v.1 s.P)
    (hu : Clean (depth s.cmd) univ v.1)
    (hv : Clean (depth s.cmd) univ (response s s v))
    (h₁ : Near (𝓝 (s.dtune s.cmd.rack v.1)) b.1)
    (h₂ : ∀ i : s.board, Near
      (𝓝 (s.doutputs v.1 (response s s v) (slot s v.2) (knobsMap s v.2) i)) (b.2 i)) :
    Near (𝓝 ((rows s s).periodic v)) b := by
  have hm : Match s s v (response s s v) (slot s v.2) (knobsMap s v.2) :=
    ⟨.refl _, h.arms, hu, hv, h.period.symm ▸ hp, rfl, rfl, rfl⟩
  refine near_pair (near_pi.mpr fun i => ?_) (near_pi.mpr fun i => ?_)
  · rw [hm.fst i i.2]; exact h₁.apply i
  · rw [hm.snd]; exact h₂ i

namespace Start

variable [Extension.API] [IsoAPI]
variable (h : Start s east)
include h

local notation "t" => trial s east y

theorem tangent (hy : Local s y) {u : F} {u' : Hy F} {ξ : Slots ℝ} {ξ' : Hy (Slots ℝ)}
    (hd : Strike θ u u' ξ ξ') :
    Trend s (s.nextE (u, ξ)) ((t).nextE (u', ξ')) := by
  have hr : Extension.Range θ (θ.xt - 1000) := by
    constructor <;> unfold Turf.xt <;> upar at h.params.tower
  have hb := base_down h.base (Nat.sub_le _ 1000)
  have hc := h.genuine hy
  have hs := hd.size (Nat.sub_le _ 1000)
  exact trend h.toInk (by omega)
    (Extension.API.tangent_bound hr hb hc hs)
    (Extension.API.tangent_near hr hb hc hs (hd.west_near.prodMk hd.slot_near))

variable [MeterAPI]

theorem outputs_near (hy : Local s y) : Near (𝓝 0) (outputs s t) := by
  obtain ⟨_, ha⟩ := h.arms
  have hf := h.follows hy
  rw [← h.zero]
  exact near_pair (ha.licensed.tendsto (to_rack hf.u))
    (near_pi.mpr fun i => ha.tends hf i.2)

variable [Ground.RegAPI]

theorem periodic_near (hy : Local s y) {v : F × A s} {v' : Hy (F × A s)} (hv : Along s v v') :
    Near (𝓝 ((rows s s).periodic v)) ((rows s t).periodic v') := by
  have hd := h.strike hv
  have west := trend h.toInk (Nat.sub_le ..) hd.west hd.west_near
  have response : Trend s (response s s v) (Dye.response s t v') := h.tangent hy hd
  have hp : Ev (Function.Periodic v'.1 s.cmd.job.P) :=
    h.period.symm ▸ hv.actual.mono fun g => g.periodic
  have hm : Ev (Match s t v' (Dye.response s t v') (slot s v'.2) (knobsMap s v'.2)) := by
    filter_upwards [h.fits y, h.armed hy, west.clean, response.clean, hp]
      with _ hf ha hu hv hp using ⟨hf, ha, hu, hv, hp, rfl, rfl, rfl⟩
  obtain ⟨_, ha⟩ := h.arms
  have hf := h.follows hy
  apply near_periodic h.toInk hv.seed.periodic west.follows.clean response.follows.clean
  · refine Near.congr (ha.licensed.tendsto_diff (to_rack hf.u) (to_rack west.follows)) ?_
    exact hm.mono fun m => funext fun i => (m.fst i i.2).symm
  · intro i
    have hk := near_linear (knobsMap s) (near_little.mpr hv.aux)
    exact Near.congr (ha.tends_d hf west.follows response.follows hd.slot_near
      (fun k _ => hk.apply k) hp i.2) (hm.mono fun m => (m.snd i).symm)

omit h [Extension.API] [IsoAPI] [MeterAPI] [Ground.RegAPI] in
theorem alloc_eq {t' : Console θ} (ha : ∃ U, Arms U t'.toRun t'.cmd)
    (z : ℂ) (v : Cx F × Cx (A s)) (w : ℂ)
    (hv : Clean (depth t'.cmd) univ (t'.nextE (v.1 w, twist s z v.2 w)))
    (i : cells s) :
    (rows s t').circle z v w i =
      t'.doutputs 0 (t'.nextE (v.1 w, twist s z v.2 w))
        (twist s z v.2 w) 0 (.alloc i) :=
  let ⟨_, ha⟩ := ha
  circle_eq (fun j => continuous_iff_continuousAt.mpr
      fun _ => (ha.recvA j _ trivial).continuousAt)
    (continuous_iff_continuousAt.mpr fun _ => (hv _ trivial).continuousAt) rfl rfl _

theorem circle_near (hy : Local s y)
    {z : ℂ} {z' : Hy ℂ} {v : Cx F × Cx (A s)}
    {v' : Hy (Cx F × Cx (A s))}
    (hz : ‖z‖ = 1) (hz' : Ev (‖z'‖ = 1)) (hn : Near (𝓝 z) z')
    (hv : WindNear (Phi.Low θ θ.xlo) s.P z z' v v') (w : ℂ) :
    Near (𝓝 ((rows s s).circle z v w)) ((rows s t).circle z' v' w) := by
  have hd := h.bend hz hz' hn hv w
  have r := h.tangent hy hd
  obtain ⟨_, ha⟩ := h.arms
  apply near_pi.mpr
  intro i
  rw [alloc_eq h.arms z v w r.follows.clean]
  let ks : Hy (Hb.Knob → ℝ) := 0
  refine Near.congr (ha.tends_d (ki := @ks) (h.follows hy)
      clean_zero.approach r.follows hd.slot_near
      (fun _ _ => tendsto_const_nhds) (.of_forall (fun _ => rfl))
      ((alloc_mem_board ..).mpr i.2)) ?_
  filter_upwards [h.armed hy, r.clean] with _ ha hv
  exact (alloc_eq ha _ _ _ hv i).symm

end Start

/-! ## Secants -/

variable {δ : Hy ℝ}

lemma scaled {E : Type} [AddCommGroup E] [Module ℝ E]
    {x : Hy E} {p : Gauge E} (hp : p.Valid) (hδ : Ev (0 < δ)) :
    (x ≲g[p] δ) ↔ δ⁻¹ • x ≲g[p] 1 := by
  constructor
  · intro h
    exact (hp.evValid.smul (.refl δ⁻¹) h).trans
      (.of_ev_eq (hδ.mono fun he => inv_mul_cancel₀ he.ne'))
  · intro h
    have hd := hp.evValid.smul (.refl δ) h
    simp only [mul_one] at hd
    exact hd.congr (hδ.mono fun he => smul_inv_smul₀ he.ne' _)

namespace Start

variable [Extension.API] [IsoAPI]
variable (h : Start s east)
include h

local notation "T" => trial s east

set_option synthInstance.maxSize 2048 in
theorem chord {y' : Hy (F × A s)} (hy : Local s y) (hy' : Local s y') (hδ : Ev (0 < δ))
    {u : F} {ξ : Slots ℝ}
    (hd : Strike θ u (δ⁻¹ • (y.1 - y'.1)) ξ (δ⁻¹ • ((T y).xi - (T y').xi))) :
    Trend s (s.nextE (u, ξ)) (δ⁻¹ • ((T y).v - (T y').v)) := by
  have hr := xt_range h.params
  have hc := h.close hy le_rfl
  have hc' := h.close hy' le_rfl
  apply trend h.toInk le_rfl
  · have hu := (scaled (x := y.1 - y'.1) Ground.Iso_valid hδ).mpr hd.west
    have hx := (scaled (x := (T y).xi - (T y').xi) slotsGauge_valid hδ).mpr hd.slot
    have hw : east.wires - east.wires ≲g[Setup.iso θ.xt] δ := by
      simp only [sub_self]
      exact Setup.iso_valid.evValid.zero
    have hv := Extension.API.extend_lip (δ := δ) hr h.base hc hc' hw hu hx
    exact (scaled (x := (T y).v - (T y').v) Ground.Iso_valid hδ).mp hv
  · exact Extension.API.secant (δ := δ) (d := (u, ξ)) hr h.base hc hc' (.of_forall rfl)
      (hd.size le_rfl) (hd.west_near.prodMk hd.slot_near)

theorem secant_near [Ground.RegAPI] [MeterAPI] {y' : Hy (F × A s)}
    (hy : Local s y) (hy' : Local s y') (hδ : Ev (0 < δ))
    {v : F × A s} (hv : Along s v (δ⁻¹ • (y - y'))) :
    Near (𝓝 ((rows s s).periodic v))
      (δ⁻¹ • (outputs s (T y) - outputs s (T y'))) := by
  have hd : Strike θ v.1 (δ⁻¹ • (y.1 - y'.1)) (slot s v.2)
      (δ⁻¹ • ((T y).xi - (T y').xi)) := by
    change Strike _ _ _ _ (δ⁻¹ • ((s.xi + slot s y.2) - (s.xi + slot s y'.2)))
    simp only [add_sub_add_left_eq_sub, ← map_sub, ← map_smul]
    exact h.strike hv
  have hk : Near (𝓝 (knobsMap s v.2)) (δ⁻¹ • ((T y).cmd.knobs - (T y').cmd.knobs)) := by
    change Near _ (δ⁻¹ • ((s.cmd.knobs + knobsMap s y.2) - (s.cmd.knobs + knobsMap s y'.2)))
    simp only [add_sub_add_left_eq_sub, ← map_sub, ← map_smul]
    exact near_linear (knobsMap s) (near_little.mpr hv.aux)
  have hu := trend h.toInk (Nat.sub_le ..) hd.west hd.west_near
  have he := h.chord hy hy' hδ hd
  obtain ⟨_, ha⟩ := h.arms
  have hf := h.follows hy
  have hf' := h.follows hy'
  apply near_periodic h.toInk hv.seed.periodic hu.follows.clean he.follows.clean
  · exact ha.licensed.secant (c := fun i => (@δ i)⁻¹)
      (to_rack hf'.u) (to_rack hf.u) (to_rack hu.follows)
  · intro i
    exact ha.secant (r := δ⁻¹) hf' hf (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)
      hu.follows he.follows hd.slot_near (fun k _ => hk.apply k) i.2

/-! ## Cut approximation -/

theorem edit [Ground.RegAPI] [MeterAPI] (west : Hy Setup) :
    Edit s.toTake 0 (rows s s) (cut s west east) where
  zero := by
    change ‖outputs s (trial s east (s.u, 0))‖ ≺₀ 1
    simpa only [sub_zero] using near_little.mp (h.outputs_near h.local_self)
  secant hy hy' hδ _ hv :=
    near_little.mp (h.secant_near (to_local h.params hy) (to_local h.params hy') hδ hv)
  periodic hy hv := near_little.mp (h.periodic_near (to_local h.params hy) hv)
  circle hz hz' hn hy hv :=
    probe_little.mpr (h.circle_near (to_local h.params hy) hz
      (hz'.mono fun g => g.1) (near_little.mpr hn) hv)

end Start

end Trial

/-!
# Improving a palette with exposed ranks

Given the renderer's hypotheses at a palette, upgrade to a
fitted station. In particular a successful play transfers all the way
through the second chamber at the higher regularity.

* `upgrade`: the approximating settings work for the renderer.
* `fresh`: reinstall rendered take and physical site data after
  success.
* `couple_high`: solution and high regularity at E.
* `publish`: recover the rank conditions; use the geometric
  landing and row completion.
-/

section Transfer

variable {s : Console θ} {west east : Hy Setup}

lemma levels (p : θ.Valid) :
    3 * θ.display ≤ θ.xt - 1000 ∧ θ.xt ≤ θ.pct 90 ∧ θ.pct 90 ≤ θ.palette := by
  unfold Turf.display Turf.xt Turf.pct
  exact ⟨by upar at p.tower, by upar at p.tower, by upar at p.tower⟩

/-! ## Approximating -/

structure Kit (s : Console θ) (west east : Hy Setup) : Prop extends Start s east where
  cipher : Ev (Cipher west east ⊤ s.P)
  west : Setup.Approx (θ.pct 90) s.setup west

theorem prepare [Recorder] [RecordApprox] (h : Ink s)
    (hc : Cipher s.setup s.east θ.palette s.P) :
    ∃ (west east : Hy Setup), Kit s west east := by
  obtain ⟨u, v, hu, hv, hc⟩ := RecordApprox.dense hc
  obtain ⟨m, hm⟩ := exists_near (atTop : Filter ℕ)
  obtain ⟨-, ha, hb⟩ := levels h.params
  exact ⟨u m, v m, {
    toInk := h
    approx := hv.approx (Nat.cast_le.mpr (ha.trans hb)) hm
    right := .of_forall (hc m).east
    cipher := .of_forall (hc m)
    west := hu.approx (Nat.cast_le.mpr hb) hm
  }⟩

theorem Kit.upgrade (h : Kit s west east) :
    Upgrade s.cmd.rack s.toTake 0 (cut s west east) where
  setup := h.cipher.mono fun hc => hc.west
  approx := h.west
  detune _ he := he.mono fun he n hn => congrFun (congrArg Prod.fst he) ⟨n, hn⟩

/-! ## After render -/

def fresh (s : Console θ) (west east : Setup) (τ : Take θ) (a : A s) : Console θ :=
  let t := trial s east (τ.u, a)
  let r : Run θ :=
    { t.toRun with toTake := { τ with P := s.P, scene := west.shrink, k := 0 } }
  { t with toRun := r, site := s.graft r t.cmd }

theorem rack_silence {t : Console θ} (hf : Fits s t) (hc : t.Cold)
    (ho : outputs s t = 0) :
    (∀ n ∈ t.cmd.job.c.nodes, t.detune n = 0) ∧ (∀ i : t.board, t.outputs i = 0) := by
  constructor
  · intro n hn
    rw [← rack_eq t hc.2.1 n]
    have hn : n ∈ Nodes s := by rw [hf.nodes]; exact hn
    exact congrFun (congrArg Prod.fst ho) ⟨n, hn⟩
  · intro i
    have hi : i.val ∈ s.board := by rw [hf.board]; exact i.2
    exact congrFun (congrArg Prod.snd ho) ⟨i, hi⟩

variable [Cusp.Engine]

lemma harvest [Tracks] {w e : Setup} {τ : Take θ} {a : A s}
    (hk : s.east.Keys e) (hp : Plays (cut s w e) (fresh s w e τ a).toTake a) :
    (fresh s w e τ a).On ∧ outputs s (fresh s w e τ a) = 0 ∧
      Filled s (fresh s w e τ a) := by
  have eq : outputs s (fresh s w e τ a) =
      (cut s w e).output ((fresh s w e τ a).u, a) := by
    refine Prod.ext rfl (funext ?_)
    rintro ⟨i, hi⟩
    cases i <;> rfl
  exact ⟨hp.on, eq.trans hp.output, {
    fit := ⟨rfl, hk, rfl, rfl⟩
    circle := hp.circle
    periodicRank := hp.periodicRank
    circleRank := hp.circleRank
  }⟩

/-! ## High regularity and coupling -/

theorem couple_high [Extension.API] [Extension.Coupling]
    (hb : Extension.Base θ s.cap s.P (θ.xt - 1000) (pair s))
    (hc : Cipher s.setup s.east ⊤ s.P)
    (ho : s.On) (hk : s.k = 0) :
    s.Union ⊤ θ.pitch := by
  have p := ho.valid
  have hm : 1000000 ≤ θ.xt - 1000 := by unfold Turf.xt; upar at p.tower
  have hs : Extension.Range θ θ.sound := by
    constructor <;> unfold Turf.sound <;> upar at p.tower
  have hl : θ.pitch ≤ θ.sound - 100 := by
    unfold Turf.pitch Turf.sound Turf.cash; upar at p.tower
  have hc' : Cipher s.setup s.east 100 s.P :=
    {hc with west := hc.west.of_le le_top, east := hc.east.of_le le_top}
  have b := base_down hb ((show 100 ≤ 1000000 from by decide).trans hm)
  have he : Extension.ZeroRim (s.setup.shrink.F s.u) := by
    rw [← ho.shrink]
    intro t x hx
    have hg : s.toTake.F t x = 0 := ho.eqn t (show x ∈ ki from hx.2)
    rw [Take.F, hk, He.Damp.op_off, add_zero] at hg
    exact hg
  exact {
    cipher := hc
    studio := {hb.safe.studio with setup := hc.east}
    pairing := Extension.Coupling.pairing hc' b.safe.studio b.iso b.safe.iso
      b.periodic b.safe.periodic ho.studio.good b.transfer he
    period := hb.safe.periodic
    canon := hb.canon
    per := hb.safe.per
    iso := iso_down
      (Extension.API.high (b := pair s) hs (base_down hb hm) (hc.east.of_le le_top) ho.sound) hl
  }

/-! ## Landing -/

variable [Tracks]
variable {τ : Hy (Take θ)} {a : Hy (A s)}

lemma ev_fresh (h : Result s.toTake 0 (cut s west east) τ a) (hk : s.k = 0) :
    Ev ((fresh s west east τ a).toTake = τ) := by
  filter_upwards [h.period, h.scene, h.freq] with i hp hw hh
  change τ.scene = west.shrink at hw
  change { @τ i with P := s.P, scene := west.shrink, k := 0 } = τ
  rw [← hp, ← hw, ← hh.trans hk]

lemma slots_little (h : Result s.toTake 0 (cut s west east) τ a)
    (b : Hy ℝ) : ‖(τ.slots b).1 - (s.slots b).1‖ ≺₀ 1 := by
  have g : τ.slots b - s.slots b ≺₀g[Gauge.ofNorm] 1 :=
    h.slots.cube_apply (.of_forall (mem_univ b))
  exact (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_fst_le (τ.slots b - s.slots b)))).trans_little
      (Budget.little_base.mp (gbound_ofNorm_iff.mp g))

section

variable [SiteCore] [SiteData] [MeterAPI]
    {e : Env} {laser : Bool}

lemma released [ActAPI] [MoveAPI] {s : Console e.θ} {t : Hy (Console e.θ)}
    (hp : s.east.Periodic s.P)
    (h : Motion e laser s t) (hc : Ev t.Cold)
    (ho : Ev (∀ i : t.board, t.outputs i = 0)) (hf : Ev (Filled s t))
    (hb : Ev (Page.Built e.θ t.tape)) :
    ∃ t, Fitted e laser t ∧ Page.Built e.θ t.tape := by
  have land := h.land
  have fitted : Ev (Fitted e laser t) := by
    apply land.fit
    filter_upwards [land.deck hc ho, hf] with _ d g
    exact ⟨d.1, d.2, g.playable (d.1.poised d.2) hp⟩
  obtain ⟨_, ht⟩ := (fitted.and hb).exists
  exact ⟨_, ht⟩

variable [Ground.RegAPI] [IsoAPI] [Extension.API] [Extension.Coupling]
  [ActAPI] [MoveAPI]

theorem publish {s : Console e.θ} {τ : Hy (Take e.θ)} {a : Hy (A s)}
    (hp : Palette e laser s) (hg : SiteGood e laser s.site)
    (h : Kit s west east) (hr : Result s.toTake 0 (cut s west east) τ a) :
    ∃ t, Fitted e laser t ∧ Page.Built e.θ t.tape := by
  let t : Hy (Console e.θ) := fresh s west east τ a
  have hy := to_local h.toStart.params hr.near
  have hc : Ev t.Cold :=
    .of_forall ⟨rfl, hp.keyed.slip, hp.keyed.tilt⟩
  have he : Ev (t.On ∧ outputs s t = 0 ∧ Filled s t) := by
    filter_upwards [hr.plays, ev_fresh hr hp.outline.cues.k, h.approx.keys] with _ g eq hk
    apply harvest hk
    rw [eq]
    exact g
  have hz : Ev ((∀ n ∈ t.cmd.job.c.nodes, t.detune n = 0) ∧ ∀ i : t.board, t.outputs i = 0) := by
    filter_upwards [he, hc] with _ g hc using rack_silence g.2.2.fit hc g.2.1
  refine released h.east ?_ hc (hz.mono fun g => g.2) (he.mono fun g => g.2.2)
    (hr.plays.mono fun g => g.tape)
  have hf := h.toStart.follows hy
  obtain ⟨hl, hw, _⟩ := levels h.params
  have hl' := hl.trans (Nat.sub_le ..)
  refine {
    palette := hp
    good := hg
    graft := .of_forall rfl
    period := .of_forall rfl
    cap := .of_forall rfl
    cut := hr.cut
    play := he.mono fun g => g.1
    union := ?_
    west := h.west.of_le (hl'.trans hw)
    east := h.approx.of_le hl'
    xi := (h.toStart.close hy le_rfl).xi
    u := hy.west.iso_of_le hl'
    v := (h.toStart.tiny hy).iso_of_le hl
    slots := slots_little (τ := τ) hr
    job := hf.job
    kit := hf.kit
    device := hf.device
    inactive := ?_
    knobs := hf.knobs
    slip := hf.slip
    detune := hz.mono fun g => g.1
  }
  · filter_upwards [h.toStart.survives hy, h.cipher, he] with _ hb hc g
    exact couple_high (s := t) hb hc g.1 rfl
  · apply Ev.of_forall
    intro _ k hk
    change s.cmd.knobs k + knobsMap s a k = 0
    have hk' : k ∉ knobs s := fun hm => hk (s.cmd.adjust_active hm)
    rw [hp.keyed.inactive k hk, knobs_off a hk', add_zero]

variable [Gear.Climate] [PaletteGearAPI] [Recorder] [RecordApprox] [KeyAPI] [RenderAPI]

theorem improve {s : Console e.θ} (hp : Palette e laser s) (hg : SiteGood e laser s.site)
    (he : Exposed s.toTake (rows s s)) :
    ∃ t, Fitted e laser t ∧ Page.Built e.θ t.tape := by
  have hi := ink hp
  have hl := (levels hi.params).2.2
  have seed : Seed s.cmd.rack s.toTake :=
    ⟨hp.outline.live.of_le (Nat.cast_le.mpr hl),
      iso_down hp.outline.iso hl, fun t x => hp.outline.solves t x, hp.mellow⟩
  obtain ⟨west, east, h⟩ := prepare hi hp.outline.union.cipher
  obtain ⟨_, _, hr, _⟩ := RenderAPI.render seed he h.upgrade (h.toStart.edit west)
  exact publish hp hg h hr

end

end Transfer

/-!
# Exposed ranks and rendering

The station construction. At the seed we need ranks for the west
equation with side rows, including for the allocator *before* its
elimination. Use `Reed` for the equation-only rank. Then use a
triangular argument for the extended rank: `Warp` reaches every
allocator target; `Run.Spun` gives the complementary rows at
allocator output zero. These are ranks in the chamber formulation,
allowing both fields to vary, so we also use stability for the
extension into E, to identify exactly the rows from the west-only
problem. This yields the seed rank `Exposed`.

At end, `PaintAPI` provider via pose, spin and transfer.
-/

section Paint

open SmoothBranching.Ground (Iso)

local notation "m" => θ.pct 76

structure Spool [Cusp.Engine] (s : Console θ) : Prop extends Ink s where
  cold : s.k = 0
  shrink : s.scene = s.setup.shrink
  trial : ∃ p, Phi.Trial p s.toTake
  reed : Reed s.setup s.u s.P (θ.pct 88) m
  warp : Warp s.setup s.east s.xi s.cap s.u s.v s.P m
  spun : s.Spun s.cmd

variable {s : Console θ} {z : ℂ}

lemma lower [Ground.RegAPI] (hp : θ.Valid)
    {u : F} (hr : u.Per univ) (hu : (Iso m univ).mem u) :
    (Limp θ).mem u :=
  (high_limp hp).mem (high_mem hp hr hu (by unfold Turf.pct; upar at hp.tower))

lemma okWind [Ground.RegAPI] [PanelAPI] (hp : θ.Valid)
    {P : ℝ} {v : Cx F} (h : TwField P z m v) (hf : ∀ w, CanonI (v w)) :
    WindOK (Iso (θ.pct 74) univ) P z v := by
  have hv (w) := iso_down («m» := θ.pct 74) (h.iso w)
    (by unfold Turf.pct; upar at hp.tower)
  exact ⟨fun w => Filed.canon hp (hf w) (lower hp (h.per w) (h.iso w)), h.shift,
    Ground.Iso_valid.cx_mem.mpr ⟨hv _, hv _⟩⟩

structure Strand (s : Console θ) (u : F) : Prop where
  band : Band (Iso m univ) s.P u
  low : (Limp θ).mem u
  wave : LinearWave s.toTake u 0

lemma Strand.ok [Ground.RegAPI] [PanelAPI] {u : F} (h : Strand s u)
    (hp : θ.Valid) :
    OK (Iso (θ.pct 74) univ) s.P u :=
  ⟨h.band.filed.canon hp h.low, h.band.periodic,
    iso_down h.band.mem (by unfold Turf.pct; upar at hp.tower)⟩

variable [Cusp.Engine]

namespace Spool

variable (h : Spool s)
include h

lemma wave {u f : F} (hf : ∀ t x, x ∈ ki → s.setup.shrink.dF s.u u t x = f t x) :
    LinearWave s.toTake u f := by
  intro t x hx
  rw [Take.dF, h.cold, He.Damp.op_off, add_zero, h.shrink]
  exact hf _ _ hx

lemma force [Ground.RegAPI] [PanelAPI] (hz : ‖z‖ = 1) {f : Cx F}
    (hf : WindOK (Iso (θ.pct 88) univ) s.P z f) :
    ∃ v : Cx F, WindOK (Iso (θ.pct 74) univ) s.P z v ∧
      ∀ w, LinearWave s.toTake (v w) (f w) := by
  have ht (j : ℕ) (hj : (j : ℕ∞) ≤ θ.pct 88) : TwField s.P z j f :=
    { shift := hf.twist
      per := fun w => (hf.canon w).1
      iso := fun w => iso_down (mem_probe hf.mem w) (Nat.cast_le.mp hj) }
  obtain ⟨_, hv, hc, hw⟩ := h.reed _ hz _ ht
  exact ⟨_, okWind h.params hv hc, fun w => h.wave (hw w)⟩

lemma add [TaylorAPI] {u v : F} (hu : Strand s u) (hv : Strand s v) :
    Strand s (u + v) := by
  have hl := Ground.WS_valid.add_mem hu.low hv.low
  refine ⟨hu.band.add Ground.Iso_valid hv.band, hl, ?_⟩
  obtain ⟨_, ht⟩ := h.trial
  apply (linearWave_iff ht hl).mpr
  intro t x hx
  rw [map_add, Pi.add_apply, Pi.add_apply,
    (linearWave_iff ht hu.low).mp hu.wave t hx,
    (linearWave_iff ht hv.low).mp hv.wave t hx]
  exact add_zero _

lemma margin : θ.xt ≤ m := by
  unfold Turf.xt Turf.pct; upar at h.params.tower

lemma clean [IsoAPI] {v : F} (hv : (Iso m univ).mem v) : Clean (depth s.cmd) univ v :=
  IsoAPI.clean ((Nat.add_le_add_left (by decide : 2 ≤ 10002) _).trans
    (h.depth.trans h.margin)) hv

variable [Extension.API] [Extension.Coupling]

lemma bridge {u v : F} {ξ : Slots ℝ}
    (hu : (Iso m univ).mem u) (hv : (Iso m univ).mem v) (hp : v.Per univ)
    (hc : CanonE s.cap v) (hx : slotsGauge.mem ξ)
    (ha : Variation s.east s.xi s.cap s.u s.v u v ξ) :
    v = s.nextE (u, ξ) := by
  have ht := xt_range h.params
  have hl : 100 ≤ θ.xt := Nat.le_trans (by decide) ht.1
  have hl' := hl.trans h.margin
  have b := base_down h.base hl
  have hg : (Extension.gauge θ.xt).mem (u, ξ) := by
    obtain ⟨_, hu⟩ := iso_down hu h.margin
    obtain ⟨_, hx⟩ := hx
    exact ⟨_, Ground.Iso_valid.mono hu (le_max_left ..), slotsGauge_valid.mono hx (le_max_right ..)⟩
  have hv' := iso_down hv hl'
  have hg' : Extension.Response s.cap (pair s) (u, ξ) v :=
    ⟨Extension.Coupling.tangent b.safe.studio b.iso b.safe.iso
      (iso_down hu hl') hv' h.pairing ha, hc, hp, hv'⟩
  exact (Extension.API.tangent_unique ht h.base hg hg').symm

variable [IsoAPI] [Ground.RegAPI]

/-! ## Circle rows -/

lemma circle [PanelAPI] (hz : ‖z‖ = 1) (j : Cx (J s)) :
    ∃ (u : Cx F) (a : Cx (A s)), WindOK (Iso (θ.pct 74) univ) s.P z u ∧
      (∀ w, LinearWave s.toTake (u w) 0) ∧ (rows s s).circle z (u, a) = j := by
  let aux : Cx (A s) := Cx.map (LinearMap.inl ..) j
  obtain ⟨u, v, ξ, hu, hv, hx, hg⟩ := h.warp _ hz _ (twist_valid h.east hz aux)
  obtain ⟨a, ha⟩ := realizeTwist h.east hz hx
  refine ⟨u, a, okWind h.params hu (fun w => (hg w).1), fun w => h.wave (hg w).2.2.1, ?_⟩
  ext w i
  obtain ⟨-, hc, -, he, hy⟩ := hg w
  have hn := h.bridge (hu.iso w) (hv.iso w) (hv.per w) hc
    (Run.slots_mem_twist h.east (by simp [hz]) hx w) he
  obtain ⟨_, hw⟩ := h.arms
  refine (circle_eq (s := s) (t := s) (z := z) (y := (u, a)) (w := w) (ξ := ξ w) (v := v w)
    (fun k => continuous_iff_continuousAt.mpr fun _ => (hw.recvA k _ trivial).continuousAt)
    (continuous_iff_continuousAt.mpr fun _ => (h.clean (hv.iso w) _ trivial).continuousAt)
    hn (congrArg (fun x : Cx _ => x w) ha) i).trans ?_
  change (s.east.readA (v w) + ξ w) i.val.1 i.val.2 = _
  rw [hy, twist_cell _ aux _ i.2]
  rfl

/-! ## Periodic rows -/

lemma cast_rows {u v : F} {ξ y : Slots ℝ}
    (hw : Weave s.setup s.east s.xi s.cap s.u s.v s.P m u v ξ y)
    {dk : Hb.Knob → ℝ} (hk : ∀ k, k ∉ knobs s → dk k = 0) :
    Strand s u ∧ ∃ a, Match s s (u, a) v ξ dk := by
  obtain ⟨a, hx, hk⟩ := realize h.east hw.valid hk
  exact ⟨{
    band := ⟨hw.canonI, hw.west.periodic, hw.west.iso⟩
    low := lower h.params hw.west.per hw.west.iso
    wave := h.wave hw.solves
  }, a, {
    fit := .refl _
    arms := h.arms
    west := h.clean hw.west.iso
    east := h.clean hw.east.iso
    periodic := h.period.symm ▸ hw.west.periodic
    response := h.bridge hw.west.iso hw.east.iso hw.east.per hw.canonE
      (Run.slots_mem h.east hw.valid) hw.variation
    slot := hx
    knobs := hk
  }⟩

variable [MeterAPI]

lemma allocator (b : B s) :
    ∃ (u : F) (a : A s), Strand s u ∧ ∀ i (hi : Meter.alloc i ∈ s.board),
      ((rows s s).periodic (u, a)).2 ⟨_, hi⟩ = b.2 ⟨_, hi⟩ := by
  let x : A s := (fun i => b.2 ⟨.alloc i, (alloc_mem_board ..).mpr i.2⟩, 0)
  obtain ⟨u, v, ξ, hw⟩ := h.warp.weave (slot_valid x)
  obtain ⟨hs, a, hm⟩ := h.cast_rows hw (dk := 0) (fun _ _ => rfl)
  refine ⟨u, a, hs, fun i hi => (hm.snd _).trans ?_⟩
  change (s.east.readA v + ξ) i.1 i.2 = _
  rw [hw.output]
  exact slot_cell x ((alloc_mem_board ..).mp hi)

lemma remainder (b : B s) (r : Frame.Rates)
    (hb : ∀ i (hi : Meter.alloc i ∈ s.board), b.2 ⟨_, hi⟩ = 0) :
    ∃ (u : F) (a : A s), Strand s u ∧
      (rows s s).periodic (u, a) = b ∧ s.signal u = r := by
  obtain ⟨u, v, ξ, dk, hw, hk, hr, hf, hp, ho⟩ := h.spun b.1 (fill _ b.2) r
  obtain ⟨hs, a, hm⟩ := h.cast_rows hw hk
  refine ⟨u, a, hs, Prod.ext ?_ ?_, hr⟩
  · exact funext fun i => (hm.fst i i.2).trans (congrFun hf i)
  · refine funext fun i => (hm.snd i).trans ?_
    obtain ⟨i, hi⟩ := i
    cases i with
    | pin j => exact (hp j ((pin_mem_board ..).mp hi)).trans (fill_mem hi _)
    | row j => exact (ho j ((row_mem_board ..).mp hi)).trans (fill_mem hi _)
    | alloc j =>
      change (s.east.readA v + ξ) j.1 j.2 = _
      rw [hw.output]
      exact (hb j hi).symm

lemma exposed [PanelAPI] [TaylorAPI] : Exposed s.toTake (rows s s) where
  force := h.force
  circle := h.circle
  periodic b r := by
    obtain ⟨u, a, hs, hb⟩ := h.allocator b
    let c := (rows s s).periodic (u, a)
    obtain ⟨v, d, ht, hc, hr⟩ := h.remainder (b-c) (r-s.signal u)
      (fun i hi => sub_eq_zero.mpr (hb i hi).symm)
    have hu := h.add hs ht
    refine ⟨u+v, a+d, hu.ok h.params, hu.wave, ?_, ?_⟩
    · change (rows s s).periodic ((u, a) + (v, d)) = _
      rw [map_add, hc]; exact add_sub_cancel c b
    · rw [map_add, hr, add_sub_cancel]

end Spool

/-! ## Assembly -/

variable [SiteCore] [SiteData] [Tracks] [PaletteAPI] [Gear.Climate] [PaletteGearAPI]
  [LoaderAPI] [CombAPI] [KeyAPI] [Ground.RegAPI] [IsoAPI] [Extension.Coupling]

theorem spool {e : Env} {s : Console e.θ} (hp : Palette e false s)
    (hc : Cured s.cap s.u s.v s.P (e.θ.S * 85 / 100) (e.θ.S * 82 / 100))
    (hs : s.Spun s.cmd) : Spool s := by
  have hl := hp.outline.live
  obtain ⟨hr, hw⟩ := CombAPI.outbound hl.valid hl.one hp.outline.fort le_rfl hc
  refine {
    toInk := ink hp
    cold := hp.outline.cues.k
    shrink := hl.shrink
    trial := ?_
    reed := hr
    warp := hw
    spun := hs
  }
  have h₁ : 500000 ≤ e.θ.palette := by upar at hl.valid.tower
  have h₂ : e.θ.pct 76 ≤ e.θ.palette := by unfold Turf.pct; upar at hl.valid.tower
  obtain ⟨p, C, h⟩ := hp.mellow.exists_loaded (hl.of_le (by exact_mod_cast h₁))
  exact ⟨p, {
    live := hl.of_le (Nat.cast_le.mpr (levels hl.valid).2.2)
    check := ⟨C, h.base⟩
    low := lower hl.valid hl.per (iso_down hp.outline.iso h₂)
  }⟩

public theorem make [Stage] [PoseAPI] [SpinAPI] [TaylorAPI] [PanelAPI] [Extension.API]
    [MeterAPI] [Recorder] [RecordApprox] [RenderAPI] [ActAPI] [MoveAPI]
    [LatchAPI] [StoryAPI] : PaintAPI := by
  constructor
  intro e s _ _ _ _ h hg hd
  obtain ⟨t, rfl, ho, hc⟩ := PoseAPI.pose h hg hd.cd
  obtain ⟨c, hk, hs⟩ := SpinAPI.spin ho hd
  have hp : Palette e false ⟨t, c⟩ := ⟨ho, hk⟩
  obtain ⟨_, hf, hb⟩ := improve hp hg (spool hp hc hs).exposed
  exact ⟨_, hf.bare.rendered hb⟩

end Paint

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Dye.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Dye
