module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Rhythm
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMcRepairCyclic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Extensions.ContDiffAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreenFinitary
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The background at a shifted point

We fix the station data in a `Deck`, including one test vector in
the center. Our deck is standard at level two. The backing assumption
at the base point includes a smooth periodic solution theory for a
bordered operator. `Station` does not require that, at the base,
the bare periodic operator have nontrivial kernel.

The axis `field` is a quadratic approximation for moving the base
point along a center direction. For each standard order, the trim
assumptions and estimates persist near the base and therefore whenever
we have moved along this axis on the scale of the probe wavelength.
We also control variation of the field itself and the adjoint modes.
-/

set_option autoImplicit false

public section
noncomputable section
open SmoothBranching SmoothBranching.Gauge.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

structure Deck (d : ℕ) where
  γ : ℕ
  P : ℝ
  h : Cell
  t : Trim d
  o : Shop
  v : V d

variable {d : ℕ}

namespace Deck

variable (c : Deck d)

@[expose] public section

abbrev D : Doctrine := clip c.γ
abbrev scene : Scene := c.h.scene

def first : U := c.t.Y c.γ c.P c.h c.v
def second : U := c.t.Y₂ c.γ c.P c.h c.v c.v

def field (x : ℝ) : U := c.h.u + x • c.first + x ^ 2 • c.second

def cell (x : ℝ) : Cell := { c.h with u := c.field x }

def dial (x : ℝ) := (c.cell x).dial

def wave (x : ℝ) (w : U) : U := c.D.deval c.scene (c.field x) w
def Z (x : ℝ) : V d →ₗ[ℝ] U := c.t.Z c.γ c.P (c.cell x) c.o

abbrev solve (x : ℝ) : Module.End ℝ (U × V d) := c.t.solve c.γ c.P (c.cell x)

abbrev backed (x : ℝ) (k : ℕ) := c.t.Backed c.γ c.P (c.cell x) k c.o
abbrev cost (x : ℝ) (n : ℕ) := c.t.Cost c.γ c.P (c.cell x) (n + 128) (n + 100)

end

theorem field_zero : c.field 0 = c.h.u := by simp [field]
theorem cell_zero : c.cell 0 = c.h := by simp only [cell, field_zero]

theorem dial_zero : c.dial 0 = c.h.dial := by rw [dial, cell_zero]

end Deck

structure Station (c : Hy (Deck d)) : Prop where
  std : Std 2 c
  base (k : ℕ) : 600000 ≤ k →
    Ev (c.t.Backed c.γ c.P c.h k c.o ∧ Strong c.γ c.P c.h k)

private theorem poly_smooth {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {u v w : E}
    (hu : p.mem u) (hv : p.mem v) (hw : p.mem w) (n : ℕ) :
    Gauge.ofNorm.SmoothNear p n (fun x : ℝ => u + x • v + x ^ 2 • w) 0 := by
  have aux (z : E) (h : p.mem z) (f : ℝ → ℝ) (hf : ContDiffAt ℝ n f 0) :
      Gauge.ofNorm.SmoothNear p n (fun x => f x • z) 0 := by
    obtain ⟨r, h⟩ := h
    refine hf.smoothNear.map hp ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight z)
      ⟨r, hp.nonneg h, fun a b g => hp.mono (hp.smul a h) ?_⟩
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_right g (hp.nonneg h)
  exact ((Gauge.SmoothNear.const Gauge.ofNorm_valid hp ⟨_, Gauge.ofNorm_valid.zero⟩ hu).add
    (aux v hv _ contDiffAt_id)).add (aux w hw _ (contDiffAt_id.pow _))

namespace Station

variable {c : Hy (Deck d)} (s : Station c)
include s

theorem sP : Std 2 c.P := s.std.map Deck.P

private theorem big (k : ℕ) :
    Ev (c.t.Backed c.γ c.P c.h (k + 600000) c.o ∧ Strong c.γ c.P c.h (k + 600000)) :=
  s.base (k + 600000) (by omega)

theorem synchronized : Ev (c.scene.Periodic c.P) :=
  (s.big 0).mono fun h => h.1.firm.hub.period.scene

theorem one : Ev (1 ≤ c.P) :=
  (s.big 0).mono fun h => h.1.firm.hub.one

open scoped ENat

theorem shape (k : ℕ) : Ev (Shape k c.scene) :=
  (s.big k).mono fun h => h.1.firm.hub.shape.of_le
    (by exact_mod_cast (show k ≤ k + 600000 by omega))

theorem shape_succ (k : ℕ) : Ev (Shape (k + 1) c.scene) := by
  simpa only [Nat.cast_add, Nat.cast_one] using s.shape (k + 1)

theorem wire (k : ℕ) : Ev (c.t.Wired c.h.shop c.P k) :=
  (s.big k).mono fun h =>
    ⟨fun i => (h.1.wired.row i).of_le (by omega), fun i => (h.1.wired.col i).of_le (by omega)⟩

variable [Trim.API]

theorem axis_data (k : ℕ) :
    Ev (c.h.shop.Tube c.P k c.first ∧ c.t.read c.P c.first = c.v ∧
        c.h.shop.Tube c.P k c.second ∧ c.t.read c.P c.second = 0) := by
  filter_upwards [s.big k] with _ h
  have f := h.1.toPrimed.uses
  have a := f.one c.v
  have b := f.two c.v c.v
  exact ⟨a.tube.of_le (by omega), a.read, b.tube.of_le (by omega), b.read⟩

theorem field_change (k : ℕ) :
    Ev (∀ x, c.h.shop.Tube c.P k (c.field x - c.h.u) ∧
      c.t.read c.P (c.field x - c.h.u) = x • c.v) := by
  filter_upwards [s.axis_data k] with _ ⟨h, e, g, f⟩ x
  rw [Deck.field, add_assoc, add_sub_cancel_left]
  exact ⟨(h.smul _).add (g.smul _), by rw [map_add, map_smul, map_smul, e, f, smul_zero, add_zero]⟩

theorem field : Roll c.P c.field := by
  refine ⟨s.sP, s.std.map Deck.field, fun k n => ?_⟩
  filter_upwards [s.big k, s.axis_data k] with _ h ⟨a, _, b, _⟩
  have v := h.1.firm.hub
  refine poly_smooth cyclic_valid ?_ a.cyclic b.cyclic _
  exact cyclic_mem.mpr ⟨v.per, v.period.u, v.iso.imp fun _ h => Iso_of_le h (by omega)⟩

theorem dial_smooth (k n : ℕ) (hk : 600000 ≤ k) :
    Ev (Gauge.ofNorm.SmoothNear (dialGauge c.P k) n c.dial 0) := by
  filter_upwards [s.base k hk, s.field.smooth k n] with _ h f
  obtain ⟨r, d⟩ := h.1.firm.hub.dial_mem
  exact f.pair (.const f.src cyclic_valid f.mem ⟨r, d.2⟩)

private theorem dial_near (k : ℕ) :
    Ev (Filter.Tendsto c.dial (𝓝 0) ((dialGauge c.P (k + 600000)).around c.h.dial)) := by
  filter_upwards [s.dial_smooth (k + 600000) 1 (by omega)] with _ h
  rw [← c.dial_zero, ← Gauge.around_ofNorm]
  exact h.around le_rfl

variable [Zoom] [Early] {x : Hy ℝ}

theorem backed (k : ℕ) (hk : HubLevel k) (hx : Ev (x ∈ bar)) :
    Ev (c.backed (b * x) k) := by
  apply near_tick hx (fun y => c.backed y k) (s.std.map fun c y => c.backed y k)
  filter_upwards [s.big k, s.dial_near k] with _ h t
  have turn := h.1.tests.turn (by unfold HubLevel; omega) h.2
  exact (t.eventually turn).mono fun y h => h.tests.of_le hk (by omega)

theorem cost (n : ℕ) (hx : Ev (x ∈ bar)) :
    ∃ C : Hy ℝ, Std 2 C ∧ Ev (c.cost (b * x) n C) := by
  apply local_test (near_tick hx) (s.std.map fun c C y => c.cost y n C)
  filter_upwards [s.big n, s.dial_near n] with _ h t
  have turn := h.1.toPrimed.uses.turn (by unfold HubLevel; omega) h.2
  obtain ⟨C, _, v⟩ := turn.cost (s := n + 128) (j := n + 100)
    (by exact_mod_cast (show 32 ≤ n + 128 by omega))
    (by exact_mod_cast (show n + 100 + 20 ≤ n + 128 by omega))
    (by exact_mod_cast (show n + 128 + 20 ≤ n + 600000 by omega))
  exact ⟨C, t.eventually v⟩

variable (a : V d)

theorem z_close (k : ℕ) (hx : Ev (x ∈ bar)) :
    c.Z (b * x) a - c.Z 0 a ≲g[subp, Cyclic c.P k] b := by
  let j := k + 600000
  have sm : Ev (Gauge.ofNorm.SmoothNear (Cyclic c.P (j - 500)) 1 (fun y => c.Z y a) 0) := by
    filter_upwards [s.big k, s.dial_smooth j 1 (by dsimp [j]; omega)] with _ h f
    have z := (h.1.tests.smooth (by unfold HubLevel; omega) h.2 a).of_le
      (show 1 ≤ 9 by decide)
    rw [← c.dial_zero] at z
    exact z.comp f le_rfl
  have g := rescale (n := 0) (s.sP.map fun P => Cyclic P (j - 500))
    (s.std.map fun c y => c.Z y a) sm
  exact g.map (hx.mono fun hx _ h => cyclic_of_le (Gauge.cube_apply h hx) (by dsimp [j]; omega))

theorem z_base (k : ℕ) : c.Z 0 a ≲g[subp, Cyclic c.P k] 1 := by
  apply std_mem_bound (s.sP.map fun P => Cyclic P k) (s.std.map fun c => c.Z 0 a)
  filter_upwards [s.big k] with _ h
  rw [Deck.Z, Deck.cell_zero]
  exact ((h.1.tests.tube a).of_le (by omega)).cyclic

theorem emit (k : ℕ) :
    ⇑c.t.emit ≲g[subp, Gauge.ofNorm.op (Cyclic c.P k)] 1 := by
  apply std_mem_bound (s.sP.map fun P => Gauge.ofNorm.op (Cyclic P k))
    (s.std.map fun c => ⇑c.t.emit)
  filter_upwards [s.wire (k + 100), s.one] with _ w p
  exact cyclic_valid.finite_upper _ fun y =>
    (((w.wires (by omega) p).emit y).of_le (by omega)).cyclic

/-- Arbitrarily high regularity in the exact solve at one shifted
point, when available on the source. -/
theorem holds (hx : Ev (x ∈ bar)) {f : Hy U}
    (hf : ∀ k : ℕ, Ev (c.h.shop.Tube c.P k f)) (k : ℕ) (y : Hy (V d)) :
    Ev (c.t.Holds c.γ c.P (c.cell (b * x)) k f y
      (c.solve (b * x) (f, y)).1 (c.solve (b * x) (f, y)).2) := by
  filter_upwards [s.backed (k + 600000) (by unfold HubLevel; omega) hx, hf (k + 600000)] with _ h g
  have v := h.toPrimed.uses.solve (by omega) le_rfl g y
  exact ⟨v.tube.of_le (by omega), v.eqn, v.read⟩

end Station

/-! ## Slow coefficients and linear operator estimates

To check the drift hypothesis of the propagation lemma we follow
the structure of the equation: local jets, constraint stage,
nonlocal feedback, wave stage. Coefficients along the axis are
macroscopic families (`Roll`). Constraint and wave stages are
smooth pointwise operations (`Score`); feedback reduces to linear
operations (`Sender`) with strong smoothing. `Late` below is a
small calculus for pairs of rung estimates at a parameter box,
one ordinary estimate and one gaining a wavelength on subtracting
a frozen-background expression.

Relatedly the whole operator preserves rhythm under these shifts.
-/

open SmoothBranching.WJ Stabilization.Branching.WJ
open Stabilization.Branching.EAlg.Reduced (Param)
open scoped ContDiff

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy ℝ} {u : Hy (ℝ → Ground E)}

namespace Roll

theorem pair {v : Hy (ℝ → Ground F)} (hu : Roll P u) (hv : Roll P v) :
    Roll P (fun x t y => (u x t y, v x t y)) :=
  ⟨hu.period, hu.std.map₂ hv.std (fun u v x t y => (u x t y, v x t y)), fun k n =>
    filter_all _ => (¡(hu.smooth k n)).pair_cyclic ¡(hv.smooth k n)⟩

theorem pointwise [FiniteDimensional ℝ E] {L : Hy (E → F)}
    (hu : Roll P u) (sL : Std 2 L) (hL : Ev (ContDiff ℝ ∞ L)) :
    Roll P (fun x t y => L (u x t y)) :=
  hu.map (sL.map fun L w t y => L (w t y)) fun k => ⟨k, fun _ =>
    filter_all _ => smoothNear_cyclic ¡hL ¡(hu.mem k)⟩

variable [CompleteSpace E]

theorem j1 (hu : Roll P u) : Roll P (fun x => (u x).j1) :=
  hu.map (Std.const Ground.j1) fun k => ⟨k + 1 + 1, fun _ =>
    (hu.mem (k + 1 + 1)).mono fun h =>
      (smoothNear_cyclic_j1 (by omega) h).lower_cyclic (by omega)⟩

theorem j2 (hu : Roll P u) : Roll P (fun x => (u x).j2) :=
  hu.map (Std.const Ground.j2) fun k => ⟨k + 1 + 2, fun _ =>
    (hu.mem (k + 1 + 2)).mono fun h =>
      (smoothNear_cyclic_j2 (by omega) h).lower_cyclic (by omega)⟩

end Roll

namespace Rhythm

variable [Zoom] [Early] [CompleteSpace E]

theorem j1 (hu : Rhythm P u) : Rhythm P (fun x => (u x).j1) :=
  hu.map 2 fun k _ _ _ h => h.map (.of_forall fun _ v =>
    box_map_mem cyclic_valid Ground.j1
      (fun _ _ ha hb => cyclic_j1_add ha hb (by omega))
      (fun a _ _ => j1_smul a _)
      (fun _ hw => cyclic_of_le (cyclic_j1 (k := k + 1) (by omega) hw) (by omega))
      v)

theorem j2 (hu : Rhythm P u) : Rhythm P (fun x => (u x).j2) :=
  hu.map 3 fun k _ _ _ h => h.map (.of_forall fun _ v =>
    box_map_mem cyclic_valid Ground.j2
      (fun _ _ ha hb => cyclic_j2_add ha hb (by omega))
      (fun a _ _ => j2_smul a _)
      (fun _ hw => cyclic_of_le (cyclic_j2 (k := k + 1) (by omega) hw) (by omega))
      v)

end Rhythm

/-- One local nonlinear stage, with its input background. -/
structure Score (P : Hy ℝ) (f : Hy (E → F)) (u : Hy (ℝ → Ground E)) : Prop where
  finite : FiniteDimensional ℝ E
  roll : Roll P u
  std : Std 2 f
  smooth : Ev (ContDiff ℝ ∞ f)

namespace Score

variable {f : Hy (E → F)}

theorem iter (h : Score P f u) (n : ℕ) :
    Roll P (fun x t y => iteratedFDeriv ℝ n f (u x t y)) :=
  have := h.finite
  h.roll.pointwise (h.std.map (iteratedFDeriv ℝ n))
    (h.smooth.mono fun h => h.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top))

theorem first (h : Score P f u) :
    Roll P (fun x t y => fderiv ℝ f (u x t y)) :=
  have := h.finite
  h.roll.pointwise (h.std.map (fderiv ℝ))
    (h.smooth.mono fun h => h.fderiv_right (by simp))

theorem rhythm [Zoom] [Early] [CompleteSpace F]
    (h : Score P f u) {v : Hy (ℝ → Ground E)} (hv : Rhythm P v) :
    Rhythm P (fun x t y => fderiv ℝ f (u (b * x) t y) (v x t y)) :=
  have := h.finite
  h.first.rhythm.app hv

end Score

end

local notation "CJet" => Param × Jet1 (Ten ℝ)
local notation "WJet" => Param × Jet2 (Ten ℝ)

namespace Deck

variable (c : Deck d)

@[expose] public section

def cstate (x : ℝ) : Ground CJet :=
  fun t y => (c.scene.envBase t y, (c.field x).j1 t y)

def wstate (x : ℝ) : Ground WJet := c.D.state c.scene (c.field x)

end
end Deck

namespace Station

variable {c : Hy (Deck d)} (s : Station c)
include s

theorem envBase : Roll c.P (fun _ => c.scene.envBase) := by
  refine .const s.sP (s.std.map fun c => c.scene.envBase) fun k => ?_
  filter_upwards [s.shape_succ k, s.synchronized, s.one] with _ sh sync pos
  have a := sh.smooth.envBase
  exact cyclic_mem.mpr ⟨fun t _ => a.per t, sync.envBase,
    a.iso sync.envBase (zero_lt_one.trans_le pos)⟩

variable [Trim.API]

theorem cstate : Roll c.P c.cstate :=
  s.envBase.pair s.field.j1

theorem cscore [ClipAPI] : Score c.P c.D.C c.cstate :=
  ⟨inferInstance, s.cstate, s.std.map (fun c => c.D.C), .of_forall (ClipAPI.C_cd _)⟩

variable [Taylor.API]

theorem env : Roll c.P (fun x => c.D.env c.scene (c.field x)) := by
  refine s.field.map (s.std.map fun c => c.D.env c.scene) fun k => ⟨k + 1 + 2, fun n => ?_⟩
  filter_upwards [s.shape_succ (k + 1), s.synchronized, s.field.mem (k + 1 + 2)] with _ sh hp h
  exact ((Taylor.API.smooth_cyclic _ sh hp (by omega)).env n h).lower_cyclic (by omega)

theorem wstate : Roll c.P c.wstate := s.env.pair s.field.j2

theorem lc [ClipAPI] : Roll c.P (fun x => c.D.lc c.scene (c.field x)) :=
  s.wstate.pointwise (s.std.map fun c => c.D.form.lin) (.of_forall (ClipAPI.lin_cd _))

theorem wscore [ClipAPI] : Score c.P c.D.form.resid c.wstate :=
  ⟨inferInstance, s.wstate, s.std.map (fun c => c.D.form.resid), .of_forall (ClipAPI.resid_cd _)⟩

end Station

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Hy ℝ}

structure Sender (P : Hy ℝ) (L : Hy (Ground E → Ground F)) : Prop where
  period : Std 2 P
  std : Std 2 L
  add : Ev (∀ u v, (Cyclic P 1).mem u → (Cyclic P 1).mem v → L (u + v) = L u + L v)
  smul : Ev (∀ (a : ℝ) u, L (a • u) = a • L u)
  bound (k : ℕ) : Ev (∃ C : ℝ, ∀ u r, Cyclic P 1 u r → Cyclic P k (L u) (C * r))

namespace Sender

variable [Zoom] [Early] {L : Hy (Ground E → Ground F)}
  {B : Hy Box} {A : Hy ℝ}

theorem box (h : Sender P L) (k : ℕ) {u : HC (Ground E)}
    (hu : u ≲g[subp, (Cyclic P 1).box B] A) :
    L u ≲g[subp, (Cyclic P k).box B] A := by
  obtain ⟨C, sC, hC⟩ := (h.period.map₂ h.std fun P L C =>
    ∀ u r, Cyclic P 1 u r → Cyclic P k (L u) (C * r)).ev_exists.mp (h.bound k)
  obtain ⟨r, hr, cost⟩ := hu
  refine ⟨C * r, ?_, Budget.Bound.mul_left (sC.level_bound.mono mac_subp) cost⟩
  filter_upwards [hr, h.add, h.smul, hC] with _ hu add sm bound
  exact box_map_mem cyclic_valid _ add (fun a u _ => sm a u) (fun u => bound u _) hu

theorem rhythm (h : Sender P L) {u : Hy (ℝ → Ground E)} (hu : Rhythm P u) :
    Rhythm P (fun x => L (u x)) :=
  hu.map 1 fun _ _ _ _ g => h.box _ (g.map (.of_forall fun _ h f hf =>
    cyclic_of_le (h f hf) (by omega)))

variable [RegAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {u v : HC (Ground E)} {n : ℕ}

theorem rung (h : Sender P L) (hu : Rung P B n u A) :
    Rung P B n (L u) A :=
  .of_cyclic (h.box _ (hu.cyclic (by omega)))

theorem rung_sub (h : Sender P L) {r : Hy ℝ}
    (huv : Rung P B n (u - v) A) (hv : Rung P B n v r) :
    Rung P B n (L u - L v) A := by
  apply (h.rung huv).congr
  filter_upwards [h.add, (huv.cyclic (k := 1) (by omega)).mem, (hv.cyclic (k := 1) (by omega)).mem]
    with _ add ⟨_, p⟩ ⟨_, q⟩ _ i
  change L (u - v) = L u - L v
  apply eq_sub_of_add_eq
  rw [← add _ _ ⟨_, Gauge.box_at p i⟩ ⟨_, Gauge.box_at q i⟩, sub_add_cancel]

end Sender
end

namespace Station

variable [Taylor.API] {c : Hy (Deck d)} (s : Station c)
include s

theorem csend : Sender c.P c.scene.csend :=
  ⟨s.sP, s.std.map (fun c => c.scene.csend),
   (s.shape 0).mono (fun h _ _ u v => h.smooth.csend_add (cyclic_continuous u le_rfl)
     (cyclic_continuous v le_rfl)),
   .of_forall (fun _ _ => c.scene.csend_smul ..), fun k =>
     filter_all _ => Taylor.API.csend_bound ¡(s.shape_succ k) ¡s.synchronized⟩

theorem usend : Sender c.P c.scene.usend :=
  ⟨s.sP, s.std.map (fun c => c.scene.usend),
   (s.shape 0).mono (fun h _ _ u v => h.smooth.usend_add (cyclic_continuous u le_rfl)
     (cyclic_continuous v le_rfl)),
   .of_forall (fun _ _ => c.scene.usend_smul ..), fun k =>
     filter_all _ => Taylor.API.usend_bound ¡(s.shape_succ k) ¡s.synchronized⟩

variable [Trim.API] [ClipAPI] [Zoom] [Early] {u : Hy (ℝ → U)}

theorem denv (hu : Rhythm c.P u) :
    Rhythm c.P (fun x => c.D.denv c.scene (c.field (b * x)) (u x)) := by
  have g := s.csend.rhythm (s.cscore.rhythm (Rhythm.zero.pair hu.j1))
  simp only [Doctrine.denv_send]
  exact (s.usend.rhythm hu).add g

theorem wave (hu : Rhythm c.P u) :
    Rhythm c.P (fun x => c.wave (b * x) (u x)) :=
  s.wscore.rhythm ((s.denv hu).pair hu.j2)

end Station

section

variable [Zoom]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private structure Late (P : Hy ℝ) (B : Hy Box) (x : HC ℝ) (n : ℕ) (r : Hy ℝ)
    (u : HC (ℝ → Ground E)) : Prop where
  here : Rung P B n (u (b * x)) r
  late : Rung P B n (u (b * vertex B.axes x) - u (b * x)) (b * r)

namespace Late
open scoped SmoothBranching.Ultra.Grow

variable {P : Hy ℝ} {B : Hy Box} {x : HC ℝ} {n : ℕ} {r : Hy ℝ}
  {u v : HC (ℝ → Ground E)}

private theorem fixed {w : HC (Ground E)} (hw : Rung P B n w r) :
    Late P B x n r (fun _ => w) :=
  ⟨hw, .congr .zero (.of_forall fun _ => (sub_self _).symm)⟩

private theorem add (hu : Late P B x n r u) (hv : Late P B x n r v) :
    Late P B x n r (fun y => u y + v y) :=
  ⟨hu.here.add hv.here,
    (hu.late.add hv.late).congr (.of_forall fun _ => sub_add_sub_comm ..)⟩

private theorem pair {w : HC (ℝ → Ground F)} (hu : Late P B x n r u) (hw : Late P B x n r w) :
    Late P B x n r (fun y t z => (u y t z, w y t z)) :=
  ⟨hu.here.pair hw.here, hu.late.pair hw.late⟩

variable [Early] [RegAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem send (hu : Late P B x n r u) {L : Hy (Ground E → Ground F)}
    (h : Sender P L) :
    Late P B x n r (fun y => L (u y)) :=
  ⟨h.rung hu.here, h.rung_sub hu.late hu.here⟩

private theorem through [Micro.TorBoxAPI]
    (hu : Late P B x n r u) {j : ℕ} (h : Tap j B x)
    {l : Hy (ℝ → Ground (E →L[ℝ] F))} (hl : Roll P l) :
    Late P B x n r (fun y t z => l y t z (u y t z)) := by
  have d := h.powClosed subp
  refine ⟨((Rung.of_cyclic (h.roll hl _)).app hu.here d).cost (by ugrow []), ?_⟩
  refine (.add
    (((Rung.of_cyclic (h.roll_top hl _)).app hu.late d).cost ?_)
    ((Rung.of_cyclic (h.roll_diff hl _)).app hu.here d) : Rung ..).congr
    (.of_forall ?_)
  · ugrow []
  · intro _ _ _
    funext t z
    change l _ t z (u _ t z - u _ t z) + (l _ t z (u _ t z) - l _ t z (u _ t z)) = _
    rw [map_sub, sub_add_sub_cancel]
    rfl

end Late
end

/-- Slow variation of the wave operator on the shift scale; variation
across a parameter box, including its difference coefficients. -/
theorem Station.drift [Trim.API] [ClipAPI] [Taylor.API] [Zoom] [Early]
    [RegAPI] [Micro.TorBoxAPI]
    {c : Hy (Deck d)} (s : Station c)
    {j : ℕ} {B : Hy Box} {x : HC ℝ} (h : Tap j B x)
    {r : Hy ℝ} {n : ℕ} {v : HC U} (hv : Rung c.P B (n + 2) v r) :
    Rung c.P B n (c.wave (b * vertex B.axes x) v - c.wave (b * x) v) (b * r) := by
  have a : Late c.P B x n r (fun y => c.D.dlocalC c.scene (c.field y) v) :=
    (Late.fixed (Rung.zero.pair (hv.j1.lower (by omega)))).through h s.cscore.first
  have e : Late c.P B x n r (fun y => c.D.denv c.scene (c.field y) v) := by
    simp only [Doctrine.denv_send]
    exact ((Late.fixed (hv.lower (by omega))).send s.usend).add (a.send s.csend)
  exact ((e.pair (Late.fixed hv.j2)).through h s.wscore.first).late

/-! ## Propagation in the bordered equation

Now we can use sharp propagation for actual solutions from the
trim solve. The gain estimate needed there is at a frozen background,
so it rests directly on linearity and the deterministic cost. We
also include a stability result with no parameter dependence.
-/

section

variable {c : Deck d} {y : ℝ}

private theorem source_ok [Taylor.API] [Trim.API]
    (h : c.backed y 600000) {f w : U} {v a : V d}
    (hw : c.t.Holds c.γ c.P (c.cell y) 100 f v w a)
    (mem : (Cyclic c.P 100).mem f) :
    c.h.shop.Tube c.P 100 f := by
  obtain ⟨p, b, i⟩ := cyclic_mem.mp mem
  refine ⟨p, fun t => ?_, b, i⟩
  rw [show f = c.wave y w - c.t.emit a from eq_sub_of_add_eq hw.eqn.symm]
  exact (h.firm.deval_safe _ hw.tube.safe t).sub
    (((h.wired.wires (by decide) h.firm.hub.one).emit a).safe t)

private abbrev rate (n : ℕ) : Gauge U := Tri (n + 127) (n + 100) univ
private abbrev level (d n : ℕ) : Gauge (U × V d) := (rate n).prod .ofNorm

private theorem cost_apply {z : U × V d} {n : ℕ} {C r : ℝ}
    (cost : c.cost y n C) (hf : c.h.shop.Tube c.P 100 z.1) (hz : level d n z r) :
    level d (n + 1) (c.solve y z) (C * r) := by
  obtain ⟨w, a⟩ := cost hf (Tri_of_le hz.1 (by linarith) le_rfl) hz.2
  exact ⟨Tri_of_le w (by push_cast; linarith) (by omega), a⟩

private theorem gain [Taylor.API] [Trim.API]
    (h : c.backed y 600000) {B : Box} {f w : Cu U} {a : Cu (V d)}
    (hw : B.At (c.t.Holds c.γ c.P (c.cell y) 100 f 0 w a)) {n : ℕ} {C r : ℝ}
    (cost : c.cost y n C) (hf : (rate n).box B f r)
    (mem : ((Cyclic c.P 100).box B).mem f) :
    (level d (n + 1)).box B (w, a) (C * r) := by
  refine Gauge.box_congr (box_map_on (c.solve y) (fun z => c.h.shop.Tube c.P 100 z.1)
    (fun _ _ x y => ⟨x.add y, map_add ..⟩)
    (fun _ _ x => ⟨x.smul _, map_smul ..⟩)
    (fun _ => cost_apply cost)
    (x := (f, 0)) (fun _ i => source_ok h (hw i) ⟨_, Gauge.box_at mem.choose_spec i⟩)
    (Gauge.box_prod_iff.mpr ⟨hf, ?_⟩)) ?_
  · exact (Gauge.ofNorm_valid.box B).zero_of_nonneg ((Tri_valid.box B).nonneg hf)
  · exact fun _ i => h.toPrimed.uses.solve_eq (by decide) (hw i)

private theorem move {z : ℝ} {f w : U} {a : V d}
    (h : c.t.Holds c.γ c.P (c.cell y) 100 f 0 w a) :
    c.t.Holds c.γ c.P (c.cell z) 100 (f + (c.wave z w - c.wave y w)) 0 w a := by
  refine ⟨h.tube, ?_, h.read⟩
  change c.wave z w = _
  rw [add_right_comm, ← show c.wave y w = f + c.t.emit a from h.eqn,
    add_sub_cancel]

end

namespace Station

variable [Zoom] [Early] [Trim.API] [Taylor.API] [RegAPI]
  {c : Hy (Deck d)} (s : Station c)
include s

private theorem frozen {x : Hy ℝ} (hx : Ev (x ∈ bar))
    {B : Hy Box} {f w : HC U} {a : HC (V d)}
    (h : Ev (B.At (c.t.Holds c.γ c.P (c.cell (b * x)) 100 f 0 w a)))
    {n : ℕ} {A : Hy ℝ} (hf : Rung c.P B n f A) :
    Rung c.P B (n + 1) w A ∧ a ≲g[subp, Gauge.ofNorm.box B] A := by
  obtain ⟨C, sC, p⟩ := s.cost n hx
  have g := s.backed 600000 (by unfold HubLevel; decide) hx
  obtain ⟨r, hr, cr⟩ := hf.tri
  have e : (w, a) ≲g[subp, (level d (n + 1)).box B] A :=
    ⟨_, (filter_all _ => gain ¡g ¡h ¡p ¡hr ¡((hf.cyclic (by omega)).mem)),
      Budget.Bound.mul_left (sC.level_bound.mono mac_subp) cr⟩
  obtain ⟨e, g⟩ := (Tri_valid.evValid.box_prod_iff Gauge.ofNorm_valid.evValid).mp e
  exact ⟨⟨h.mono (fun h _ i => (h i).tube.periodic), e⟩, g⟩

section

variable [ClipAPI] [Micro.TorBoxAPI]

theorem carry {f w : Hy (ℝ → U)} {a : Hy (ℝ → V d)}
    (hf : Rhythm c.P f)
    (h : Ev (∀ x ∈ bar, c.t.Holds c.γ c.P (c.cell (b * x)) 100 (f x) 0 (w x) (a x))) :
    Rhythm c.P w ∧ Tempo a := by
  refine propagate (fun x => c.wave (b * x)) hf ?_ ?_ ?_
  · exact h.mono fun h x hx => (h _ hx).tube.periodic
  · intro _ _ _ tap _ _ _ v; exact s.drift tap v
  · intro _ _ _ tap _ _ g
    refine s.frozen tap.top ?_ g
    filter_upwards [h, tap.domain] with _ h dom _ i using move (h _ (dom i))

end

/-- Pointwise stability, for use in testing the soundness of exact
wave slots. -/
theorem stable {x : Hy ℝ} (hx : Ev (x ∈ bar))
    {f w : Hy U} {v a : Hy (V d)}
    (h : Ev (c.t.Holds c.γ c.P (c.cell (b * x)) 100 f v w a))
    {A : Hy ℝ} (hv : ‖v‖ ≲[poly] A) (k : ℕ)
    (hf : f ≲g[poly, Cyclic c.P (k + 128)] A) :
    w ≲g[poly, Cyclic c.P k] A ∧ ‖a‖ ≲[poly] A := by
  have i : f ≲g[poly, Iso (k + 127 + 1) univ] A := hf.map (.of_forall fun _ h => h.2)
  have t := i.iso_tri (hf.mem.mono fun ⟨_, p⟩ => p.1.1)
  obtain ⟨r, hr, cr⟩ : (f, v) ≲g[poly, level d k] A :=
    (Tri_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid).mpr
      ⟨t.tri_of_le (by push_cast; exact le_rfl) (by omega), ⟨_, .of_forall le_rfl, hv⟩⟩
  obtain ⟨C, sC, p⟩ := s.cost k hx
  have out : (w, a) ≲g[poly, level d (k + 1)] A := by
    refine ⟨C * r, ?_, Budget.Bound.mul_left ((sC.level_bound.mono mac_subp).mono subp_poly) cr⟩
    filter_upwards [s.backed 600000 (by unfold HubLevel; decide) hx, h, p, hr, hf.mem]
      with _ g h p hr ⟨_, cf⟩
    rw [← g.toPrimed.uses.solve_eq (by decide) h]
    exact cost_apply p (source_ok g h ⟨_, cyclic_of_le cf (by omega)⟩) hr
  obtain ⟨u, ⟨_, t, g⟩⟩ := (Tri_valid.evValid.prod_iff Gauge.ofNorm_valid.evValid).mp out
  refine ⟨(u.tri_of_le ?_ ?_).tri_iso.map (h.mono fun h _ G => ⟨⟨h.tube.per, h.tube.periodic⟩, G⟩),
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) t).trans g⟩
  · push_cast; linarith
  · omega

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
