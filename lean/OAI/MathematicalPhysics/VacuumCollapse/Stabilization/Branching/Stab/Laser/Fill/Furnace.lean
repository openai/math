module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Reactor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Synthetic equation with wires disabled

Filling across the barrier deals with fields *supported* off the
actuators and sensors. We will localize, extend across the barrier,
and transfer stability. For our auxiliary system on the full chamber
we use the usual globally hyperbolic clip, and an artificial scene
with cables entirely disabled. This file gives basic results on that
scene and its local equation; comparison with the true equation is
pointwise where needed.

We then give and prove the **correction theorem** `Furnace.API.ignite`
for laser arcs, including differentiability even though we solve with
a support that moves from parameter to parameter. This is a component
of Hn2; it lets us work by high Picard on this support.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg
open scoped ContDiff Topology SmoothBranching.FastInstances

open scoped ENat Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
open EAlg.Reduced (Param)

sb_fix_matrix

/-! ## Changing periodicity conventions -/

section
variable {E : Type} {P : ℝ}

theorem time_shift (u : Ground E) (P : ℝ) (x : V 4) :
    u.uncurry (x + tx P 0) = u (x 0 + P) (sp x) := by
  change u _ (sp x + sp (tx P 0)) = _
  rw [sp_tx, add_zero]
  rfl

theorem shift_iff (u v : Ground E) (P : ℝ) :
    (∀ x, u.uncurry (x + tx P 0) = v.uncurry x) ↔
      (∀ t, u (t + P) = v t) := by
  simp only [time_shift]
  exact ⟨fun h t => funext fun y => by simpa only [tx_zero, sp_tx, Ground.uncurry_tx] using h (tx t y),
    fun h x => congrFun (h _) _⟩

@[simp] theorem periodic_uncurry {u : Ground E} :
    Function.Periodic u.uncurry (tx P 0) ↔ Function.Periodic u P :=
  shift_iff ..

@[simp] theorem periodic_curry {u : V 4 → E} :
    Function.Periodic (Ground.curry u) P ↔ Function.Periodic u (tx P 0) := by
  rw [← periodic_uncurry, Ground.uncurry_curry]

@[simp] theorem tiled_uncurry {u : Ground E} :
    Tiled u.uncurry ↔ u.Per univ := by
  simp only [tiled_iff, Ground.uncurry_tx, Ground.Per, mem_univ, forall_true_left]

@[simp] theorem tiled_curry {u : V 4 → E} :
    (Ground.curry u).Per univ ↔ Tiled u := by
  rw [← tiled_uncurry, Ground.uncurry_curry]

theorem high_of_tiled [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} (hP : 0 < P) (hp : Function.Periodic u (tx P 0)) (ht : Tiled u)
    {k : ℕ} (hc : ContDiff ℝ k u) : High k 1 u := by
  intro x
  apply tiled_jet x (.of_forall ht)
  obtain ⟨a,ha⟩ := echo (x := tile x) hP
    (bound_one_iff.mpr ⟨1/2, .of_forall (by intro; rw [abs_norm]; exact norm_sp_tile x)⟩)
  exact ha.jet hp hc.contDiffAt

end

/-! ## Turning off the equipment -/

def mute (s : Scene) : Scene where
  setup := ⟨s.setup.span, 0, 0, 0, s.setup.localS, 0, 0, 0, 0, 0, 0⟩
  paint := ⟨s.paint.dell, s.paint.lam, 0, 0, 0⟩
  xi := 0

namespace mute

variable {s : Scene}

theorem timed (s : Scene) (r : ℝ) : (mute s).Timed r :=
  ⟨⟨fun _ => .zero, fun _ => .zero, fun _ => .zero, fun _ => .zero,
    fun _ => .zero, fun _ => .zero,
    fun _ _ => ⟨rfl,rfl⟩, fun _ _ => ⟨rfl,rfl⟩,
    fun _ _ => ⟨rfl,rfl⟩, fun _ _ _ => rfl⟩, .zero, .zero⟩

theorem shape {k : ℕ∞} (h : Shape k s) : Shape k (mute s) :=
  ⟨⟨⟨h.smooth.setup.localS, fun _ => .zero, fun _ => .zero, fun _ => .zero,
    fun _ => .zero, fun _ => .zero, fun _ => .zero⟩,
    ⟨h.smooth.paint.dell, h.smooth.paint.lam, .zero, .zero⟩⟩,
    ⟨_, one_pos, timed ..⟩, h.span_pos⟩

theorem periodic {P : ℝ} (h : s.Periodic P) : (mute s).Periodic P :=
  ⟨⟨h.setup.span_pos, h.setup.pos, h.setup.reps, h.setup.localS,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    h.dell, h.lam, fun _ => rfl, fun _ => rfl, fun _ => rfl, Setup.valid_zero⟩

theorem senders (s : Scene) :
    (mute s).setup.senders ∪ footprint (mute s).paint.send = ∅ := by
  simp [Setup.senders, mute, footprint_zero]

theorem act (s : Scene) (m : Signals ℝ) : (mute s).act m = 0 := by
  have e : (mute s).scaleWire = 0 := by
    funext t x
    simp [Scene.scaleWire, mute, Ground.j1]
    funext i
    change pd i (fun _ : V 4 => 0) (tx t x) = 0
    simp [pd]
  rw [Scene.act, e]
  funext t x
  simp [push, mute]

end mute

abbrev Field4 := V 4 → Ten ℝ
local notation "U" => Ground (Ten ℝ)

def Silent (s : Scene) (x : V 4) := ∀ m, (s.act m).uncurry x = 0

lemma silent_mute (s : Scene) (x : V 4) : Silent (mute s) x :=
  fun m => by rw [mute.act]; rfl

lemma silent_of_locus {s : Scene} (e : s = s.setup.shrink)
    {x : V 4} (hx : sp x ∈ cube) (h : x ∉ s.setup.locus) : Silent s x := by
  intro m
  by_contra hc
  have hx := s.footprint_act m (mem_footprint hx hc)
  rw [e, Setup.shrink_senders] at hx
  exact h (.inr hx)

/-! ## Local form of the equation -/

/-- The local clipped residual. -/
def dummy (s : Scene) (γ : ℕ) : Rule Param (Ten ℝ) :=
  ⟨s.envBase.uncurry, (clip γ).form.resid⟩

namespace dummy

variable (s : Scene) (γ : ℕ)

theorem nice [ClipAPI] {s : Scene} {k : ℕ} {P : ℝ}
    (hs : Shape (↑k+1) s) (hp : s.Periodic P) : (dummy s γ).Nice P k :=
  have he := periodic_uncurry.mpr hp.envBase
  have ht := hs.smooth.envBase
  have h := tiled_uncurry.mpr (fun t _ => ht.per t)
  ⟨he, h, high_of_tiled hp.setup.pos he h ht.cd, ClipAPI.resid_cd γ⟩

def lc (u : Field4) (x : V 4) : WJ.LC SymIx ℝ :=
  (clip γ).form.lin ((dummy s γ).state u x)

section

variable {s} {x : V 4} (D : Doctrine) (h : Silent s x)
include h

private theorem at_env (u : U) :
    (D.env s u).uncurry x = s.envBase.uncurry x :=
  (congrArg (s.envBase.uncurry x + ·) (h _)).trans (add_zero _)

private theorem at_state (u : U) :
    (D.state s u).uncurry x = (dummy s γ).state u.uncurry x :=
  Prod.ext (at_env D h _) (congrFun (Ground.uncurry_j2 u) x)

private theorem at_deval (u v : U) :
    (D.deval s u v).uncurry x =
      fderiv ℝ D.form.resid ((dummy s γ).state u.uncurry x) (0, WJ.j2 v.uncurry x) := by
  have : (D.denv s u v).uncurry x = 0 := h _
  rw [← at_state γ D h, ← this, ← Ground.uncurry_j2]
  rfl

end

/-! ### Comparison with the clipped equation on the muted scene -/

private theorem mute_state (u : U) (x : V 4) :
    ((clip γ).state (mute s) u).uncurry x = (dummy s γ).state u.uncurry x :=
  at_state γ _ (silent_mute s x) _

theorem mute_lc (u : U) :
    ((clip γ).lc (mute s) u).uncurry = lc s γ u.uncurry :=
  funext fun x => congrArg (clip γ).form.lin (mute_state s γ u x)

theorem mute_eval (u : U) :
    ((clip γ).eval (mute s) u).uncurry = (dummy s γ).eval u.uncurry :=
  funext fun x => congrArg (clip γ).form.resid (mute_state s γ u x)

theorem mute_deval (u : U) {v : U} {x : V 4} (hv : ContDiffAt ℝ 2 v.uncurry x) :
    ((clip γ).deval (mute s) u v).uncurry x =
      (dummy s γ).lin u.uncurry v.uncurry x := by
  rw [Rule.lin_eq _ hv]
  exact at_deval γ _ (silent_mute s x) u v

theorem mute_deval_resid [ClipAPI] (u v : U) (t : ℝ) (x : V 3) :
    (clip γ).deval (mute s) u v t x =
      ((clip γ).lc (mute s) u t x).resid (v.j2 t x) := by
  rw [Doctrine.deval, Doctrine.devalξ_split, Doctrine.denvξ, mute.act,
    Pi.zero_apply, Pi.zero_apply, map_zero, add_zero]
  exact (ClipAPI.regular γ).smooth _

end dummy

/-! ### Comparison with the true residual on a different field -/

structure Relay (s : Scene) (γ : ℕ) (u : Field4) (v : U) (x : V 4) : Prop where
  silent : Silent s x
  safe : Safe γ (u x)
  jets : WJ.j2 u x = WJ.j2 v.uncurry x

namespace Relay

variable {s : Scene} {γ : ℕ} {u : Field4} {v : U} {x : V 4}

theorem refl (h : Silent s x) (hv : Safe γ (v.uncurry x)) :
    Relay s γ v.uncurry v x := ⟨h,hv,rfl⟩

private theorem state (h : Relay s γ u v x) :
    (dummy s γ).state u x = (orthodox.state s v).uncurry x := by
  rw [dummy.at_state γ orthodox h.silent]
  exact Prod.ext rfl h.jets

variable [ClipAPI]

theorem lc (h : Relay s γ u v x) :
    dummy.lc s γ u x = (s.lc v).uncurry x :=
  (ClipAPI.lin_eq (z := (dummy s γ).state u x) h.safe).trans
    (congrArg orthodox.form.lin h.state)

private theorem resid (h : Relay s γ u v x) :
    (dummy s γ).expr =ᶠ[𝓝 ((dummy s γ).state u x)] orthodox.form.resid :=
  ClipAPI.resid_eq h.safe

theorem eval (h : Relay s γ u v x) :
    (dummy s γ).eval u x = (s.F v).uncurry x :=
  h.resid.self_of_nhds.trans (congrArg orthodox.form.resid h.state)

theorem lin (h : Relay s γ u v x)
    {r : Field4} {w : U} (hr : ContDiffAt ℝ 2 r x)
    (he : WJ.j2 r x = WJ.j2 w.uncurry x) :
    (dummy s γ).lin u r x = (s.dF v w).uncurry x := by
  rw [Rule.lin_eq _ hr, Scene.dF, dummy.at_deval γ orthodox h.silent, he,
    h.resid.fderiv_eq]
  simp only [Rule.state, h.jets]

end Relay

/-! ## Agreement if fields agree in the observation region -/

structure Audited (s : Scene) (W : Set (V 4)) : Prop where
  isOpen : IsOpen W
  shrink : s = s.setup.shrink
  shape : Shape 0 s
  locus : s.setup.locus ⊆ W

namespace Audited

variable {s : Scene} {W : Set (V 4)} (h : Audited s W)
variable {u u' v v' : U}
include h

private theorem jets {x} (hx : x ∈ W) (hu : EqOn u.uncurry u'.uncurry W) :
    u.j2.uncurry x = u'.j2.uncurry x := by
  rw [Ground.uncurry_j2, Ground.uncurry_j2]
  exact WJ.j2_congr ((h.isOpen.eventually_mem hx).mono fun _ hx => hu hx)

private theorem probe (hu : EqOn u.uncurry u'.uncurry W) :
    EqOn u.j1.uncurry u'.j1.uncurry (s.region univ) := by
  rintro x ⟨hx,-⟩
  rw [h.shrink, Setup.shrink_sensors] at hx
  exact congrArg Prod.fst (h.jets (h.locus (.inl hx)) hu)

variable (hu : EqOn u.uncurry u'.uncurry W)
include hu

lemma env : s.env u = s.env u' :=
  funext fun _ => h.shape.env_congr .univ orthodox (h.probe hu) trivial

private lemma state {x} (hx : x ∈ W) :
    (s.state u).uncurry x = (s.state u').uncurry x :=
  Prod.ext (congrArg (fun f : Ground Param => f.uncurry x) (h.env hu)) (h.jets hx hu)

lemma eval : EqOn (s.F u).uncurry (s.F u').uncurry W :=
  fun _ hx => congrArg orthodox.form.resid (h.state hu hx)

variable (hv : EqOn v.uncurry v'.uncurry W)
include hv

lemma denv : s.denv u v = s.denv u' v' :=
  funext fun _ =>
    h.shape.denvξ_congr .univ orthodox (h.probe hu) (h.probe hv) (fun _ _ => rfl) trivial

lemma dF : EqOn (s.dF u v).uncurry (s.dF u' v').uncurry W := by
  intro x hx
  suffices fderiv ℝ orthodox.form.resid ((s.state u).uncurry x)
      ((s.denv u v).uncurry x, v.j2.uncurry x) = (s.dF u' v').uncurry x from this
  rw [h.state hu hx, h.denv hu hv, h.jets hx hv]
  rfl

end Audited

theorem footprint_echo {P : ℝ} {E : Type} [Zero E] {u : Ground E}
    (h : Function.Periodic u P) (x : V 4) :
    x + tx P 0 ∈ footprint u ↔ x ∈ footprint u := by
  let g := Homeomorph.addRight (tx P (0 : V 3))
  have e : g ⁻¹' Function.support u.uncurry = Function.support u.uncurry := by
    ext y
    change u.uncurry (y + tx P 0) ≠ 0 ↔ u.uncurry y ≠ 0
    rw [periodic_uncurry.mpr h y]
  change _ ∧ _ ↔ _ ∧ _
  refine and_congr ?_ ?_
  · change x ∈ g ⁻¹' closure (Function.support _) ↔ _
    rw [g.preimage_closure, e]; rfl
  · change sp x + sp (tx P 0) ∈ cube ↔ _
    rw [sp_tx, add_zero]; rfl

theorem periodic_locus {P : ℝ} {s : Setup} (h : s.Periodic P) :
    Function.Periodic (fun x => x ∈ s.locus) (tx P 0) := by
  intro x
  simp only [Setup.locus, Setup.sensors, Setup.senders, mem_union, mem_iUnion,
    footprint_echo (h.recvX _), footprint_echo (h.recvC _), footprint_echo (h.recvA _),
    footprint_echo (h.sendX _), footprint_echo (h.sendC _), footprint_echo (h.sendA _)]

/-! ## Solving on a sleeve

Next we formulate a correction theorem for paths in the high range.

* We take a fixed periodic, stable apparatus and apply it to a laser
  arc of synthetic fields, carrying also an improvement force. Only
  the improvement has to vanish on an inner chamber. The chamber can
  vary (essential here since we want it to hug a ray); there's a
  pointwise exit condition but no requirement on the rate of change.
* The field and the force are quadratic arcs through very high order,
  with bounded velocities and quadratic errors (true as opposed to
  polynomial bounds). As usual there is also nilpotent input.
* We get a correction to the field. It and its variations are smaller
  than modulation size, through the desired high order. For this we
  spend some room in regularity.
-/

set_option genSizeOf false
set_option genInjectivity false

variable [Keys]

abbrev Disk {e : Cal.Env} (p : Hy (Cue e)) := Ev (‖p‖ < 6)

/-- Like a sting, but can read any component (in particular the unit
rotation by the twist). -/
inductive Touch (e : Cal.Env)
  | vel (v : Hy (Cue e))
  | nil (z : Hy ℂ) (i : OKey e) (w : Hy ℂ)

variable {e : Cal.Env}

namespace Touch

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def read (a : Arc e E) (p : Hy (Cue e)) : Touch e → Hy E
  | vel v => a.vel p v
  | nil z i w => a.nil p z i w

def after : Touch e → Touch e
  | vel v => vel v
  | nil z i w => nil z i (w*z)

def Allowed : Touch e → Prop
  | vel _ => True
  | nil z _ w => Ev (‖z‖ = 1) ∧ ‖w‖ ≲ 1

def speed : Touch e → Hy ℝ
  | vel v => ‖v‖
  | nil .. => 1

def Good (r : Touch e) := r.Allowed ∧ r.speed ≲ 1

lemma Allowed.after {r : Touch e} (h : r.Allowed) : r.after.Allowed := by
  cases r with
  | vel => exact h
  | nil z i w =>
    exact ⟨h.1, h.2.congr (h.1.mono fun hz => by rw [norm_mul, hz, mul_one]) (.of_forall rfl)⟩

def ofSting : Sting e → Touch e
  | .tangent v => vel v
  | .nil z i false => nil z i 1
  | .nil z i true => nil z i (-Complex.I)

lemma good_sting {s : Sting e} (h : s.Good) : (ofSting s).Good := by
  cases s with
  | tangent => exact ⟨trivial, h⟩
  | nil z i b =>
    cases b <;> exact ⟨⟨h, .const _⟩, .refl _⟩

lemma read_sting (s : Sting e) (a : Arc e E) (p : Hy (Cue e)) [UIdx] :
    (ofSting s).read a p = a.grad p s := by
  cases s with
  | tangent => rfl
  | nil _ _ b => cases b <;> rfl

lemma read_map {F : Type} [AddCommGroup F] [Module ℝ F] (r : Touch e) (a : Arc e E)
    (L : Hy (E →ₗ[ℝ] F)) (p : Hy (Cue e)) [UIdx] :
    r.read (a.map L) p = L (r.read a p) := by cases r <;> rfl

end Touch

section

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def plus (a b : Arc e E) : Arc e E where
  fn p := a.fn p + b.fn p
  vel p v := a.vel p v + b.vel p v
  nil p z i := a.nil p z i + b.nil p z i

lemma Touch.read_plus (r : Touch e) (a b : Arc e E) (p : Hy (Cue e)) [UIdx] :
    r.read (plus a b) p = r.read a p + r.read b p := by cases r <;> rfl

end

/-- Periodicities including variations. -/
structure Cord (P : ℝ) (a : Arc e Field4) (p : Hy (Cue e)) : Prop where
  tiled : Ev (Tiled (a.fn p))
  time : Ev (Function.Periodic (a.fn p) (tx P 0))
  variation (r : Touch e) (hr : r.Allowed) : Ev (Tiled (r.read a p))
  twist (r : Touch e) (hr : r.Allowed) :
    Ev (∀ x, r.read a p (x + tx P 0) = r.after.read a p x)

/-- Below modulation size, scaled by a velocity. -/
def Mist (k : ℕ) (b : Hy ℝ) (v : Hy Field4) :=
  ∃ r : Hy ℝ, r ≺ pulse.σ ∧ High k (b*r) v

def inner (c : Shop) : Set (V 4) := {x | sp x ∈ c.inner (x 0)}

/-- A chamber and station. -/
structure Furnace where
  scene : Scene
  γ : ℕ
  P : ℝ
  n : ℕ
  web : Shop
  a : Field4

namespace Furnace

variable (F : Furnace)

abbrev top := F.n + 500
abbrev law := dummy F.scene F.γ

def cell (c : Shop) (u : Field4) : Reactor.Cell :=
  ⟨c, mute F.scene, Ground.curry u⟩

structure Hot : Prop where
  level : 600000 ≤ F.n
  nice : F.law.Nice F.P F.top
  high : High F.top 1 F.a
  working (k) : F.n ≤ k → k ≤ F.top →
    Reactor.Working F.γ F.P (F.cell F.web F.a) k

/-- The geometry required of a variable shop. -/
structure Sleeve (c : Hy Shop) (u : Hy Field4) : Prop where
  bend : Reactor.Bend F.P F.web c
  good : Ev c.Good
  periodic : Ev (c.Periodic F.P)
  isOpen : Ev (IsOpen (inner c))
  past : Ev (Shop.Past (Reactor.optic F.γ (Ground.curry u)) univ c.inner)

/-- Errors and corrections both have the same support and size. -/
structure Faint (k : ℕ) (c : Hy Shop) (f : Arc e Field4) (p : Hy (Cue e)) : Prop where
  small : Mist k 1 (f.fn p)
  zero : Ev (EqOn (f.fn p) 0 (inner c))
  small_var (r : Touch e) (hr : r.Allowed) : Mist k r.speed (r.read f p)
  zero_var (r : Touch e) (hr : r.Allowed) : Ev (EqOn (r.read f p) 0 (inner c))

/-- Inputs at a parameter, except the geometric condition `Sleeve`. -/
structure Charge (c : Hy Shop) (t f : Arc e Field4) (p : Hy (Cue e)) : Prop where
  field : Cord F.P t p
  force : Cord F.P f p
  gap : High F.top pulse.σ (t.fn p - F.a)
  var (r : Touch e) (hr : r.Allowed) : High F.top r.speed (r.read t p)
  tiny : Faint F.top c f p

/-- Quadratic estimate expressed with an abstract spacer. -/
def Spaced (k : ℕ) (t : Arc e Field4) :=
  ∀ (p : Hy (Cue e)), Disk p →
    ∀ (d : Spacing .base) (v : Hy (Cue e)), ‖v‖ ≲ d.v → Disk (p + d.t • v) →
    ∀ x : Hy (V 4),
      Fit d k (t.fn p) (t.fn (p + d.t • v)) (t.vel p v) x

/-- Analytic input. -/
structure Load (c : Hy (Cue e → Shop)) (t f : Arc e Field4) : Prop where
  charge (p : Hy (Cue e)) : Disk p → F.Charge (c p) t f p
  spaced : Spaced F.top t
  spaced_force : Spaced F.top f
  origin : Ev (f.fn 0 = 0)

/-- Change in residual equals the force, in the chamber. -/
structure Spark (c : Hy Shop) (t f w : Arc e Field4) (p : Hy (Cue e)) : Prop where
  cord : Cord F.P w p
  tiny : Faint F.n c w p
  eqn : Ev (EqOn (F.law.eval (t.fn p + w.fn p) - F.law.eval (t.fn p)) (f.fn p) (sp ⁻¹' c.out))
  var (r : Touch e) (hr : r.Allowed) :
    Ev (EqOn (F.law.lin (t.fn p + w.fn p) (r.read t p + r.read w p) -
      F.law.lin (t.fn p) (r.read t p)) (r.read f p) (sp ⁻¹' c.out))

structure Fire (c : Hy (Cue e → Shop)) (t f w : Arc e Field4) : Prop where
  spark (p : Hy (Cue e)) : Disk p → F.Spark (c p) t f w p
  jets : Ev (Jets (Gauge.ofNorm.cube F.n univ) (Metric.ball 0 6) w.fn w.vel)
  origin : Ev (w.fn 0 = 0)

/-- The correction theorem. -/
class API : Prop where
  ignite {e : Cal.Env} {F : Furnace} {c : Hy (Cue e → Shop)} {t f : Arc e Field4} :
    F.Hot → F.Load c t f →
    (∀ p : Hy (Cue e), Disk p → F.Sleeve (c p) (t.fn p)) →
    ∃ w, F.Fire c t f w

end Furnace

/-! ## More estimates and arc tools -/

section
open scoped SmoothBranching.Ultra.Grow
omit [Keys]
open Branching.Ground SmoothBranching.Ground

variable {k : ℕ} {r s : Hy ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : Hy (V 4 → E)}

namespace High

lemma iso (h : High k r u) : Ground.curry u ≲g[Iso k univ] r :=
  .iso_univ_of_jet (by simp only [uncurry_curry]; exact h)

lemma of_iso [CompleteSpace E] {m : ℕ} {u : Hy (Ground E)}
    (h : u ≲g[Iso m univ] r) (hm : k < m) : High k r u.uncurry :=
  GBound.iso_univ_jet (h.map (.of_forall fun _ h => Iso_of_le h hm))

lemma cube (h : High k r u) :
    u ≲g[Gauge.ofNorm.cube k univ] r :=
  .cube_univ_of_jet h

lemma iso_tiny (h : High k r u) (hrs : r ≺ s) :
    Ground.curry u ≺₀g[Iso k univ] s :=
  h.iso.trans_rel (Budget.strict_base.mpr hrs).little

lemma c1 (h : High k r u) (hk : 1 ≤ k) : Ev (ContDiff ℝ 1 u) := by
  simpa only [Nat.cast_one] using (h.of_le hk).cd

lemma c2 (h : High k r u) (hk : 2 ≤ k) : Ev (ContDiff ℝ 2 u) := by
  simpa only [Nat.cast_ofNat] using (h.of_le hk).cd

lemma of_gap (hv : High k r v) (h : High k r (u - v)) : High k r u := by
  simpa only [sub_add_cancel] using h.add hv

lemma echo_shift (h : High k r u) (d : Hy (V 4)) :
    High k r (fun z => u (z + d)) := by
  intro x
  refine (JetAt.comp_add_left d (h _)).congr (.of_forall ?_)
  intro
  exact .of_forall fun y => congrArg u (add_comm ..)

end High

theorem σ_small : pulse.σ ≺ 1 := by ugrow [pulse.σ_sub, pulse.a_sub]

namespace Mist

variable {u v : Hy Field4}

lemma of_le (h : Mist k r u) {m : ℕ} (hm : m ≤ k) : Mist m r u :=
  let ⟨a,h,h'⟩ := h
  ⟨a,h,h'.of_le hm⟩

lemma mono (h : Mist k r u) (hrs : r ≲ s) : Mist k s u :=
  let ⟨a,h,h'⟩ := h
  ⟨a,h,h'.mono (hrs.mul (.refl _))⟩

lemma high (h : Mist k r u) : High k (r*pulse.σ) u :=
  let ⟨_,h,h'⟩ := h
  h'.mono ((.refl _ : r ≲ r).mul h.bound)

lemma one (h : Mist k 1 u) : High k pulse.σ u := by
  simpa only [one_mul] using h.high

lemma finite (h : Mist k r u) : High k r u :=
  h.high.mono (by simpa only [mul_one] using Bound.mul (.refl r) σ_small.bound)

lemma iso (h : Mist k 1 u) :
    Ground.curry u ≺₀g[Iso k univ] pulse.σ := by
  obtain ⟨a,h,h'⟩ := h
  simp only [one_mul] at h'
  exact h'.iso_tiny h

lemma sub (hu : Mist k r u) (hv : Mist k r v) : Mist k r (u - v) := by
  obtain ⟨a,ha,u'⟩ := hu
  obtain ⟨b,hb,v'⟩ := hv
  rcases bound_total a b with h|h
  · exact ⟨_,hb,(u'.mono (.mul (.refl _) h)).sub v'⟩
  · exact ⟨_,ha,u'.sub (v'.mono (.mul (.refl _) h))⟩

end Mist
end

namespace Furnace.Spaced

lemma joint {k : ℕ} {a : Arc e Field4}
    (h : ∀ p : Hy (Cue e), Disk p →
      ∀ x : Hy (V 4), JetAt .base (k+2) 1 (Function.uncurry a.fn) (p,x))
    (vel : Ev (a.vel = dv a.fn)) : Spaced k a := by
  intro p hp d v hv ht x
  have hd := fit_dv (d := d) (Budget.bound_base.mpr hv)
    (fun q hq => h q (disc_line ht hp hq) x)
  exact hd.congr (.of_forall .rfl) (.of_forall .rfl) (vel.mono fun vel => by rw [vel])

end Furnace.Spaced

namespace Cord

variable {P : ℝ} {p : Hy (Cue e)} {a b : Arc e Field4}

lemma add (ha : Cord P a p) (hb : Cord P b p) : Cord P (plus a b) p where
  tiled := (ha.tiled.and hb.tiled).mono fun ⟨h,h'⟩ i => (h i).add (h' i)
  time := (ha.time.and hb.time).mono fun ⟨h,h'⟩ => h.add h'
  variation r hr := by
    simp only [Touch.read_plus]
    exact ((ha.variation r hr).and (hb.variation r hr)).mono fun ⟨h,h'⟩ i => (h i).add (h' i)
  twist r hr := by
    simp only [Touch.read_plus]
    exact ((ha.twist r hr).and (hb.twist r hr)).mono fun ⟨h,h'⟩ x =>
      congrArg₂ (· + ·) (h x) (h' x)

lemma vel_time (ha : Cord P a p) (v : Hy (Cue e)) :
    Ev (Function.Periodic (a.vel p v) (tx P 0)) :=
  ha.twist (.vel v) trivial

private lemma dv_period {q v : Cue e} {d : V 4} {f : Cue e → Field4}
    (h : ∀ᶠ x in 𝓝 q, Function.Periodic (f x) d) :
    Function.Periodic (dv f q v) d := by
  intro y
  have : (fun z => f z (y+d)) =ᶠ[𝓝 q] (fun z => f z y) :=
    h.mono fun _ h => h y
  rw [dv, this.fderiv_eq]; rfl

lemma twist_nil (ha : Cord P a p) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (∀ w x, a.nil p z i w (x + tx P 0) = a.nil p z i (w*z) x) := by
  filter_upwards [ha.twist (.nil z i 1) ⟨hz, .const _⟩,
    ha.twist (.nil z i (-Complex.I)) ⟨hz, .const _⟩] with _ h h' w x
  have : Cx.map (LinearMap.proj (x + tx P 0)) (a.nil p z i) =
      z • Cx.map (LinearMap.proj x) (a.nil p z i) := Cx.ext_pair (h x) (h' x)
  exact congrArg (fun u => u w) this

end Cord

lemma Disk.all {P : Hy (Cue e → Prop)} (h : ∀ q : Hy (Cue e), Disk q → Ev (P q)) :
    Ev (∀ q, ‖q‖ < 6 → P q) := ev_forall.mpr fun q => ev_imp.mpr (h q)

lemma Disk.near {p : Hy (Cue e)} {P : Hy (Cue e → Prop)} (hp : Disk p)
    (h : ∀ q : Hy (Cue e), Disk q → Ev (P q)) :
    Ev (∀ᶠ q in 𝓝 p, P q) := by
  filter_upwards [hp, Disk.all h] with _ hp hd
  exact (continuousAt_id.norm.eventually (gt_mem_nhds hp)).mono hd

lemma Disk.zero : Disk (e := e) 0 := Ev.of_forall (by norm_num)

lemma Cord.of_dv {P : ℝ} {p : Hy (Cue e)} {a : Arc e Field4}
    (ht : ∀ q : Hy (Cue e), Disk q → Ev (Tiled (a.fn q)))
    (hh : ∀ q : Hy (Cue e), Disk q → Ev (Function.Periodic (a.fn q) (tx P 0)))
    (vel : Ev (a.vel = dv a.fn))
    (hp : Disk p)
    (hn : ∀ (z : Hy ℂ), Ev (‖z‖ = 1) → ∀ (i : OKey e) (w : Hy ℂ), ‖w‖ ≲ 1 →
      Ev (Tiled (a.nil p z i w)) ∧
      Ev (∀ x, a.nil p z i w (x + tx P 0) = a.nil p z i (w*z) x)) :
    Cord P a p where
  tiled := ht p hp
  time := hh p hp
  variation r hr := by
    cases r with
    | nil z i w => exact (hn z hr.1 i w hr.2).1
    | vel v =>
      filter_upwards [vel, hp.near (P := fun q => Tiled (a.fn q)) ht] with _ he ht j
      rw [Touch.read, he]
      exact dv_period (ht.mono fun _ h => h j)
  twist r hr := by
    cases r with
    | nil z i w => exact (hn z hr.1 i w hr.2).2
    | vel v =>
      filter_upwards [vel, hp.near (P := fun q => Function.Periodic (a.fn q) (tx P 0)) hh] with _ he hh
      simp only [Touch.after, Touch.read, he]
      exact dv_period hh

end
end

/-!
# Correction on a variable sleeve

We prove the path correction theorem (`Furnace.API`). The reactor (a
high Picard engine) inverts the muted equation and its linearization on
the required supports. This already gives our correction and its
variations; but we must also prove *genuine* differentiability in the
laser disk. Note the support constraint moves!

Here is the trick. Over two nearby parameters, we work with the **intersection**
of the two inner chambers. This suffices for upper estimates: it follows
the reference chamber, though we do not need outflow or even well-behaved
stencils for it. Test the PDE at the next parameter by a linear candidate
from the first parameter. It has quadratic equation error; reactor
control on the intersection gives the same error estimate for the field
itself (we spend some regularity). This proves path jets.
-/

noncomputable section

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Branching.Ha SmoothBranching.Ha
open scoped ContDiff Topology SmoothBranching.FastInstances

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Furnace

variable {c : Shop} {P : ℝ}

/-! ## Supported fields -/

/-- Stateful support via the linear trace. -/
structure Hem (c : Shop) (u : Field4) : Prop where
  tiled : Tiled u
  fits (t : ℝ) : c.Fits t (trace t (Ground.curry u)).1 ∧ c.Fits t (trace t (Ground.curry u)).2

namespace Hem

variable {u v : Field4}

lemma iff (hu : ContDiff ℝ 1 u) :
    Hem c u ↔ Tiled u ∧ c.FitsOn univ (Ground.curry u) := by
  have h : (Ground.curry u).Class 1 univ := by
    intro t _ x
    rw [uncurry_curry, Nat.cast_one]
    exact hu.contDiffAt
  constructor
  · intro g
    refine ⟨g.tiled, fun t ht => ?_⟩
    have g := g.fits t
    rw [h.trace_eq ht] at g
    exact g
  · rintro ⟨ht,hf⟩
    exact ⟨ht,fun t => by rw [h.trace_eq trivial]; exact hf t trivial⟩

lemma zero (h : Hem c u) : EqOn u 0 (inner c) := by
  intro x hx
  have : (Ground.curry u).uncurry x = 0 := (h.fits _).1.2 _ hx
  rw [uncurry_curry] at this; exact this

lemma add (h : Hem c u) (g : Hem c v) : Hem c (u + v) := by
  refine ⟨fun i => (h.tiled i).add (g.tiled i), fun t => ?_⟩
  rw [show Ground.curry (u+v) = Ground.curry u + Ground.curry v from rfl, map_add]
  exact ⟨(h.fits t).1.add (g.fits t).1, (h.fits t).2.add (g.fits t).2⟩

lemma sub (h : Hem c u) (g : Hem c v) : Hem c (u - v) := by
  refine ⟨fun i => (h.tiled i).sub (g.tiled i), fun t => ?_⟩
  rw [show Ground.curry (u-v) = Ground.curry u - Ground.curry v from rfl, map_sub]
  exact ⟨(h.fits t).1.sub (g.fits t).1, (h.fits t).2.sub (g.fits t).2⟩

lemma smul (a : ℝ) (h : Hem c u) : Hem c (a • u) := by
  refine ⟨fun i x => congrArg (a • ·) (h.tiled i x), fun t => ?_⟩
  rw [show Ground.curry (a • u) = a • Ground.curry u from rfl, map_smul]
  exact ⟨(h.fits t).1.smul a, (h.fits t).2.smul a⟩

lemma nil : Hem c 0 := by
  refine ⟨fun _ _ => rfl, fun t => ?_⟩
  rw [show Ground.curry 0 = (0 : Ground (EAlg.Ten ℝ)) from rfl, map_zero]
  exact ⟨Shop.fits_zero, Shop.fits_zero⟩

end Hem

def loop (P : ℝ) (u : Field4) : Field4 := fun x => u (x + tx P (0 : V 3))

lemma Hem.looped {u} (h : Hem c u) (hu : ContDiff ℝ 1 u) (hp : c.Periodic P) :
    Hem c (loop P u) := by
  refine (Hem.iff (hu.comp (contDiff_id.add contDiff_const))).mpr ?_
  refine ⟨fun i x => ?_, ?_⟩
  · dsimp
    rw [add_right_comm]
    exact h.tiled i _

  · have e : Ground.curry (loop P u) = fun t => Ground.curry u (t+P) := by
      funext t y
      simpa only [uncurry_curry, tx_zero, sp_tx] using! time_shift (Ground.curry u) P (tx t y)
    change c.FitsOn _ (Ground.curry (loop P u))
    rw [e]
    intro t _
    have ht : Ground.dt (fun t => Ground.curry u (t+P)) t = (Ground.curry u).dt (t+P) :=
      funext fun y => deriv_comp_add_const (fun t => Ground.curry u t y) P t
    rw [ht]
    have ⟨a,b⟩ := ((Hem.iff hu).mp h).2 (t+P) trivial
    unfold Shop.Fits Shop.Safe at a b
    rw [hp t] at a b
    exact ⟨a,b⟩

/-- Restricting the inner chamber to the overlap. -/
def meet (c d : Shop) : Shop :=
  { c with inner := fun t => c.inner t ∩ d.inner t }

lemma Hem.left {u} (h : Hem c u) (d : Shop) : Hem (meet c d) u :=
  ⟨h.tiled, fun t =>
    let ⟨⟨f,h⟩,⟨g,k⟩⟩ := h.fits t
    ⟨⟨f,fun _ hx => h _ hx.1⟩, ⟨g,fun _ hx => k _ hx.1⟩⟩⟩

lemma Hem.right {d : Shop} {u} (h : Hem d u) (e : d.erase = c.erase) :
    Hem (meet c d) u :=
  have map {v : V 3 → EAlg.Ten ℝ} (g : d.Canon v) : (meet c d).Canon v :=
    show c.erase.Canon v from e ▸ (show d.erase.Canon v from g)
  ⟨h.tiled, fun t =>
    let ⟨⟨f,h⟩,⟨g,k⟩⟩ := h.fits t
    ⟨⟨map f,fun _ hx => h _ hx.2⟩, ⟨map g,fun _ hx => k _ hx.2⟩⟩⟩

lemma bend_meet {d f : Hy Shop} (h : Reactor.Bend P c d) (g : Reactor.Bend P c f) :
    Reactor.Bend P c (meet d f) :=
  ⟨h.erase, fun _ hx y hy n => (h.inside _ hx y hy n).and (g.inside _ hx y hy n)⟩

section

variable (F : Furnace) (c : Shop) (u f w : Field4)

/-- Uncurried correction equation. -/
structure Adjust : Prop where
  hem : Hem c w
  eqn : EqOn (F.law.eval (u + w) - F.law.eval u) f (sp ⁻¹' c.out)

/-- Uncurried linear solution. -/
structure Linear : Prop where
  hem : Hem c w
  eqn : EqOn (F.law.lin u w) f (sp ⁻¹' c.out)

lemma force (ht : Tiled f) (hz : EqOn f 0 (inner c)) :
    Reactor.Force (F.cell c u) (Ground.curry f) :=
  ⟨tiled_curry.mpr ht, fun t _ hx => hz (by simpa [inner])⟩

private lemma agree {g : Ground (EAlg.Ten ℝ)} {a : Field4} (he : g.uncurry = a) :
    (∀ t, EqOn (g t) (Ground.curry f t) c.out) ↔ EqOn a f (sp ⁻¹' c.out) := by
  rw [← he]
  constructor
  · intro h x hx
    rw [uncurry_apply, h _ hx, curry_apply, tx_sp]
  · intro h t y hy
    rw [← uncurry_tx g]
    exact h (by simpa)

lemma adjust_iff (hw : ContDiff ℝ 1 w) :
    F.Adjust c u f w ↔ Reactor.Corr F.γ (F.cell c u) (Ground.curry f) (Ground.curry w) := by
  have e : ((clip F.γ).eval (mute F.scene) (Ground.curry u + Ground.curry w) -
      (clip F.γ).eval (mute F.scene) (Ground.curry u)).uncurry = F.law.eval (u+w) - F.law.eval u := by
    change ((clip F.γ).eval _ (Ground.curry (u+w))).uncurry - ((clip F.γ).eval _ _).uncurry = _
    rw [dummy.mute_eval, dummy.mute_eval, uncurry_curry, uncurry_curry]

  exact
    ⟨fun h => let ⟨t,g⟩ := (Hem.iff hw).mp h.hem
              ⟨g, tiled_curry.mpr t, (agree c f e).mpr h.eqn⟩,
     fun h => ⟨(Hem.iff hw).mpr ⟨tiled_curry.mp h.per, h.fits⟩, (agree c f e).mp h.solves⟩⟩

lemma linear_iff (hw : ContDiff ℝ 2 w) :
    F.Linear c u f w ↔ Reactor.Lin F.γ (F.cell c u) (Ground.curry f) (Ground.curry w) := by
  have e : ((clip F.γ).deval (mute F.scene) (Ground.curry u) (Ground.curry w)).uncurry = F.law.lin u w := by
    funext x
    rw [dummy.mute_deval, uncurry_curry, uncurry_curry]
    rw [uncurry_curry]
    exact hw.contDiffAt
  have e' := Hem.iff (c := c) (hw.of_le (by decide))
  exact
    ⟨fun h => let ⟨t,g⟩ := e'.mp h.hem
              ⟨g, tiled_curry.mpr t, (agree c f e).mpr h.eqn⟩,
     fun h => ⟨e'.mpr ⟨tiled_curry.mp h.per, h.fits⟩, (agree c f e).mp h.solves⟩⟩

end

/-! ## Access to the high solver -/

set_option synthInstance.maxSize 1024 in -- large Sheet
public lemma sheet_self (k : ℕ) (s : Scene) :
    s.sheet - s.sheet ≺₀g[Score k] 1 := by
  have v : (Score k).Valid :=
    .prod (Gauge.pi_valid fun _ => Iso_valid)
      (.prod Iso_valid (.prod (Gauge.pi_valid fun _ => Gauge.ofNorm_valid)
        (Gauge.pi_valid fun _ => Gauge.pi_valid fun _ => Gauge.ofNorm_valid)))
  exact v.evValid.zero.congr (.of_forall (sub_self _).symm)

variable {F : Furnace} {k : ℕ} {c : Hy Shop} {t f w : Hy Field4}

structure Temper (F : Furnace) (k : ℕ) (c : Hy Shop) (t : Hy Field4) : Prop where
  hot : F.Hot
  lower : F.n ≤ k
  upper : k ≤ F.top
  bend : Reactor.Bend F.P F.web c
  tiled : Ev (Tiled t)
  gap : High k pulse.σ (t - F.a)

namespace Temper

variable (h : Temper F k c t)
include h

lemma work : Reactor.Working F.γ F.P (F.cell F.web F.a) k :=
  h.hot.working k h.lower h.upper

lemma high : High k 1 t :=
  (h.hot.high.of_le h.upper).of_gap (h.gap.mono σ_small.bound)

lemma calm : Reactor.Calm F.P (F.cell F.web F.a) k (F.cell c t) :=
  ⟨h.bend, .of_forall h.work.hub.shape, .of_forall ⟨rfl,rfl,rfl,rfl⟩,
    h.tiled.mono tiled_curry.mpr, sheet_self .., h.gap.iso_tiny σ_small⟩

lemma lit (g : F.Sleeve c t) :
    Reactor.Lit F.γ F.P (F.cell F.web F.a) k (F.cell c t) := by
  refine ⟨h.calm, (g.good.and g.past).mono fun ⟨hg,hp⟩ => ⟨hg,hp,?_⟩⟩
  change Reactor.Quiet c (mute F.scene)
  rw [Reactor.Quiet, mute.senders]
  exact fun _ h => h.elim

lemma of_le {m : ℕ} (lo : F.n ≤ m) (hi : m ≤ k) :
    Temper F m c t :=
  ⟨h.hot, lo, hi.trans h.upper, h.bend, h.tiled, h.gap.of_le hi⟩

lemma add (ht : Ev (Tiled w)) (hg : High k pulse.σ w) :
    Temper F k c (t+w) :=
  ⟨h.hot,h.lower,h.upper,h.bend,
    (h.tiled.and ht).mono fun ⟨h,g⟩ i => (h i).add (g i),
    (h.gap.add hg).congr (.of_forall (add_sub_right_comm ..))⟩

end Temper

/-! ### Outflow unchanged under exterior corrections -/

lemma Sleeve.add (g : F.Sleeve c t) (hw : Ev (Hem c w)) (hc : Ev (Continuous w)) :
    F.Sleeve c (t+w) := by
  refine ⟨g.bend,g.good,g.periodic,g.isOpen,?_⟩
  filter_upwards [g.past,hw,hc] with _ hp hw hc
  refine ⟨hp.isClosed, fun x hx h0 v hv he => hp.step _ hx h0 v hv ?_⟩
  have hz : EqOn (fun y => w (tx (x 0) y)) 0 (c.inner (x 0)) :=
    fun _ hy => hw.zero (by simpa [inner])
  have := hz.closure (hc.comp ((txCLE 3).continuous.comp
    (continuous_const.prodMk continuous_id))) continuous_const hx
  have hw : w x = 0 := by simpa using this
  simp only [Reactor.optic, uncurry_curry, Pi.add_apply, hw, add_zero] at he ⊢
  exact he

/-! ## The point solver and its differential -/

section
variable (F : Furnace) (c : Shop)

def fix (t f : Field4) : Field4 :=
  (Reactor.solve F.γ F.top (F.cell c t) (Ground.curry f)).uncurry

/-- A right inverse at the *corrected field*. -/
def repair (u : Field4) : Field4 →ₗ[ℝ] Field4 :=
  { toFun := fun f => (Reactor.inverse F.γ (F.n+300) (F.cell c u) (Ground.curry f)).uncurry
    map_add' := by
      intro f g
      rw [show Ground.curry (f+g) = Ground.curry f + Ground.curry g from rfl, map_add]; rfl
    map_smul' := by
      intro a f
      rw [show Ground.curry (a • f) = a • Ground.curry f from rfl, map_smul]; rfl }

def dforce (t w : Field4) : Field4 × Field4 →ₗ[ℝ] Field4 :=
  LinearMap.snd .. -
    (F.law.lin (t+w) - F.law.lin t) ∘ₗ LinearMap.fst ..

def dfix (t w : Field4) : Field4 × Field4 →ₗ[ℝ] Field4 :=
  F.repair c (t+w) ∘ₗ F.dforce t w

end

structure Root (F : Furnace) (c : Hy Shop) (t f w : Hy Field4) : Prop where
  temp : Temper F F.top c t
  sleeve : F.Sleeve c t
  result : Ev (F.Adjust c t f w)
  time : Ev (Function.Periodic t (tx F.P 0))
  periodic : Ev (Function.Periodic w (tx F.P 0))
  mist : Mist (F.n+390) 1 w

variable [Reactor.API]

/-- Apply the reactor once. -/
lemma root (h : Temper F F.top c t) (g : F.Sleeve c t)
    (pt : Ev (Function.Periodic t (tx F.P 0)))
    (pf : Ev (Function.Periodic f (tx F.P 0)))
    (ht : Ev (Tiled f)) (hz : Ev (EqOn f 0 (inner c))) (hf : Mist F.top 1 f) :
    Root F c t f (F.fix c t f) ∧ (Ev (f = 0) → Ev (F.fix c t f = 0)) := by
  have H := Reactor.API.solves h.work (h.lit g) (f := Ground.curry f)
    ⟨(ht.and hz).mono fun ⟨t,z⟩ => force _ _ _ _ t z, hf.one.iso_tiny σ_small⟩
  have mist : Mist (F.n+390) 1 (F.fix c t f) := by
    obtain ⟨r,hr,hf⟩ := hf
    exact ⟨r,hr,High.of_iso (H.bound _ hf.iso) (by unfold top; omega)⟩
  refine ⟨⟨h,g,?_,pt,?_,mist⟩, fun hf0 => ?_⟩
  · filter_upwards [H.corr,mist.one.c1 (by omega)] with _ hw hc
    apply (adjust_iff _ _ _ _ _ hc).mpr
    rw [fix, curry_uncurry]
    exact hw
  · filter_upwards [H.period,g.periodic,pt,pf] with _ hp hg pt pf
    exact periodic_uncurry.mpr (hp
      ⟨hg,h.work.hub.period.scene,periodic_curry.mpr pt⟩ (periodic_curry.mpr pf))
  · have zero : Ev (Reactor.Corr F.γ (F.cell c t) (Ground.curry f) (Ground.curry 0)) := by
      filter_upwards [hf0] with _ hf0
      apply (adjust_iff F c t f 0 contDiff_const).mp
      exact ⟨Hem.nil, by simp [hf0, EqOn]⟩
    exact (H.unique _ zero Iso_valid.evValid.zero).mono fun e => by rw [fix, e, uncurry_curry]

/-- Invert at the corrected field. -/
lemma repaired (h : Temper F (F.n+300) c t) (g : F.Sleeve c t)
    (ht : Ev (Tiled f)) (hz : Ev (EqOn f 0 (inner c)))
    {b : Hy ℝ} (hf : Mist (F.n+300) b f) :
    Ev (F.Linear c t f (F.repair c t f)) ∧ Mist (F.n+190) b (F.repair c t f) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨hl,he⟩ := Reactor.API.inverts h.work (h.lit g) (by
    exact (ht.and hz).mono fun ⟨t,z⟩ => force _ _ _ _ t z) hf.iso
  have m : Mist (F.n+190) b (F.repair c t f) :=
    ⟨r,hr,High.of_iso he (by omega)⟩
  refine ⟨?_,m⟩
  filter_upwards [hl,m.finite.c2 (by omega)] with _ h hc
  apply (linear_iff _ _ _ _ _ hc).mpr
  convert h using 1
  exact curry_uncurry _

lemma repair_unique (h : Temper F (F.n+300) c t) (g : F.Sleeve c t)
    (hl : Ev (F.Linear c t f w))
    {b : Hy ℝ} (hw : High (F.n+190) b w) :
    Ev (F.repair c t f = w) := by
  have e := Reactor.API.inverse_unique h.work (h.lit g) (w := Ground.curry w) (f := Ground.curry f)
    (by filter_upwards [hl,hw.c2 (by omega)] with _ hl hc using (linear_iff _ _ _ _ _ hc).mp hl)
    ((hw.of_le (by omega : F.n+300-500 ≤ F.n+190)).iso.mem)
  exact e.mono fun e => (congrArg uncurry e).trans (uncurry_curry _)

/-- The differentiated law itself. Solving this amounts to the linear
repair equation. -/
structure Response (F : Furnace) (c : Shop) (t w dt df dw : Field4) : Prop where
  hem : Hem c dw
  eqn : EqOn (F.law.lin (t+w) (dt+dw) - F.law.lin t dt) df (sp ⁻¹' c.out)

section
omit [Reactor.API]

lemma response_iff {c : Shop} {t w dt df dw : Field4} :
    F.Response c t w dt df dw ↔ F.Linear c (t+w) (F.dforce t w (dt,df)) dw := by
  have e (x) :
      (F.law.lin (t+w) (dt+dw) - F.law.lin t dt) x = df x ↔
      F.law.lin (t+w) dw x = (F.dforce t w (dt,df)) x := by
    rw [map_add, add_comm, add_sub_assoc, Pi.add_apply]
    exact eq_sub_iff_add_eq.symm
  exact ⟨fun h => ⟨h.hem,fun x hx => (e x).mp (h.eqn hx)⟩, fun h =>
    ⟨h.hem,fun x hx => (e x).mpr (h.eqn hx)⟩⟩

lemma Response.looped {c : Shop} {t w dt df dw : Field4}
    (h : F.Response c t w dt df dw) (hf : F.Hot)
    (ht : Function.Periodic t (tx F.P 0)) (hw : Function.Periodic w (tx F.P 0))
    (hp : c.Periodic F.P) (hc : ContDiff ℝ 1 dw) :
    F.Response c t w (loop F.P dt) (loop F.P df) (loop F.P dw) := by
  refine ⟨h.hem.looped hc hp, fun x hx => ?_⟩
  have he := h.eqn (show x + tx F.P 0 ∈ _ from by
    change sp x + sp (tx _ _) ∈ c.out; rw [sp_tx, add_zero]; exact hx)
  rw [Pi.sub_apply, Rule.lin_shift _ hf.nice.time (ht.add hw),
    Rule.lin_shift _ hf.nice.time ht] at he
  exact he

end

variable {dt df dw : Hy Field4}

structure Sprig (F : Furnace) (c : Hy Shop) (t w dt df dw : Hy Field4) (b : Hy ℝ) : Prop where
  result : Ev (F.Response c t w dt df dw)
  mist : Mist (F.n+190) b dw

namespace Root

variable (h : Root F c t f w)
include h

omit [Reactor.API] in
lemma hem : Ev (Hem c w) := h.result.mono Adjust.hem

omit [Reactor.API] in
lemma warm : Temper F (F.n+390) c (t+w) :=
  (h.temp.of_le (by omega) (by unfold top; omega)).add
    (h.hem.mono Hem.tiled) h.mist.one

omit [Reactor.API] in
lemma sleeve' : F.Sleeve c (t+w) :=
  h.sleeve.add h.hem (h.mist.one.cd.mono ContDiff.continuous)

lemma sprig {b : Hy ℝ}
    (ht : Ev (Tiled dt)) (hf : Ev (Tiled df)) (hz : Ev (EqOn df 0 (inner c)))
    (hdt : High F.top b dt) (hdf : Mist F.top b df) :
    Sprig F c t w dt df (F.dfix c t w (dt,df)) b := by
  suffices Ev (F.Linear c (t+w) (F.dforce t w (dt,df)) (F.dfix c t w (dt,df))) ∧
      Mist (F.n+190) b (F.dfix c t w (dt,df)) from
    ⟨this.1.mono response_iff.mpr,this.2⟩
  have hn := h.temp.hot.nice
  apply repaired (h.warm.of_le (by omega) (by omega)) h.sleeve'
  · filter_upwards [h.temp.tiled,h.warm.tiled,ht,hf] with _ t tw dt df i
    exact (df i).sub ((F.law.lin_period (hn.tiled i) (tw i) (dt i)).sub
      (F.law.lin_period (hn.tiled i) (t i) (dt i)))
  · filter_upwards [hz,h.sleeve.isOpen,h.hem] with _ hz ho hw x hx
    change df x - (F.law.lin (t+w) dt x - F.law.lin t dt x) = _
    have e : t+w =ᶠ[𝓝 x] t :=
      (ho.eventually_mem hx).mono fun _ hx => by rw [Pi.add_apply, hw.zero hx]; exact add_zero _
    rw [hz hx, F.law.lin_congr e .rfl, sub_self, sub_zero]
  · apply (hdf.of_le (show F.n+300 ≤ F.top from by unfold top; omega)).sub
    obtain ⟨r,hr,hw⟩ := h.mist
    simp only [one_mul] at hw
    have small : High (F.n+300+2) r ((t+w)-t) := by
      simp only [add_sub_cancel_left]
      exact hw.of_le (by omega)
    refine ⟨r,hr,fun x => ?_⟩
    have hj := (hn.of_le (show F.n+300 ≤ F.top from by unfold top; omega)).dlin_jet
      (h.warm.high.of_le (by omega) x) (h.temp.high.of_le (by unfold top; omega) x)
      (small x) (hdt.of_le (by unfold top; omega) x)
    simpa only [mul_comm] using! hj

lemma twist {b : Hy ℝ} {dt' df' : Hy Field4}
    (g : Sprig F c t w dt df dw b)
    (ht : Ev (loop F.P dt = dt')) (hf : Ev (loop F.P df = df')) :
    Ev (loop F.P dw = F.dfix c t w (dt',df')) := by
  have hl : Ev (F.Linear c (t+w) (F.dforce t w (dt',df')) (loop F.P dw)) := by
    filter_upwards [g.result,h.time,h.periodic,h.sleeve.periodic,ht,hf,
      g.mist.finite.c1 (by omega)] with _ h' pt pw pc ht hf hc
    rw [← response_iff, ← ht, ← hf]
    exact h'.looped h.temp.hot pt pw pc hc
  exact (repair_unique (h.warm.of_le (by omega) (by omega)) h.sleeve' hl
    (g.mist.finite.echo_shift _)).mono Eq.symm

end Root

/-! ## Quadratic comparison -/

lemma control (h : Temper F (F.n+110) c t) {r : Hy ℝ}
    (hw : Ev (F.Adjust c t f w)) (ht : Ev (Tiled f))
    (hf : High (F.n+110) r f) (hm : High (F.n+110) pulse.σ w) :
    High F.n r w := by
  have e := Reactor.API.control h.work h.calm
    (by
      filter_upwards [hw,hm.c1 (by omega)] with _ hw hc
      exact (adjust_iff _ _ _ _ _ hc).mp hw)
    (hm.iso_tiny σ_small) (ht.mono tiled_curry.mpr) hf.iso
  simpa only [uncurry_curry] using High.of_iso e (by omega : F.n < F.n+110-100)

section
omit [Reactor.API]

def error (F : Furnace) (s : ℝ) (t t' dt : Field4) :=
  F.law.eval t' - F.law.eval t - s • F.law.lin t dt

lemma tiled_error (h : F.Hot) {t t' dt : Field4} {s : ℝ}
    (ht : Tiled t) (ht' : Tiled t') (hd : Tiled dt) :
    Tiled (F.error s t t' dt) :=
  fun i =>
    let p := h.nice.tiled i
    ((F.law.eval_period p (ht' i)).sub (F.law.eval_period p (ht i))).sub
      fun x => congrArg (s • ·) (F.law.lin_period p (ht i) (hd i) x)

lemma high_error (h : F.Hot) {t' : Hy Field4} {d : Spacing .base}
    (hf : ∀ x : Hy (V 4), Fit d (F.n+110+2) t t' dt x) :
    High (F.n+110) d.r (F.error d.t t t' dt) :=
  fun x => ((h.nice.of_le (by unfold top; omega)).fit (hf x)).err

lemma compare (s : ℝ) {c c' : Shop} {t f w t' f' w' dt df dw : Field4}
    (h : F.Adjust c t f w) (h' : F.Adjust c' t' f' w')
    (g : F.Response c t w dt df dw)
    (e : c'.erase = c.erase) :
    F.Adjust (meet c c') (t'+(w+s • dw))
      (F.error s t t' dt + (f'-f-s • df) - F.error s (t+w) (t'+(w+s • dw)) (dt+dw))
      (w' - (w+s • dw)) := by
  refine ⟨(h'.hem.right e).sub ((h.hem.add (g.hem.smul s)).left _), fun x hx => ?_⟩
  rw [add_assoc t' (w + s • dw), add_sub_cancel]
  have hx' : sp x ∈ c'.out := (congrArg Shop.out e).symm ▸ (show sp x ∈ c.erase.out from hx)
  simp only [error, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ← h.eqn hx, ← h'.eqn hx',
    ← g.eqn hx, smul_sub]
  abel

end

/-- Transfer quadratic spacing through the solve. -/
lemma spacing {c' : Hy Shop} {t' f' w' : Hy Field4} {d : Spacing .base}
    (h : Root F c t f w)
    (h' : Root F c' t' f' w')
    (g : Sprig F c t w dt df dw d.v)
    (hf : Ev (Tiled f)) (hf' : Ev (Tiled f'))
    (hdt : Ev (Tiled dt)) (hdf : Ev (Tiled df))
    (ht : ∀ x : Hy (V 4), Fit d F.top t t' dt x)
    (he : ∀ x : Hy (V 4), Fit d F.top f f' df x) :
    High F.n d.r (w' - w - d.t • dw) := by
  have sm : High (F.n+190) pulse.σ (w + d.t • dw) := by
    refine (h.mist.one.of_le (by omega)).add ((g.mist.high.smul d.t).mono ?_)
    simp only [← mul_assoc]
    have := Budget.bound_base.mp (d.vel.trans d.small)
    simpa only [one_mul] using this.mul (.refl pulse.σ)
  have tiled : Ev (Tiled (w + d.t • dw)) := by
    filter_upwards [h.hem,g.result] with _ hw hd using (hw.add (hd.hem.smul d.t)).tiled
  have hh : Temper F (F.n+110) (meet c c') (t'+(w+d.t • dw)) :=
    { (h'.temp.of_le (by omega) (by unfold top; omega)).add tiled (sm.of_le (by omega)) with
      bend := bend_meet h.temp.bend h'.temp.bend }
  simp only [sub_sub]
  refine control (f :=
    F.error d.t t t' dt + (f'-f-d.t • df) - F.error d.t (t+w) (t'+(w+d.t • dw)) (dt+dw)) hh
    ?_ ?_ ?_ ((h'.mist.one.of_le (by omega)).sub (sm.of_le (by omega)))
  · filter_upwards [h.result,h'.result,g.result,h.temp.bend.erase,h'.temp.bend.erase]
      with _ h h' g e e' using compare d.t h h' g (e'.trans e.symm)
  · filter_upwards [hf,hf',hdt,hdf,h.temp.tiled,h'.temp.tiled,h.warm.tiled,
      hh.tiled,g.result] with _ hf hf' hd hdf ht ht' hb hc g i
    exact ((tiled_error hh.hot ht ht' hd i).add (((hf' i).sub (hf i)).sub
      (fun x => congrArg (d.t • ·) (hdf i x)))).sub
      (tiled_error hh.hot hb hc (fun i => (hd i).add (g.hem.tiled i)) i)
  · have hi : F.n+110+2 ≤ F.top := by unfold top; omega
    exact ((high_error hh.hot (fun x => (ht x).of_le hi)).add
      (fun x => ((he x).of_le (by omega)).err)).sub (high_error hh.hot fun x =>
        ((ht x).of_le hi).add (.drift (h.mist.finite.of_le (by omega) x)
          (g.mist.finite.of_le (by omega) x)))

/-! ## Apply point and spacing results to laser arcs -/

variable [Keys] {e : Cal.Env}

/-- Correction path and its velocity channel. -/
def light (F : Furnace) (c : Hy (Cue e → Shop)) (t f : Arc e Field4) : Arc e Field4 where
  fn p := F.fix (c p) (t.fn p) (f.fn p)
  vel p v := F.dfix (c p) (t.fn p) (F.fix (c p) (t.fn p) (f.fn p)) (t.vel p v, f.vel p v)
  nil p z i := Cx.map (F.dfix (c p) (t.fn p) (F.fix (c p) (t.fn p) (f.fn p)))
    (LinearMap.prod (t.nil p z i) (f.nil p z i))

variable {c : Hy (Cue e → Shop)} {t f : Arc e Field4} {p : Hy (Cue e)}

omit [Reactor.API] in
lemma read_light (r : Touch e) [UIdx] :
    r.read (F.light c t f) p =
      F.dfix (c p) (t.fn p) ((F.light c t f).fn p) (r.read t p, r.read f p) := by
  cases r <;> rfl

structure Engine (F : Furnace) (c : Hy (Cue e → Shop)) (t f : Arc e Field4) : Prop where
  hot : F.Hot
  load : F.Load c t f
  sleeve (p : Hy (Cue e)) : Disk p → F.Sleeve (c p) (t.fn p)

namespace Engine

variable (h : F.Engine c t f)
include h

lemma fn (hp : Disk p) :
    Root F (c p) (t.fn p) (f.fn p) ((F.light c t f).fn p) ∧
    (Ev (f.fn p = 0) → Ev ((F.light c t f).fn p = 0)) :=
  let a := h.load.charge p hp
  let b := h.sleeve p hp
  root ⟨h.hot, Nat.le_add_right .., le_rfl, b.bend, a.field.tiled, a.gap⟩ b
    a.field.time a.force.time a.force.tiled a.tiny.zero a.tiny.small

lemma var (hp : Disk p) {r : Touch e} (hr : r.Allowed) :
    Sprig F (c p) (t.fn p) ((F.light c t f).fn p)
      (r.read t p) (r.read f p) (r.read (F.light c t f) p) r.speed := by
  simp only [read_light]
  have a := h.load.charge p hp
  exact (h.fn hp).1.sprig (a.field.variation r hr) (a.force.variation r hr)
    (a.tiny.zero_var r hr) (a.var r hr) (a.tiny.small_var r hr)

lemma spark (hp : Disk p) : F.Spark (c p) t f (F.light c t f) p := by
  have a := h.load.charge p hp
  have b := (h.fn hp).1
  refine ⟨⟨b.hem.mono Hem.tiled, b.periodic, fun r hr =>
    (h.var hp hr).result.mono (fun g => g.hem.tiled), ?_⟩,
    ⟨b.mist.of_le (by omega), b.hem.mono Hem.zero,
      fun r hr => (h.var hp hr).mist.of_le (by omega),
      fun r hr => (h.var hp hr).result.mono fun g => g.hem.zero⟩,
    b.result.mono Adjust.eqn,
    fun r hr => (h.var hp hr).result.mono Response.eqn⟩
  intro r hr
  refine (b.twist (h.var hp hr) (dt' := r.after.read t p) (df' := r.after.read f p)
    ((a.field.twist r hr).mono fun g => funext g)
    ((a.force.twist r hr).mono fun g => funext g)).mono fun g x => ?_
  rw [read_light r.after]
  exact congrFun g x

lemma rides :
    Rides .base (Gauge.ofNorm.cube F.n univ) 6 (F.light c t f).fn (F.light c t f).vel where
  val _ hp := ((h.fn hp).1.mist.finite.of_le (by omega)).cube
  vel _ hp v := ((h.var hp (r := .vel v) trivial).mist.finite.of_le (by omega)).cube
  err p hp v s hs :=
    let d := Spacing.move .base s v (disc_step hp hs)
    let a := h.load.charge p hp
    (spacing (d := d) (h.fn hp).1 (h.fn hs).1 (h.var hp (r := .vel v) trivial)
      a.force.tiled (h.load.charge _ hs).force.tiled (a.field.variation _ trivial)
      (a.force.variation _ trivial) (h.load.spaced p hp d v (.refl _) hs)
      (h.load.spaced_force p hp d v (.refl _) hs)).cube

lemma fire : F.Fire c t f (F.light c t f) :=
  ⟨fun _ hp => h.spark hp,
    h.rides.jets (Gauge.ofNorm_valid.cube ..).evValid,
    (h.fn Disk.zero).2 h.load.origin⟩

end Engine

public theorem makeAPI : API :=
  ⟨fun hot load sleeve => ⟨_, Engine.fire ⟨hot, load, sleeve⟩⟩⟩

end Furnace

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Fill.Furnace.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
