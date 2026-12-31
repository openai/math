module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.TapeImage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wire
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Cond
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear.ThermalLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take

open scoped Names

open_stabilization_methods

/-!
# Trial fields and solutions in the shrinking chamber

See Hc. We organize the trial/solution conditions around `Take` data.

* `Live`: may be relatively low regularity. Has aligned slots.
* `Basic`: also smooth settings and admissible tape (needn't be built-in).
* `On`: solution of the homogeneous reduced equation with feedback, regular
  with specified cusp matched through the crown. There may be detuning.
* `Tuned`: no detuning; with certificates for the renewal estimates.

Frame scale and spin origin (`norms`) are not prescribed in these conditions.
For example, with tape fixed we can think of solving for `norms` to realize a
desired value of `rates`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg
open scoped ENat SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

variable {θ : Turf} (τ : Take θ)

local notation "Field" => Ground (Ten ℝ)

/-! ## Slots, waves and renewal data -/

def tip : Cusp.Input θ :=
  (τ.rates, τ.setup.localS, τ.u, τ.slots)

def frame : ℝ → Frame.Slot θ.a := τ.tip.frame

def red : Bichar.Phase := Frame.seam τ.frame

def norms : Frame.Rates := (τ.frame 0).norms

def cusp [Cusp.Engine] : Field :=
  τ.tip.play τ.cut τ.P (fun _ => τ.tape)

def rem [Cusp.Engine] : Field := τ.u - τ.cusp

def F : Field :=
  τ.scene.F τ.u + τ.damp.op τ.k τ.u

def dF (v : Field) : Field :=
  τ.scene.dF τ.u v + τ.damp.op τ.k v

def dF0 (v : Field) : Field :=
  (fun t x => (τ.scene.lc τ.u t x).resid (v.j2 t x)) + τ.damp.op τ.k v

def linF (feedback : Bool) : Field → Field :=
  if feedback then τ.dF else τ.dF0

def tune (r : Gear.Rack) : r.nodes → ℝ :=
  fun n => r.detune τ.I n

open scoped Matrix.Norms.Elementwise in
def dtune (r : Gear.Rack) (v : Field) : r.nodes → ℝ :=
  fun n => deriv (fun t : ℝ => r.detune (τ.I + t • τ.dI v) n) 0

def Dry : Prop :=
  Gear.Dry τ.P Ha.ki τ.u (τ.scene.env τ.u)

def Warm [Gear.Climate] (r : Gear.Rack) : Prop :=
  Gear.Warm θ τ.P τ.rates.κ τ.red τ.I r

structure Mellow [Gear.Climate] (r : Gear.Rack) : Prop where
  off : τ.k = 0
  dry : τ.Dry
  warm : τ.Warm r

/-! ## Trials and plays -/

def Foot (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ τ.tip.footprint τ.cut t,
    rad x < 0.12 ∧ tx t x ∉ τ.setup.locus ∧
    (t ∉ tsupport τ.damp.pulse ∨ x ∉ tsupport τ.damp.pad)

variable [Cusp.Engine]

/-- Periodic trial with bare regularity. The index specifies smoothness of
the settings only. No tape conditions. -/
structure Live (k : ℕ∞) : Prop where
  valid : θ.Valid
  one : 1 ≤ τ.P
  studio : Ha.StudioI τ.scene τ.damp τ.k τ.u k τ.P
  shrink : τ.scene = τ.setup.shrink
  smooth : τ.u.Class (θ.xt / 10) univ
  per : τ.u.Per univ
  fits : Ha.shopI.FitsOn univ τ.u
  periodic : τ.tip.Periodic τ.P
  reg : τ.tip.Reg τ.cut univ
  slots : τ.tip.QClass (θ.xt / 20) univ
  law : τ.tip.Law univ
  damped : τ.tip.Damped τ.P
  foot : τ.Foot univ
  aligned : Frame.Aligned τ.P τ.I τ.rates τ.frame
  red : Frame.Red θ.a τ.P τ.I τ.red τ.rates

structure Basic : Prop extends τ.Live ⊤ where
  tape : ∃ R : ℝ, 0 < R ∧ Page.In R τ.tape

structure Playing (f : Field) : Prop extends τ.Basic where
  eqn (t : ℝ) : EqOn (τ.F t) (f t) Ha.ki
  sound : (Ground.Iso θ.sound univ).mem τ.u
  pitch : (Gauge.ofNorm.cube θ.pitch univ).mem τ.slots
  crown : (Ground.Wave θ.crown univ).mem τ.rem

abbrev On : Prop := τ.Playing 0

structure Golden : Prop extends τ.Playing 0 where
  iso : (Ground.Iso (θ.S - 100) univ).mem τ.u
  high : (Ground.Wave ((θ.S : ℝ) + 80000 * θ.B) univ).mem τ.rem

structure Tuned [Gear.Climate] (r : Gear.Rack) : Prop extends τ.Playing 0, τ.Mellow r

/-! ## Convergence at the solution level -/

abbrev Image (θ : Turf) := Field × (ℝ → Cusp.Slots θ) × Field

def image : Image θ := (τ.u, τ.slots, τ.rem)

def brightness (θ : Turf) : Gauge (Image θ) :=
  .prod (Ground.Iso (θ.S - 100) univ)
    (.prod (Gauge.ofNorm.cube θ.pitch univ) (Ground.Wave θ.crown univ))

omit [Cusp.Engine] in
theorem brightness_valid (θ : Turf) : (brightness θ).Valid :=
  Ground.Iso_valid.prod ((Gauge.ofNorm_valid.cube _ _).prod Ground.Wave_valid)

structure Near (σ : Hy (Take θ)) : Prop where
  period : Ev (σ.P = τ.P)
  damp : Ev (σ.damp = τ.damp)
  cut : Ev (σ.cut = τ.cut)
  setup : Ha.Setup.Approx (2 * θ.S) τ.setup σ.setup
  freq : σ.k⁻¹ - τ.k⁻¹ ≺₀ 1
  rates : ‖σ.rates - τ.rates‖ ≺₀ 1
  tape : ∃ R : ℝ, 0 < R ∧ σ.tape - τ.tape ≺₀g[Page.ink (Page.cost θ) R] 1
  image : σ.image - τ.image ≺₀g[brightness θ] 1

/-! ## Conveniences -/

variable {τ} {k : ℕ∞}

theorem Live.period (h : τ.Live k) : Function.Periodic τ.u τ.P :=
  h.periodic.u

theorem Live.period_slots (h : τ.Live k) : Function.Periodic τ.slots τ.P :=
  h.periodic.q

theorem Live.pos (h : τ.Live k) : 0 < τ.P := zero_lt_one.trans_le h.one

theorem Golden.on (h : τ.Golden) : τ.On := h.toPlaying

theorem Tuned.on [Gear.Climate] {r : Gear.Rack} (h : τ.Tuned r) : τ.On :=
  h.toPlaying

theorem On.zero (h : τ.On) (t : ℝ) {x : V 3} (hx : x ∈ Ha.ki) :
    τ.F t x = 0 :=
  h.eqn t hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
