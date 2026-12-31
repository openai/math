module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiEntry
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Report
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Uniform profiles for period fitting

For Hc's tame solution operators, wave estimates in the shrinking chamber,
and adapters including the perturbative problems Hm. We package cube
regularity and auxiliary conditions on families of trial fields into
`Cloth`. `PulseBoard` adds periodicity and power estimates.
See also `TakeAPI`, `Report`, `Phi.Entry`.

`Cloth` requires a standard bound even at nontrivial budgets on:
* the settings;
* field values;
* first derivatives of fields at sensors.

This is useful for operating on compact subsets of smoothness (higher
field jets enter locally only polynomially). We don't require standard
bounds on all first derivatives.

Damping may vary; `Cloth` treats (at most) two frequencies at once,
with inverse-frequency control on the cube. The settings and time
scales can thus be treated separately from any frequency losses.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Stab
open SmoothBranching

open SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Set
open scoped SmoothBranching.FastInstances ENat

local notation "Field" => Ground (Ten ℝ)

variable {θ : Turf}

/-! ## Clipped versions -/

namespace Take

variable (τ : Take θ) (p : Props)

def cF : Field :=
  (Ha.clip p.γ).eval τ.scene τ.u + τ.damp.op τ.k τ.u

def clinF (feedback : Bool) (v : Field) : Field :=
  (if feedback then
    (Ha.clip p.γ).deval τ.scene τ.u v
  else
    fun t x => ((Ha.clip p.γ).lc τ.scene τ.u t x).resid (v.j2 t x)) +
  τ.damp.op τ.k v

end Take

/-! ## Operators

`push` is the reset wave operator `P`. The expressions with and without `canon`
agree on the chamber on regular fields. Similarly `echo` agrees on the chamber
with `push` minus `clinF` (with feedback). Definitions totalized on junk.
-/

def Phi.canon : Field →ₗ[ℝ] Field :=
  LinearMap.pi fun t => Ha.shopI.cut ∘ₗ LinearMap.proj t

namespace Take

variable (τ : Take θ) (p : Props)

def push : Field →ₗ[ℝ] Field :=
  (p.drum τ).reset (τ.mach p) Ha.shopI

def send : Field →ₗ[ℝ] Field :=
  Phi.canon ∘ₗ τ.push p

/-- The source `Q` for period fitting. -/
def message : Field :=
  Phi.canon (τ.push p τ.u - τ.cF p)

/-- The operator `J` for period fitting. -/
def echo : Field →ₗ[ℝ] Field :=
  Phi.canon ∘ₗ (τ.push p - (τ.real p).op)

end Take

/-! ## Profiles -/

structure Cloth (b : Budget) (B : Hy Box) (p : Hy Props) (k : ℕ)
    (τ : HC (Take θ)) : Prop where
  valid : θ.Valid
  dim : Ev (B.dim ≤ θ.B)
  level : θ.pct 89 ≤ k
  slow : Props.Slow b p
  period : ∃ P : ℝ, 1 ≤ P ∧ Ev (B.At (τ.P = P))
  damp : ∃ d : He.Damp, Ev (B.At (τ.damp = d))
  cut : ∃ c : ℝ, 0 < c ∧ Ev (B.At (τ.cut = c))
  two : Ev (∃ h j : ℝ, B.At (τ.k = h ∨ τ.k = j))
  freq : τ.k⁻¹ ≲g[b, Gauge.ofNorm.box B] 1
  shrink : Ev (B.At (τ.scene = τ.setup.shrink))
  keys : ∃ s : Ha.Setup, Ev (B.At (s.Keys τ.setup))
  studio : Ev (B.At (Ha.StudioI τ.scene τ.damp τ.k τ.u k τ.P))
  wires : τ.setup.wires ≲g[(Ha.Setup.iso k).box B] 1
  ready : Ev (B.At (Ha.Ready p.γ Ha.ki τ.u))
  smooth : Ev (B.At (τ.u.Class 2 univ))
  per : Ev (B.At (τ.u.Per univ))
  low : τ.u ≲g[b, (Phi.Low θ θ.xlo univ).box B] 1
  values (s : Hy (Finset ℕ)) (t : Hy ℝ) (x : Hy (V 3)) :
    Ev (s ⊆ B.axes) → ‖(vertex s τ).u t x‖ ≲ 1
  touch : ∃ R : Hy (Set (V 4)), Ev (B.At (τ.setup.sensors ⊆ R)) ∧
    ∀ (s : Hy (Finset ℕ)) (z : Hy (V 4)), Ev (s ⊆ B.axes) → Ev (z ∈ R) →
      ‖(vertex s τ).u.j1.uncurry z‖ ≲ 1

structure PulseBoard (b : Budget) (B : Hy Box) (p : Hy Props) (k : ℕ)
    (τ : HC (Take θ)) : Prop extends Cloth b B p k τ where
  periodic : Ev (B.At (Function.Periodic τ.u τ.P))
  report (s : Hy (Finset ℕ)) : Ev (s ⊆ B.axes) → Report b p (vertex s τ)

/-! ## Monotonicity -/

end Stab
end

section
namespace Ha
open SmoothBranching SmoothBranching.Ha

open scoped ENat Matrix.Norms.Elementwise SmoothBranching.FastInstances

variable {k m : ℕ∞}

private theorem Profile.weaken {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ground E} (h : Profile k f) (le : m ≤ k) : Profile m f :=
  { h with cd := h.cd.of_le (WithTop.coe_le_coe.mpr le) }

theorem StudioI.weaken {s : Scene} {d : He.Damp} {freq : ℝ} {u} {P : ℝ}
    (h : StudioI s d freq u k P) (le : m ≤ k) :
    StudioI s d freq u m P where
  __ := h
  setup := {
    h.setup with
    smooth := by
      obtain ⟨a, b, c, d', e, f, g⟩ := h.setup.smooth
      exact ⟨a.weaken le, fun i => (b i).weaken le, fun i => (c i).weaken le,
        fun i => (d' i).weaken le, fun i => (e i).weaken le, fun i => (f i).weaken le,
        fun i => (g i).weaken le⟩ }
  paint :=
    ⟨h.paint.dell.weaken le, h.paint.lam.weaken le, h.paint.recv.weaken le, h.paint.send.weaken le⟩

end Ha
end

namespace Stab
open SmoothBranching

open scoped ENat

theorem Take.Live.of_le [Cusp.Engine] {θ : Turf} {τ : Take θ} {k m : ℕ∞}
    (h : τ.Live k) (le : m ≤ k) :
    τ.Live m :=
  { h with studio := h.studio.weaken le }

end Stab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
