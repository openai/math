module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Physical perturbations

In the paired scattering argument we work with the metric and the **square root**
of the null brightness. This file fixes the local Cartesian equations and linearization.
All fields here real-valued, and *not* weighted on the cylinder.

We will use this to formulate a global single-mode solution on punctured spacetime;
the launch realization (returning to the density problem on the cylinder) is a
separate step. Another use is propagation of constraints even on a primary-side
interval, where we are neither solving a global problem nor assuming good regularity
through the horizon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar Render

/-- Unlike the unperturbed gas stress, perturbative Ricci sources need not be
trace-free. The conservation test uses trace reversal. -/
def traceRev (g T : Met) : Met :=
  fun x => T x - (((g x)⁻¹ * T x).trace / 2) • g x

def Conserved (g T : Met) (x : V 4) : Prop :=
  Coord.div g (traceRev g T) x = 0

/-- For both background fields and perturbations: metric and physical brightness
root. -/
abbrev Motion := V 4 → Mat 4 4 × (V 3 → ℝ)

namespace Motion

variable (m : Motion)

def g : Met := fun x => (m x).1

def B (x : V 4) := (m x).2

def tensor : Met := fun x => Gas.tensor (m.g x) ((m.B x) ^ 2)

def E : Met := Coord.ricci m.g - m.tensor

def L : V 4 → V 3 → ℝ := Gas.liouville m.g m.B

def dTensor (h : Motion) (x : V 4) : Mat 4 4 :=
  deriv (fun t : ℝ => tensor (m + t • h) x) 0

def dE (h : Motion) : Met :=
  fun x => deriv (fun t : ℝ => E (m + t • h) x) 0

def dL (h : Motion) (x : V 4) (p : V 3) : ℝ :=
  deriv (fun t : ℝ => L (m + t • h) x p) 0

/-- Used on open sets, hence pointwise conditions also hold nearby. -/
structure Reg (k : ℕ) (x : V 4) : Prop where
  metric : ContDiffAt ℝ k m.g x
  symm : (m.g x).IsSymm
  root : ∀ p, p ≠ 0 → ContDiffAt ℝ k (Function.uncurry m.B) (x, p)
  at_zero : m.B x 0 = 0
  homo : Gas.Homo (-2) (m.B x)

structure ExactAt (k : ℕ) (x : V 4) : Prop extends Reg m k x where
  sliced : Sliced (m.g x)
  E : m.E x = 0
  L : ∀ p, p ≠ 0 → m.L x p = 0

structure SolvesAt (k : ℕ) (h : Motion) (T : Met) (x : V 4) : Prop extends Reg h k x where
  E : m.dE h x = T x
  L : ∀ p, p ≠ 0 → m.dL h x p = 0

variable {m m' h h' : Motion} {x : V 4} {k j : ℕ} {T : Met}

theorem g_add : (m + m').g = m.g + m'.g := rfl

theorem B_add : (m + m').B = m.B + m'.B := rfl

theorem g_smul {a : ℝ} : (a • m).g = a • m.g := rfl

theorem B_smul {a : ℝ} : (a • m).B = a • m.B := rfl

theorem Reg.of_le (hm : m.Reg k x) (hj : j ≤ k) : m.Reg j x :=
  { hm with
    metric := hm.metric.of_le (Nat.cast_le.mpr hj)
    root := fun p hp => (hm.root p hp).of_le (Nat.cast_le.mpr hj) }

theorem Reg.zero (x : V 4) (k : ℕ) : Reg 0 k x where
  metric := contDiffAt_const
  symm := isSymm_zero
  root _ _ := contDiffAt_const
  at_zero := rfl
  homo := by intro _ _ _ _; exact (mul_zero _).symm

theorem Reg.add (hm : m.Reg k x) (hm' : m'.Reg k x) : Reg (m + m') k x where
  metric := hm.metric.add hm'.metric
  symm := hm.symm.add hm'.symm
  root p hp := (hm.root p hp).add (hm'.root p hp)
  at_zero := by simp only [B_add, Pi.add_apply, hm.at_zero, hm'.at_zero, add_zero]
  homo := by
    intro _ _ hc hp
    simp only [B_add, Pi.add_apply, hm.homo hc hp, hm'.homo hc hp, mul_add]

theorem Reg.smul (hm : m.Reg k x) (a : ℝ) : Reg (a • m) k x where
  metric := hm.metric.const_smul a
  symm := hm.symm.smul a
  root p hp := (hm.root p hp).const_smul a
  at_zero := by simp only [B_smul, Pi.smul_apply, hm.at_zero, smul_zero]
  homo := by
    intro _ _ hc hp
    rw [B_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, hm.homo hc hp]
    exact mul_left_comm ..

theorem ExactAt.of_le (hm : m.ExactAt k x) (hj : j ≤ k) : m.ExactAt j x :=
  { hm with toReg := hm.toReg.of_le hj }

theorem SolvesAt.of_le (hh : m.SolvesAt k h T x) (hj : j ≤ k) : m.SolvesAt j h T x :=
  { hh with toReg := hh.toReg.of_le hj }

/-! ## Locality -/

variable (hm : m =ᶠ[𝓝 x] m')
include hm

theorem g_congr : m.g =ᶠ[𝓝 x] m'.g := hm.fun_comp _

theorem B_congr : m.B =ᶠ[𝓝 x] m'.B := hm.fun_comp _

theorem uncurry_congr {p} : Function.uncurry m.B =ᶠ[𝓝 (x, p)] Function.uncurry m'.B :=
  (continuousAt_fst.eventually (B_congr hm)).mono fun _ he => congrFun he _

theorem tensor_congr : m.tensor x = m'.tensor x := by
  rw [tensor, tensor, (g_congr hm).eq_of_nhds, (B_congr hm).eq_of_nhds]

theorem E_congr : m.E x = m'.E x :=
  congrArg₂ (· - ·) (Coord.ricci_congr (g_congr hm)) (tensor_congr hm)

theorem L_congr : m.L x = m'.L x := by
  ext p
  have he : (fun y => ham (m.g y) p) =ᶠ[𝓝 x] fun y => ham (m'.g y) p :=
    (g_congr hm).fun_comp (fun g => ham g p)
  rw [L, L, Gas.liouville, Gas.liouville, force, force, (g_congr hm).eq_of_nhds,
    (uncurry_congr hm).fderiv_eq]
  unfold grad pd
  rw [he.fderiv_eq]

theorem dE_congr (hh : h =ᶠ[𝓝 x] h') : m.dE h x = m'.dE h' x := by
  simp_rw [dE, fun t : ℝ => E_congr (hm.add (hh.const_smul t))]

theorem dL_congr (hh : h =ᶠ[𝓝 x] h') : m.dL h x = m'.dL h' x := by
  ext p
  simp_rw [dL, fun t : ℝ => L_congr (hm.add (hh.const_smul t))]

theorem Reg.congr (hr : m.Reg k x) : m'.Reg k x where
  metric := hr.metric.congr_of_eventuallyEq (g_congr hm).symm
  symm := (g_congr hm).eq_of_nhds ▸ hr.symm
  root p hp := (hr.root p hp).congr_of_eventuallyEq (uncurry_congr hm).symm
  at_zero := (B_congr hm).eq_of_nhds ▸ hr.at_zero
  homo := (B_congr hm).eq_of_nhds ▸ hr.homo

theorem SolvesAt.congr (hr : m.SolvesAt k h T x) (hh : h =ᶠ[𝓝 x] h') :
    m'.SolvesAt k h' T x where
  toReg := hr.toReg.congr hh
  E := (dE_congr hm hh).symm.trans hr.E
  L := dL_congr hm hh ▸ hr.L

omit hm

@[simp] theorem dE_zero : m.dE 0 x = 0 := by simp [dE]

@[simp] theorem dL_zero (p) : m.dL 0 x p = 0 := by simp [dL]

theorem SolvesAt.zero (hT : T x = 0) : m.SolvesAt k 0 T x :=
  ⟨.zero _ _, dE_zero.trans hT.symm, fun p _ => dL_zero p⟩

end Motion

/-! ## Single-mode source and solution

Real pairs to represent complex modes; `ν` is the exponent at dilation (EF temporal
factor `exp (-ν * s)`), `m` angular polynomial degree cutoff for the source.
The motion is not required to be in an EF gauge here.
-/

open Cyl

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Exponential wave, tested along one dilation orbit. -/
def IsWave (ν : ℂ) (f : Fin 2 → V 4 → E) (x : V 4) : Prop :=
  ∀ t : ℝ, ∀ i, f i (Real.exp t • x) = cscale (Complex.exp (ν * t)) (fun j => f j x) i

variable {ν : ℂ} {f g : Fin 2 → V 4 → E} {x : V 4}

theorem isWave_real {a : ℝ} :
    IsWave a f x ↔ ∀ t : ℝ, ∀ i, f i (Real.exp t • x) = Real.exp (a * t) • f i x := by
  unfold IsWave
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, cscale_real, Pi.smul_apply]

theorem IsWave.add (hf : IsWave ν f x) (hg : IsWave ν g x) : IsWave ν (f + g) x := by
  intro t i
  rw [Pi.add_apply, Pi.add_apply, hf, hg, ← Pi.add_apply, ← map_add]; rfl

theorem IsWave.map (hf : IsWave ν f x) (L : E →ₗ[ℝ] F) :
    IsWave ν (fun i y => L (f i y)) x := by
  intro t i
  beta_reduce
  rw [hf, map_cscale]

theorem IsWave.congr (hf : IsWave ν f x)
    (h : ∀ (t : ℝ) i, f i (Real.exp t • x) = g i (Real.exp t • x)) : IsWave ν g x := by
  have h0 : (fun j => f j x) = fun j => g j x := by simpa using funext (h 0)
  intro t i
  rw [← h, hf, h0]

end

open Sphere

/-- Input for the paired scatter solver (plus vanishing on two central cones). -/
structure WaveSource (k m : ℕ) (ν : ℂ) (g : Met) (T : Fin 2 → Met) : Prop where
  cd : ∀ i x, x ≠ 0 → ContDiffAt ℝ k (T i) x
  symm : ∀ i x, x ≠ 0 → (T i x).IsSymm
  conserved : ∀ i x, x ≠ 0 → Conserved g (T i) x
  poly : ∀ i x, x ≠ 0 →
    APoly m (fun F : SO => pull (T i (SO.spin F *ᵥ x)) (SO.spin F))
  wave : ∀ x, x ≠ 0 → IsWave (ν - 2) T x

def Motion.Wave (ν : ℂ) (h : Fin 2 → Motion) (x : V 4) : Prop :=
  IsWave ν (fun i => (h i).g) x ∧ IsWave (ν - 1) (fun i => (h i).B) x

structure WaveSolution (k : ℕ) (ν : ℂ) (m : Motion)
    (T : Fin 2 → Met) (h : Fin 2 → Motion) : Prop where
  solves : ∀ i x, x ≠ 0 → m.SolvesAt k (h i) (T i) x
  wave : ∀ x, x ≠ 0 → Motion.Wave ν h x

variable {k m j : ℕ} {ν : ℂ} {g : Met} {u : Motion} {T : Fin 2 → Met}
  {h h' : Fin 2 → Motion} {x : V 4}

theorem WaveSource.of_le (hT : WaveSource k m ν g T) (hj : j ≤ k) : WaveSource j m ν g T :=
  { hT with cd := fun i x hx => (hT.cd i x hx).of_le (Nat.cast_le.mpr hj) }

theorem Motion.Wave.add (wh : Motion.Wave ν h x) (wh' : Motion.Wave ν h' x) :
    Motion.Wave ν (h + h') x :=
  ⟨wh.1.add wh'.1, wh.2.add wh'.2⟩

theorem Motion.Wave.congr (wh : Motion.Wave ν h x)
    (he : ∀ (t : ℝ) i, h i (Real.exp t • x) = h' i (Real.exp t • x)) : Motion.Wave ν h' x :=
  ⟨wh.1.congr (fun t i => congrArg Prod.fst (he t i)),
    wh.2.congr (fun t i => congrArg Prod.snd (he t i))⟩

theorem WaveSolution.of_le (hh : WaveSolution k ν u T h) (hj : j ≤ k) : WaveSolution j ν u T h :=
  ⟨fun i x hx => (hh.solves i x hx).of_le hj, hh.wave⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
