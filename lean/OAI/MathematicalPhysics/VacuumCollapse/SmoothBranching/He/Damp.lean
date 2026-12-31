module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.IrreducibleDef

/-!
# The detuning operator

Definitions for Hc8.1; uses the entire spatial torus and sandwiched interior cutoffs
rather than truncating kernels in displacement coordinates. In physical notation:

    Y f := (∂t + V ∂x) f
    S f := χ (a f − ∫ χ f)   (a = ∫ χ)
    D f := p χ H(S(Y f))

Here χ (pad) ≥0, V (vel) and p (pulse) ≥0 are fixed over the detuning regime.
H = Fourier highpass at frequency k. S eliminates spatial constants exactly.
`Damp.op` is the API for physical fields. k = 0 disables D; add D on the *left*
of equations with positive ∂t².
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro
open scoped ComplexConjugate ContDiff

@[ext] structure Damp where
  pulse : ℝ → ℝ
  pad : V 3 → ℝ
  vel : V 3 → V 3
  deriving Inhabited

instance : Zero Damp := ⟨⟨0, 0, 0⟩⟩

namespace Damp

variable {I : Type} (d : Damp)

structure Good (P : ℝ) : Prop where
  cp : ContDiff ℝ ∞ d.pulse
  cc : ContDiff ℝ ∞ d.pad
  cv : ContDiff ℝ ∞ d.vel
  pp : Function.Periodic d.pulse P
  pc : TPer d.pad
  pv : TPer d.vel
  np : 0 ≤ d.pulse
  nc : 0 ≤ d.pad

local notation "Lat" => Λ 3

def mass : ℝ := ∫ x, d.pad x ∂tvol

def m : Op Lat Lat := mulOp fun x => d.pad x

def s : Op Lat Lat := (d.mass : ℂ) • d.m - d.m ∘ₗ projOp {0} ∘ₗ d.m

def transport : Op Lat Lat :=
  ∑ i : Fin 3, mulOp (fun x => d.vel x i) ∘ₗ diffOp i

def hp (k : ℝ) (ξ : V 3) : ℝ :=
  Real.smoothTransition (brk ξ / k - 1)

def high (k : ℝ) : Op Lat Lat := diagOp fun l => hp k (freq l)

irreducible_def velocity (d : Damp) (k : ℝ) : Op Lat Lat := d.m ∘ₗ high k ∘ₗ d.s

irreducible_def displacement (d : Damp) (k : ℝ) : Op Lat Lat := d.velocity k ∘ₗ d.transport

def lift (T : Op Lat Lat) : FOp 3 I I :=
  LinearMap.pi fun p => LinearMap.proj p.1 ∘ₗ T ∘ₗ pr p.2

irreducible_def stepC (d : Damp) (k : ℝ) :
    ((V 3 → I → ℂ) × (V 3 → I → ℂ)) →ₗ[ℂ] (V 3 → I → ℂ) :=
  vsynth ∘ₗ ((lift (d.displacement k) ∘ₗ vanalyze).coprod (lift (d.velocity k) ∘ₗ vanalyze))

def step (d : Damp) (k : ℝ) :
    ((V 3 → I → ℝ) × (V 3 → I → ℝ)) →ₗ[ℝ] (V 3 → I → ℝ) :=
  let c := (Complex.ofRealLI.toLinearMap.compLeft I).compLeft (V 3)
  ((Complex.reLm.compLeft I).compLeft (V 3)) ∘ₗ
    (d.stepC k).restrictScalars ℝ ∘ₗ c.prodMap c

def op (d : Damp) (k : ℝ) (u : ℝ → V 3 → I → ℝ) : ℝ → V 3 → I → ℝ :=
  fun t => d.pulse t • d.step k (u t, fun x => deriv (fun s => u s x) t)

def opC (d : Damp) (k : ℝ) (u : ℝ → V 3 → I → ℂ) : ℝ → V 3 → I → ℂ :=
  fun t => d.pulse t • d.stepC k (u t, fun x => deriv (fun s => u s x) t)

lemma zero_good (P : ℝ) : Good 0 P where
  cp := contDiff_const
  cc := contDiff_const
  cv := contDiff_const
  pp _ := rfl
  pc _ _ := rfl
  pv _ _ := rfl
  np := le_rfl
  nc := le_rfl

@[simp] lemma zero_pulse : pulse 0 = 0 := rfl
@[simp] lemma zero_pad : pad 0 = 0 := rfl
@[simp] lemma zero_vel : vel 0 = 0 := rfl

lemma hp_off (ξ : V 3) : hp 0 ξ = 0 := by
  simp [hp, Real.smoothTransition.zero_of_nonpos]

lemma high_off : high 0 = 0 := by
  simp [high, hp_off, ← Pi.zero_def]

@[simp] lemma velocity_off : d.velocity 0 = 0 := by simp [velocity_def, high_off]

@[simp] lemma displacement_off : d.displacement 0 = 0 := by simp [displacement_def]

@[simp] lemma lift_zero : lift (I := I) 0 = 0 := by
  apply LinearMap.ext; intro; funext; simp [lift]

@[simp] lemma stepC_off : d.stepC (I := I) 0 = 0 := by
  apply LinearMap.ext; intro; simp [stepC_def]

@[simp] lemma step_off : d.step (I := I) 0 = 0 := by simp [step]

@[simp] lemma op_off (u : ℝ → V 3 → I → ℝ) : d.op 0 u = 0 :=
  funext fun _ => by simp [op]

@[simp] lemma opC_off (u : ℝ → V 3 → I → ℂ) : d.opC 0 u = 0 :=
  funext fun _ => by simp [opC]

@[simp] lemma zero_op (k : ℝ) (u : ℝ → V 3 → I → ℝ) : op 0 k u = 0 :=
  funext fun _ => by simp [op]

@[simp] lemma zero_opC (k : ℝ) (u : ℝ → V 3 → I → ℂ) : opC 0 k u = 0 :=
  funext fun _ => by simp [opC]

attribute [irreducible] step

end Damp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He
