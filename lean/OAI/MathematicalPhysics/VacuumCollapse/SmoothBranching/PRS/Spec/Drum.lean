module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.State
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunBand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Trial drums

For steering with probes it is essential to compute a response with
accurate cancellation. We integrate a smooth kernel on a collar about
each horizon and compare the full radial solution with the predictions
of this integral. In cutoff one one can drop the singular variables to
determine the kernel up to negligible errors; for general cutoff we
keep the singular variables and use an exact adjoint. This file records
the trial conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set
open scoped FastInstances FastInstances.Normed Tempo

abbrev Drum.Reg (m : ℕ) := Polar m × Data m × Packet (Gas m)

/-- Response kernel acting on external stress. -/
structure Drum (m : ℕ) where
  B : ℝ → Source m →L[ℂ] Drum.Reg m

namespace Drum

variable {m : ℕ} (d : Drum m)

/-- Regular metric jet (as observed for steering). -/
abbrev Strike (m : ℕ) := Polar m × Data m

def observe (z : State m) : Strike m := (z.1, z.2.1)

open ContinuousLinearMap (fst snd)

def strike : Reg m →L[ℂ] Strike m := (fst ..).prod ((fst ..).comp (snd ..))

/-- `(v', v, Z)` on the horizon. -/
def pitch : Strike m →L[ℂ] Data m :=
  ((fst ..).comp ((snd ..).comp (snd ..))).prod
    ((snd ..).comp ((fst ..).comp (fst ..)))

theorem strike_apply (z : Reg m) : strike z = (z.1, z.2.1) := rfl

theorem pitch_apply (z : Strike m) : pitch z = (z.2.2.1, z.1.1.2) := rfl

/-- Properties needed for steering. -/
structure Good (q : ℝ → ℝ) (c δ : ℝ) (n : ℕ) : Prop where
  regB : ∀ y ∈ Icc (c - δ) (c + δ), ContDiffAt ℝ n d.B y
  center (T : Source m) : pitch (strike (d.B c T)) = (-T.1.2.1, 0)
  jet (T : Source m) (hy : T.1.2.1 = 0) (ht : T.2.2 = 0) :
    ∃ h, HasDerivAt (fun y => pitch (strike (d.B y T))) (h, 0, (2 : ℝ) • T.1.2.2) c ∧
      (T.1.2.2 = 0 → h = (1 - deriv q c) • T.1.1)

/-- Trial on one side of the collar. No bound required on the forcing.
`c` is the horizon; `e` can be to either side. `u` is a predicted center
value when edge data are small. -/
structure Trial (c e : ℝ) (T : ℝ → Source m) (u : Reg m) (D : ℝ) : Prop where
  edge : ‖u + ∫ y in c..e, d.B y (T y)‖ ≤ D

variable {d} {c e D : ℝ} {T : ℝ → Source m} {u : Reg m}

theorem Trial.mono (h : d.Trial c e T u D) {D' : ℝ} (le : D ≤ D') :
    d.Trial c e T u D' :=
  ⟨h.edge.trans le⟩

theorem Trial.congr (h : d.Trial c e T u D) {V : ℝ → Source m} (eq : EqOn V T (uIcc c e)) :
    d.Trial c e V u D := by
  constructor
  rw [intervalIntegral.integral_congr (g := fun y => d.B y (T y))
    (fun _ hy => by rw [eq hy])]
  exact h.edge

theorem Trial.nonneg (h : d.Trial c e T u D) : 0 ≤ D :=
  (norm_nonneg _).trans h.edge

end Drum

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
