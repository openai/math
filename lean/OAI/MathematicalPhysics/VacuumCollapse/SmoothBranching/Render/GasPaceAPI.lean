module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Pacing near gas stations

Following the manuscript's method of stitching periodic solutions and
projecting the result. We also need a **rate** for the local error
for some applications, so in addition we allow pacing inside a
small tube near a single station; then, by decay/locality properties of
the stress source and smooth dependence of the projection on the
*fictitious residual*, the local error can be controlled linearly by
the step size.

Target: paced gas sequences from compact sets of period-one gas solutions.
This is a gas variant of SB's vacuum links with some changes to the interface.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

namespace GasPace

abbrev scale (α : ℝ) (m : ℕ) := seedC (gasMode α) m

structure Kit (α : ℝ) (m n : ℕ) (K : Set Seed) : Prop where
  cut : IsCut α
  high : coreLevel ≤ n
  room : n + loss 1 + 100 ≤ m
  compact : (scale α m).Compact K
  plot ⦃y⦄ : y ∈ K → Plot (gasMode α) 1 y
  gentle ⦃y⦄ : y ∈ K → Gentle (gasBudget m) y.1

structure Slow (α : ℝ) (m : ℕ) (K : Set Seed) (δ : ℝ) (f : ℤ → Seed) : Prop where
  mem (i : ℤ) : f i ∈ K
  step (i : ℤ) : scale α m (f (i + 1) - f i) δ

def Tube (α : ℝ) (m : ℕ) (ε : ℝ) (f : ℤ → Seed) : Prop :=
  ∀ i j : ℤ, scale α m (f i - f j) ε

structure Good (α : ℝ) (m n : ℕ) (K : Set Seed)
    (P : (ℤ → Seed) → Seed) (ε B : ℝ) : Prop where
  εpos : 0 < ε
  Bpos : 0 < B
  bound ⦃f⦄ : Slow α m K ε f → scale α n (P f) B
  exactSeed ⦃f⦄ : Slow α m K ε f → ExactSeed α (P f)
  gentle ⦃f⦄ : Slow α m K ε f → Gentle (gasBudget m) (P f).1
  period ⦃f⦄ : Slow α m K ε f → ∀ ⦃p : ℕ⦄, 0 < p →
    Function.Periodic f (p : ℤ) → Plot (gasMode α) p (P f)
  shift ⦃f⦄ : Slow α m K ε f → ∀ i : ℤ, P (fun j => f (j + i)) = scroll i (P f)
  const ⦃y⦄ : y ∈ K → P (fun _ => y) = y
  locallyLip ⦃f⦄ : Slow α m K ε f → ∃ r > 0, ∃ C > 0,
    ∀ ⦃g h : ℤ → Seed⦄ ⦃d : ℝ⦄, (∀ i, scale α m (g i - f i) r) →
      (∀ i, scale α m (h i - f i) r) → (∀ i, scale α m (g i - h i) d) →
      scale α n (P g - P h) (C * d)
  shadow (R : ℝ) : ∀ η > 0, ∃ δ ∈ Ioc (0 : ℝ) ε, ∀ ⦃f⦄, Slow α m K δ f →
    ∀ i : ℤ, ∀ x ∈ band (-R) R, cnorm n (recenter i (P f).1 - (f i).1) x ≤ η
  lip_tube ⦃f g⦄ : Slow α m K ε f → Slow α m K ε g → Tube α m ε f → Tube α m ε g →
    ∀ ⦃d⦄, (∀ i, scale α m (f i - g i) d) → scale α n (P f - P g) (B * d)
  shadow_tube ⦃δ⦄ : δ ≤ ε → ∀ ⦃f⦄, Slow α m K δ f → Tube α m ε f →
    ∀ i : ℤ, ∀ x ≠ 0, cnorm n (recenter i (P f).1 - (f i).1) x ≤ B * (1 + |ell x|) * δ

variable {α δ δ' : ℝ} {m : ℕ} {K : Set Seed} {f : ℤ → Seed}

theorem Slow.mono (h : Slow α m K δ f) (hle : δ ≤ δ') : Slow α m K δ' f :=
  ⟨h.mem, fun i => seedC_solid.valid.mono (h.step i) hle⟩

end GasPace

open GasPace

class GasPaceAPI : Prop where
  make {α : ℝ} {m n : ℕ} {K : Set Seed} (kit : Kit α m n K) :
    ∃ P ε B, Good α m n K P ε B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
