module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.BrightnessTen

/-!
# Gas renderer: brightness and stress

The normalized brightness and the associated stress-density term on the
cylinder (cf. V.C1.4–1.5; see `Render.Brightness` for conventions).
Data are given on the section `x₀ = 0`, in the same masked profile as
the unknown. We use a `C¹` solution class with scale-uniform bounds.

Here we fix the definitions, including the formal linearization used in
density tests; existence/uniqueness, regularity and estimates under
propagation hypotheses are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Normalized brightness equation with source. -/
structure SolWith (g : Tensor) (B : Launch) (F U : Light) : Prop where
  reg : (phaseGauge 2 1).mem U
  trace (y : V 3) : U (tx 0 y) = B y
  forced (x p) : x ≠ 0 → p ≠ 0 → transport (met g) U x p = F x p

abbrev Sol (g : Tensor) (B : Launch) (U : Light) : Prop :=
  SolWith g B 0 U

open Classical in
def solveWith (g : Tensor) (B : Launch) (F : Light) : Light :=
  if B = 0 ∧ F = 0 then 0 else epsilon (SolWith g B F)

/-- Brightness transported from the launch section. -/
def light (g : Tensor) (B : Launch) : Light :=
  solveWith g B 0

def stressOf (g : Tensor) (U : Light) : Tensor :=
  puncture fun x => stressTen (g x) (U x)

/-- Normalized gas stress (contravariant density, dual packing). -/
def stressField (g : Tensor) (B : Launch) : Tensor :=
  stressOf g (light g B)

/-- Interior forcing from varying the metric; `U` held fixed. -/
def dForceLight (g : Tensor) (U : Light) (h : Tensor) : Light :=
  puncture fun x => puncture fun p =>
    -deriv (fun t : ℝ => transport (met (g + t • h)) U x p) 0

def dLight (g : Tensor) (B : Launch) (h : Tensor) (b : Launch) : Light :=
  solveWith g b (dForceLight g (light g B) h)

def dKernelTen (G : Ten ℝ) (p : V 3) : Ten ℝ →L[ℝ] Ten ℝ :=
  fderiv ℝ (fun M => kernelTen M p) G

def dStressOf (g : Tensor) (U : Light) (h : Tensor) (v : Light) : Tensor :=
  puncture fun x => ∫ p, v x p • kernelTen (g x) p + U x p • dKernelTen (g x) p (h x)

def dStress (g : Tensor) (B : Launch) (h : Tensor) (b : Launch) : Tensor :=
  dStressOf g (light g B) h (dLight g B h b)

/-- On a seed the launch slot specifies a signed square root. -/
def stressSeed (d : Seed) : Tensor :=
  stressField d.1 (d.2 ^ 2)

def dStressSeed (d e : Seed) : Tensor :=
  dStress d.1 (d.2 ^ 2) e.1 ((2 : ℝ) • (d.2 * e.2))

variable {g : Tensor} {B : Launch} {F U : Light}

namespace SolWith

theorem phase (h : SolWith g B F U) : IsPhase 2 1 U := by
  obtain ⟨r, hr⟩ := h.reg
  exact hr.1

theorem eq (h : Sol g B U) (x p) :
    x ≠ 0 → p ≠ 0 → transport (met g) U x p = 0 := h.forced x p

end SolWith

theorem stressOf_apply (g : Tensor) (U : Light) {x : V 4} (hx : x ≠ 0) :
    stressOf g U x = stressTen (g x) (U x) := by
  simp [stressOf, puncture, hx]

theorem dStressOf_apply (g : Tensor) (U : Light) (h : Tensor) (v : Light)
    {x : V 4} (hx : x ≠ 0) :
    dStressOf g U h v x =
      ∫ p, v x p • kernelTen (g x) p + U x p • dKernelTen (g x) p (h x) := by
  simp [dStressOf, puncture, hx]

theorem stressField_apply (g : Tensor) (B : Launch) {x : V 4} (hx : x ≠ 0) :
    stressField g B x = stressTen (g x) (light g B x) :=
  stressOf_apply _ _ hx

theorem dStress_apply (g : Tensor) (B : Launch) (h : Tensor) (b : Launch)
    {x : V 4} (hx : x ≠ 0) :
    dStress g B h b x =
      ∫ p, dLight g B h b x p • kernelTen (g x) p +
        light g B x p • dKernelTen (g x) p (h x) :=
  dStressOf_apply _ _ _ _ hx

theorem dForceLight_apply (g : Tensor) (U : Light) (h : Tensor)
    {x : V 4} {p : V 3} (hx : x ≠ 0) (hp : p ≠ 0) :
    dForceLight g U h x p =
      -deriv (fun t : ℝ => transport (met (g + t • h)) U x p) 0 := by
  simp [dForceLight, puncture, hx, hp]

@[simp] theorem stressOf_at_zero (g : Tensor) (U : Light) :
    stressOf g U 0 = 0 := by simp [stressOf, puncture]

@[simp] theorem dStressOf_at_zero (g : Tensor) (U : Light) (h : Tensor) (v : Light) :
    dStressOf g U h v 0 = 0 := by simp [dStressOf, puncture]

@[simp] theorem stressField_at_zero (g : Tensor) (B : Launch) :
    stressField g B 0 = 0 := stressOf_at_zero ..

@[simp] theorem dStress_at_zero (g : Tensor) (B : Launch) (h : Tensor) (b : Launch) :
    dStress g B h b 0 = 0 := dStressOf_at_zero ..

@[simp] theorem stressSeed_at_zero (d : Seed) :
    stressSeed d 0 = 0 := stressField_at_zero ..

@[simp] theorem dStressSeed_at_zero (d e : Seed) :
    dStressSeed d e 0 = 0 := dStress_at_zero ..

/-! ## Vacuum convention -/

private theorem tr_zero (g : Tensor) (x : V 4) (p : V 3) :
    transport (met g) 0 x p = 0 := by
  simp [transport, show Function.uncurry (0 : Light) = 0 from rfl]

protected theorem SolWith.zero (g : Tensor) : SolWith g 0 0 0 where
  reg := ⟨0, phaseGauge_valid.zero⟩
  trace _ := rfl
  forced x p _ _ := tr_zero g x p

@[simp] theorem solveWith_zero (g : Tensor) : solveWith g 0 0 = 0 := by simp [solveWith]

@[simp] theorem light_zero (g : Tensor) : light g 0 = 0 := solveWith_zero g

theorem solveWith_spec (h : ∃ U, SolWith g B F U) :
    SolWith g B F (solveWith g B F) := by
  unfold solveWith
  split
  · next hz => obtain ⟨rfl, rfl⟩ := hz; exact .zero g
  · exact Classical.epsilon_spec h

@[simp] theorem stressOf_zero (g : Tensor) : stressOf g 0 = 0 := by
  funext x
  by_cases hx : x = 0
  · subst x; exact stressOf_at_zero ..
  · simp [stressOf_apply _ _ hx, stressTen]

@[simp] theorem stressField_zero (g : Tensor) : stressField g 0 = 0 := by
  simp [stressField]

@[simp] theorem dForceLight_zero (g h : Tensor) : dForceLight g 0 h = 0 := by
  funext x p
  by_cases hx : x = 0
  · simp [dForceLight, puncture, hx]
  by_cases hp : p = 0
  · simp [dForceLight, puncture, hx, hp]
  simp [dForceLight_apply _ _ _ hx hp, tr_zero]

@[simp] theorem dLight_zero (g h : Tensor) : dLight g 0 h 0 = 0 := by
  simp [dLight]

@[simp] theorem dStressOf_zero (g h : Tensor) : dStressOf g 0 h 0 = 0 := by
  funext x
  by_cases hx : x = 0
  · subst x; exact dStressOf_at_zero ..
  · simp [dStressOf_apply _ _ _ _ hx]

@[simp] theorem dStress_zero (g h : Tensor) : dStress g 0 h 0 = 0 := by
  simp [dStress]

@[simp] theorem stressSeed_zero (g : Tensor) : stressSeed (g, 0) = 0 := by
  simp [stressSeed]

@[simp] theorem dStressSeed_zero (g : Tensor) (e : Seed) : dStressSeed (g, 0) e = 0 := by
  simp [dStressSeed]

theorem dForceLight_zero_metric (g : Tensor) (U : Light) : dForceLight g U 0 = 0 := by
  funext x p
  by_cases hx : x = 0
  · simp [dForceLight, puncture, hx]
  by_cases hp : p = 0
  · simp [dForceLight, puncture, hx, hp]
  simp [dForceLight_apply _ _ _ hx hp]

theorem dLight_zero_metric (g : Tensor) (B b : Launch) :
    dLight g B 0 b = light g b := by
  rw [dLight, dForceLight_zero_metric, light]

theorem dStressOf_zero_metric (g : Tensor) (U v : Light) :
    dStressOf g U 0 v = stressOf g v := by
  simp [dStressOf, stressOf, stressTen]

theorem dStress_zero_metric (g : Tensor) (B b : Launch) :
    dStress g B 0 b = stressField g b := by
  rw [dStress, dLight_zero_metric, dStressOf_zero_metric, stressField]

attribute [irreducible] solveWith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
