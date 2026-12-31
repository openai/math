module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsModelCircleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Homogeneous model parameters

Solver interface for matching electric and magnetic charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open News Ultra

/-- Rest-frame parameters: boost, mass, electric and magnetic angular tensors,
signed magnetic aspect. -/
structure Notes where
  B : Mat 4 4
  m : ℝ
  T : V 3 → Mat 3 3
  S : V 3 → Mat 3 3
  k : V 3 → ℝ

def Notes.ω (s : Notes) (o : Rose) (n : V 3) (i j) :=
  Plane.orient (s.B⁻¹ *ᵥ o.U n) (s.B⁻¹ *ᵥ o.N n) (s.B⁻¹ *ᵥ o.e n i) (s.B⁻¹ *ᵥ o.e n j)

structure Notes.Valid (s : Notes) (o : Rose) (c : Charge) : Prop where
  lorentz : pull (eta 4) s.B = eta 4
  tt_T : Plane.TT ∞ s.T
  tt_S : Plane.TT ∞ s.S
  pure_T : ∀ n, rad n = 1 → dd (Plane.roll s.T) n = 0
  pure_S : ∀ n, rad n = 1 → dd (Plane.roll s.S) n = 0
  cd : ∀ n ∈ sky, ContDiffAt ℝ ∞ s.k n
  past : ∀ n ∈ sky, (s.B⁻¹ *ᵥ o.U n) 0 < 0
  electric : ∀ n ∈ sky,
    2 * s.m + dd s.T (-dir (sp (s.B⁻¹ *ᵥ o.U n))) / 2 =
    c.C n * rad (sp (s.B⁻¹ *ᵥ o.U n)) ^ 3
  magnetic : ∀ n ∈ sky,
    dd s.S (-dir (sp (s.B⁻¹ *ᵥ o.U n))) / 2 =
    s.k n * rad (sp (s.B⁻¹ *ᵥ o.U n)) ^ 3
  mag : ∀ n ∈ sky, ∀ i j, c.M n i j = -(s.k n) * s.ω o n i j
  div : ∀ n ∈ sky, ∀ i, divQ c.M n i = ∑ j, s.ω o n i j * da3 j s.k n

class NotesAPI : Prop where
  /-- Charge parameters for the homogeneous model, near the static reference
  in the electric aspect; normalized to star in the exactly static case. -/
  place {o : Rose} {m : ℝ} {c : Hy Charge} :
    o.Valid → 0 < m → Ev (Charge.Valid c) →
    (∀ n : Hy (V 3), Ev (n ∈ sky) →
      (Charge.C c n - 2 * m / rad (sp (o.U n)) ^ 3) ≺ 1) →
    ∃ s : Hy Notes, ‖Notes.B s - 1‖ ≺ 1 ∧
      Ev (0 < Notes.m s ∧ Notes.Valid s o c ∧
        (Charge.Static c o m → Notes.T s = 0 ∧ Notes.S s = 0 ∧ Notes.m s = m))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
