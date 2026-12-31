module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Spool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs

/-!
# Mark coefficients of full passages

Data for the ideal polarization formulas (Ci, Co) and kernel expansions
(Ci2, Cn). The trial supplies the detuned geometry. We only index by the trial,
not separately year, so these recipes can already be used to prepare the tilt
settings during setup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Param Code

@[upar_def] def inkDepth : Hy ℕ := giant 1210

/-- Clean kernel coefficients on an integral, focused bridge. Input is
trial, passage, input cycle, and normalized reader. Output is the jet,
in derivative (not Taylor-coefficient) convention, at the mark. -/
class Ink where
  jet : Hy (Trial → Span → ℤ → Fld → Multiset Arg → Proc)

/-- Leading data. On the dark probe we use data of a joined pair of
passages, too. -/
class Paint where
  /-- Ideal transmission matrix. -/
  ideal : Hy (Trial → Span → Proc)
  /-- Variation of critical action, with input cycle and reader. -/
  act : Hy (Trial → Span → ℤ → Fld → ℝ)
  /-- Dark pair for a write gate: transverse derivative. -/
  pair : Hy (Trial → Gate → Proc)
  /-- Dark sensor (variation of action, transverse derivative), with
  cycle at the junction and reader. -/
  sensor : Hy (Trial → Gate → ℤ → Fld → ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
