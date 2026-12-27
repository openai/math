module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaAccess

/-!
# Plot of scalar actions — API

The actions on unary beads respect support and are plotted for the full
family over all live axes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log P3.Vol P5.Lie
namespace Spec
variable (s : Spec) (C : Context)

theorem shows_formal (z) {τ} (h : τ = 1 ∨ τ = 2) :
    C.R.W.plotAQ.Shows (Budget.basic (0 : C.model.axes → ℝ))
      (fun x => C.R.paletteAQ.live (C.model.pool x)) (fun x => (s.on C x).formal z τ) := by
  simp only [formal_impl]; exact AlphaImpl.shows_formal s C z h

theorem shows_alpha (z) {τ} (h : τ = 1 ∨ τ = 2) :
    C.R.W.plotAQ.Shows (Budget.basic (0 : C.model.axes → ℝ))
      (fun x => C.R.paletteAQ.live (C.model.pool x)) (fun x => (s.on C x).alpha z τ) :=
  s.shows_formal C _ h

theorem shows_theta (φ) {τ} (h : τ = 1 ∨ τ = 2) :
    (archPlot C.R.W.arch).Shows (Budget.basic (0 : C.model.axes → ℝ))
      (fun x => C.R.paletteReal.live (C.model.pool x)) (fun x => (s.on C x).theta φ τ) := by
  induction φ using ArchSector.eval_induction with
  | eval x => exact (s.shows_alpha C x h).toReal.congr fun _ => (theta_eval ..).symm
  | add _ _ k l => exact (k.add l).congr fun _ => (theta_add ..).symm
  | smul r _ k => exact (k.rsmul r).congr fun _ => (theta_smul ..).symm

end Spec

variable {C : Context} (B : Bead C)

theorem formal_over (z) {τ} (h : τ = 1 ∨ τ = 2) :
    (B.formal z τ).over (C.R.paletteAQ.live B.support) :=
  (B.toSpec.shows_formal C z h).over B.x

theorem alpha_over (z) {τ} (h : τ = 1 ∨ τ = 2) :
    (B.alpha z τ).over (C.R.paletteAQ.live B.support) :=
  (B.toSpec.shows_alpha C z h).over B.x

theorem theta_over (φ) {τ} (h : τ = 1 ∨ τ = 2) :
    (B.theta φ τ).over (C.R.paletteReal.live B.support) :=
  (B.toSpec.shows_theta C φ h).over B.x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
