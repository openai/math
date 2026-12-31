module

public import OAI.NumberTheory.Langlands.AG.Calibration
public import OAI.NumberTheory.Langlands.AG.BranchShell

/-!
# Calibration input for classifying shells
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space
variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

class EOShellAPI : Prop where
  calibratedOnFree (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X E : Space k} {G : GD X} {π : E ⟶ X} {P : G.Action π} {s}
    (shell : IsShell P s) :
    EO.CalibratedOnFree p P s

alias IsShell.calibratedOnFree := EOShellAPI.calibratedOnFree

end OAI.NumberTheory.Langlands.AG
