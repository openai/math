module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutLedger

/-!
# Assembler theorem

Proof `reels` in `ReelAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Estimates on ribbon tape assemblies:
positional control, ledger of symbol bounds, availability of tape fields.
Also basic working-rate condition. -/
structure Reels [Epoch] : Prop where
  roll_ok {R : ℋ ℝ} : Ev (RI ≤ R ∧ R ≤ RSolver) → (roll R).Ok
  support {n : ℕ} {r : Reel n} {L : ℋ (X n → Loom)} {pc : ℋ (ℝ → X n)} :
    r.Valid → r.Center L pc → r.Support L
  ledger {n : ℕ} {r : Reel n} {L : ℋ (X n → Loom)} {pc : ℋ (ℝ → X n)} :
    r.Full → r.Center L pc → r.Ledger L pc
  select {n : ℕ} {r : Reel n} :
    r.Ready → ∃ Q : ℋ (Kit.Lens → X n → Ribbon.Fields), { r with Q }.Full

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
