module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Sheet

/-!
# Matrix-symbol operators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Reality symmetry (conjugation with frequency reversal) and echo periodicity. -/
def Reality (k : ℕ) (a : PDO.Symb 4 Staff) : Prop :=
  ∀ i j, DSS.realSym (PDO.entry a i j) ∧ DSS.echoSym k (PDO.entry a i j)

/-- Entrywise quantization (like `DSS.op`, but the symbol acts on components too). -/
def op (a : PDO.Symb 4 Staff) (f : Met) : Met :=
  fun x i j => ∑ p, DSS.op (PDO.entry a (i, j) p) (fun y => f y p.1 p.2) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
