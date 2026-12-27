module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Store
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.SymbolsProof

/-!
# Eisenstein symbols
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Polar

variable {D t : ℕ} [NeZero D] {X : QP ℚ} {b : Book D t (X.scene here)}

theorem symbols (A : Store) (hD : 4 ≤ D) (fam : Family X b) :
    HasSymbols b (A.ok X (t+1) ⊓ fam.minted) := by
  exact symbolsTheorem A hD fam

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
