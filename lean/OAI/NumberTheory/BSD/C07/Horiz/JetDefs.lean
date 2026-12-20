module

public import OAI.NumberTheory.BSD.C07.Horiz.Space
public import OAI.NumberTheory.BSD.C07.Horiz.LogBall
public import OAI.NumberTheory.BSD.AG.Jet.MatDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Horiz
open Lit

/-- The first `powerNat (min r w) D` rows of the ordinary jet matrix at
degree `powerNat w D`. -/
def jet (E : Geo) (w : ℚ) (F : Amb) (P : Pt) (p : Nat.Primes) (r : ℝ) :
    (unarySpace w).Mat (unarySpace (min r w)) :=
  ⟨fun D => (AG.jetMat E (powerNat w D) F P p).submatrix
    (Fin.castLE (powerNat_mono (min_le_right r _) D)) id⟩

theorem jet_apply (E : Geo) (w : ℚ) (F : Amb) (P : Pt) (p : Nat.Primes) (r : ℝ) (D : ℕ+) :
    jet E w F P p r D = (AG.jetMat E (powerNat w D) F P p).submatrix
      (Fin.castLE (powerNat_mono (min_le_right r _) D)) id :=
  rfl

/-- Logarithmic archimedean budget allowance for the jet arrow when taking
rows up to real depth `r` at width `w` (assumes `0 ≤ r ≤ w`). -/
def jetAllowance (E : Geo) (w : ℚ) (P : Pt) (r : ℝ) : ℝ :=
  w * height E P + AG.jetCost E * logBall w r

def jetBudget (E : Geo) (w : ℚ) (P : Pt) (r : ℝ) : Budget ⊤ :=
  jetAllowance E w P (max (min r w) 0) • (.rat none)

end OAI.NumberTheory.BSD.Horiz
