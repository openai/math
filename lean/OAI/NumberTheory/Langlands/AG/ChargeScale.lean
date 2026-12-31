module

public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.WPerfAbsolute
public import OAI.NumberTheory.Langlands.AG.Homogeneous

/-!
# Frobenius Adams scaling on charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

class ChargeScale : Prop where
  part (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Z : Space k} {i : Z ⟶ X} {s : Set X.Pt} (hi : Carries i s)
    (x : WK s) (d : ℤ) :
    (charge i s (WK.frobPull p x)).part d = (p : ℚ)^d • (charge i s x).part d

end OAI.NumberTheory.Langlands.AG
