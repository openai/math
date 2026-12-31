module

public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.Op.Leads
public import OAI.NumberTheory.Langlands.AG.KoszE

/-!
# Stamp section as leading operation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus
variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]

/-- Normalization through weight one of the charge of the Koszul class.
Only a nonequivariant assertion: the action and the linearization don't matter here. -/
class StampChargeAPI : Prop where
  leads {X : Space k} {G : GD X} (s : EStamp G) {u} (hu : IsClosed u) (h : s.supp ⊆ u) :
    Op.Leads (charge (incl u) u (WK.forget (WK.koszE s h))) 1 (eulerOn s.stamp.sec u)

end OAI.NumberTheory.Langlands.AG
