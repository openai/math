module

public import OAI.NumberTheory.Langlands.AG.ChowCharge
public import OAI.NumberTheory.Langlands.AG.GComparison
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Cap
public import OAI.NumberTheory.Langlands.AG.GPush

/-!
# Supported charge: Riemann–Roch compatibility
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k] [ChowModelAPI k]

/-- Supported charge: applying to the RR image of an arbitrary coherent class
is computing the RR image of the supported cap product. Here the coherent
class `w` on `Z` is viewed equally as a coherent class on `X` with support
by dévissage. -/
class ChargeRRAPI : Prop where
  charge_rr {X Z : Space k} [QP X] [QP Z] {i : Z ⟶ X} {s : Set X.Pt}
      (hi : ClosedImm i) (e : Set.range (ptMap i) = s)
      (P : WK s) (z : G.all X) (w : G.all Z)
      (h : G.push i _ s w = WK.cap Set.inter_subset_left P z) :
    (charge i s P).eval (G.rr X z) = G.rr Z w

end OAI.NumberTheory.Langlands.AG
