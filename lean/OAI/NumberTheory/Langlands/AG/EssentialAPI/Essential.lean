module

public import OAI.NumberTheory.Langlands.AG.Calibration
public import OAI.NumberTheory.Langlands.AG.SupOp

/-!
# Charge with essential support

Detecting a WK class through its charge on forgetting equivariance.
Towards fixed-level representability via support filtration.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

class EssentialAPI : Prop where
  essential (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} {G : GD X} {s : Set X.Pt}
    (sm : SmoothAtlas p X) (flat : Flat G.src)
    {I : QIdeal X} (keep : G.KeepsIdeal I) (fg : I.FG) (eqn : I.vanishing = s) :
    ∃ x : WK s G.steps, ∀ {t : Set X.Pt}, IsClosed t →
      ∀ (h : t ⊆ s) (β : SupOp t), SupOp.enlarge h β = EO.op (EO.charge x) → s ⊆ t

end OAI.NumberTheory.Langlands.AG
