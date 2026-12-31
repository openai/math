module

public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Op.ProjLaw
public import OAI.NumberTheory.Langlands.AG.GrassBasic

/-!
# Chow APIs for Grassmannians and projective bundles
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X : Space k}

/-- Hyperplane class (quotient convention). -/
def hyperplane (E : QC X) : A (ProjB E) :=
  chern (Grass.Q E 1) 1

variable (k) in
/-- Grassmannian maps in bivariant Chow theory. -/
class GrassChowAPI : Prop where
  grass_proper {X : Space k} {E : QC X} (h : E.IsBundle) (r : ℕ) :
    BProper (Grass.π E r)
  grass_smooth {X : Space k} {E : QC X} {n : ℕ} (h : E.HasRank n) (r : ℕ) :
    BSmooth (Grass.π E r) (r*(n-r))

export GrassChowAPI (grass_proper grass_smooth)

variable (k) in
/-- Projective bundle law. -/
class ProjChowAPI : Prop extends GrassChowAPI k where
  projLaw {X : Space k} {E : QC X} {r : ℕ} (h : E.HasRank r) :
    Op.ProjLaw (flatOp (Grass.π E 1)) (hyperplane E) r
  proj_relation {X : Space k} {E : QC X} {r : ℕ} (h : E.HasRank r) :
    ∑ i ∈ Finset.range (r+1),
      A.pull (Grass.π E 1) (chern E i) * (-hyperplane E)^(r-i) = 0

export ProjChowAPI (projLaw proj_relation)

end OAI.NumberTheory.Langlands.AG
