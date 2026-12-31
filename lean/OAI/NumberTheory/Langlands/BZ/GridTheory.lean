module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
public import OAI.NumberTheory.Langlands.Blocks.Grid

/-!
# The geometric lemma API

Filtered layers for a binary product followed by a binary Jacquet
are indexed by P-Q double cosets, i.e. 2-by-2 grids. At the level
of JH factors this gives a sum of box products. We require a version
using only smaller input finite-length hypotheses to bootstrap
finite length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

/-- All cuts have finite length. -/
def FiniteCuts {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (π : SmRep (MGL n K)) : Prop :=
  ∀ a b (h : a + b = n), (jacquet a b h π).FiniteLength

/-- Finite length of binary products of irreducibles in total rank n. -/
def FiniteProducts (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n : ℕ) : Prop :=
  ∀ {a b} (h : a + b = n) {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)},
    π.Irred → τ.Irred → (prodAt h π τ).FiniteLength

/-- Geometric lemma interface. -/
class GridTheory (K : Type) [NontriviallyNormedField K] : Prop where
  pairs_grid [LocalFld K] [IsUltrametricDist K] {a b c d : ℕ}
      (h : c + d = a + b) {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      (hπ : FiniteCuts π) (hτ : FiniteCuts τ)
      (hc : FiniteProducts K c) (hd : FiniteProducts K d) :
    (jacquet c d h (prod π τ)).FiniteLength ∧
      pairs (jacquet c d h (prod π τ)) = ∑ g : Blocks.Grid a b c d,
        box (pairs (jacquet g.A g.B g.ab π)) (pairs (jacquet g.C g.D g.cd τ))

abbrev AllGridTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], GridTheory K

export GridTheory (
  pairs_grid)

end OAI.NumberTheory.Langlands.BZ
