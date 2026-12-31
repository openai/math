module

public import OAI.NumberTheory.Langlands.AG.QC.Free
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.QC.Surjective

import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-! # Rank of the free module -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X : Space k}
  {ι : Type} {A : CommAlgCat.{0} k} {M : QC X}

lemma free_hasRank (X : Space k) (ι : Type) [Finite ι] :
    (free X ι).HasRank (Nat.card ι) :=
  fun _ x => HasRank.of_basis (freeBasis ι x)

lemma free_fin_hasRank (X : Space k) (n : ℕ) :
    (free X (Fin n)).HasRank n := by
  simpa using free_hasRank X (Fin n)

lemma freeLift_range (s : ι → M.Sec) (x : X A) :
    LinearMap.range ((freeLift s).appL x) =
    Submodule.span A (Set.range fun i => (s i).eval x) :=
  (freeBasis ι x).constr_range A

lemma surjective_freeLift (s : ι → M.Sec) :
    Surjective (freeLift s) ↔
      ∀ ⦃A⦄ (x : X A), Submodule.span A (Set.range fun i => (s i).eval x) = ⊤ :=
  forall_congr' fun _ => forall_congr' fun x => by
    rw [← freeLift_range]
    exact LinearMap.range_eq_top.symm

end OAI.NumberTheory.Langlands.AG.QC
