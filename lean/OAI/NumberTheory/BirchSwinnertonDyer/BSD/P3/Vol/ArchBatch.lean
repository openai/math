module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.ScaledModerateAPI

/-!
# Batch sums in archimedean matrix categories

Batch over fibres of scaled-moderate cardinality. For adjunction APIs
import also `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch.BatchAdjunction`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Log

namespace BSD.P3.Vol

variable {I : Type*} {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {m n : (Σ i, β i) → Shape}
  {u T w : I → ℝ}

lemma ScaledMSize.batch
    (hm : ScaledMSize (spread β u) (spread β T) m)
    (hcard : ScaledModerate u T (fun i => Fintype.card (β i))) :
    ScaledMSize u T (Shape.batch m) := by
  change ScaledModerate u T (fun i => Fintype.card (Σ j : β i, (m ⟨i,j⟩).carrier))
  simp only [Fintype.card_sigma, Nat.cast_sum]
  exact ScaledModerate.sum _ hcard hm

lemma ScaledMSize.batch'
    (hm : ScaledMSize (spread β u) (spread β T) m)
    (hcard : Moderate u (fun i => Fintype.card (β i))) :
    ScaledMSize u T (Shape.batch m) :=
  hm.batch (hcard.scaled _)

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {W : C}

local notation "R" => (fun _ : I => End W)
variable {F : MF (fun _ => End W) m n}

lemma ScaledMWeight.diag
    (hf : ScaledMWeight (spread β u) (spread β T) (spread β w) F) :
    ScaledMWeight u T w (F.diag R) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨P, ?_⟩
  rintro ⟨i,⟨j,x⟩,⟨k,y⟩⟩ h hh
  dsimp only
  rcases eq_or_ne j k with rfl | hne
  · rw [MF.diag_eq]
    exact hP ⟨⟨i,j⟩,x,y⟩ h hh
  · rw [MF.diag_ne _ _ _ _ _ hne]
    change ocost (0 : W ⟶ W) _ ≤ _
    simp

namespace Arch

variable (A : Arch W I)

lemma good_diag (hcard : ScaledModerate A.u A.T (fun i => Fintype.card (β i)))
    (hf : (A.pull Sigma.fst).Good F) : A.Good (F.diag R) := by
  refine ⟨ScaledMSize.batch hf.row hcard, ScaledMSize.batch hf.col hcard,
    ?_, ScaledMWeight.diag hf.wt⟩
  rintro i ⟨j,x⟩ ⟨k,y⟩
  rcases eq_or_ne j k with rfl | hne
  · rw [MF.diag_eq]
    exact hf.mem ⟨i,j⟩ x y
  · rw [MF.diag_ne _ _ _ _ _ hne]
    exact zero_mem _

lemma small_diag (hcard : ScaledModerate A.u A.T (fun i => Fintype.card (β i)))
    (hf : (A.pull Sigma.fst).Small F) : A.Small (F.diag R) :=
  ⟨A.good_diag hcard hf.good, ScaledMWeight.diag hf.wt,
    fun h => by rw [hf.zero h, MF.diag_zero]⟩

lemma batch (β : I → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (hcard : ScaledModerate A.u A.T (fun i => Fintype.card (β i))) :
    Batch β A.ctrl (A.pull Sigma.fst).ctrl where
  reindex := A.rePull Sigma.fst
  good := A.good_diag hcard
  small := A.small_diag hcard

lemma batch' (β : I → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (hcard : Moderate A.u (fun i => Fintype.card (β i))) :
    Batch β A.ctrl (A.pull Sigma.fst).ctrl :=
  A.batch β (hcard.scaled _)

end Arch
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
