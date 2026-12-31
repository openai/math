module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.MalletHead
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Copse

/-!
# Tools for head surjectivity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open DC

namespace Mallet

variable {T} {L : Fabric T.target.R (Paint K)}
  {P : ∀ i, Fabric (src i).R (Paint K)} {m : Mallet T L P}
  {J : Set (Paint K)} {a d e : Paint K} {j : ℤ}

abbrev Epi (m : Mallet T L P) (J d j) := Surjective (m.head J d j)

namespace Aligned

variable (h : m.Aligned)
include h

lemma crop
    (bit : Bits (insert a J))
    (p : ∀ i, (P i).Monic J a)
    (lift : ∀ i, ((P i).slot J (d-a)).Van 1)
    (yes : m.Epi J d 0) :
    m.Epi (insert a J) d 0 := by
  have epi : Surjective (D1.inlay T P (Set.subset_insert a J) d 0) := by
    apply twice_epi
    intro i
    exact surj_of_van (((p i).short d).exact_H_δ 0 1 rfl) (lift i)
  intro x
  obtain ⟨y,rfl⟩ := epi x
  obtain ⟨y,rfl⟩ := yes y
  exact ⟨_, (h.inlay _ bit d 0 y).symm⟩

lemma recover
    (bit : Bits (insert a J))
    (hit : Hits J a) (l : L.Monic J a) (p : ∀ i, (P i).Monic J a)
    (cold : ∀ i, ((P i).slot J (d-a)).Van 0)
    (one : Injective (m.head J (d-a) 1))
    (yes : m.Epi (insert a J) d 0) :
    m.Epi J d 0 := by
  let q := Set.subset_insert a J
  have mono : Injective (D1.inlay T P q d 0) := by
    apply twice_inj
    intro i
    exact inj_of_van (((p i).short d).exact_H 0) (cold i)
  have ex : Exact (D1.inlay T P q d 0)
      (twice T (fun i => ((p i).short d).δ 0 1 rfl)) := by
    apply twice_exact
    intro i
    exact ((p i).short d).exact_H_δ _ _ rfl
  intro x
  obtain ⟨y,e⟩ := yes (D1.inlay T P q d 0 x)
  obtain ⟨z,k⟩ := ((l.short d).exact_H_δ 0 1 rfl y).mp (by
    apply one
    rw [← h.delta hit l p,e,map_zero,ex.apply_apply_eq_zero])
  change ((L.res q d).H 0) z = _ at k
  refine ⟨z,mono ?_⟩
  rw [h.inlay _ bit,k,e]

lemma pp
    (bit : Bits (insert a J))
    (hit : Hits J a) (l : L.Monic J a) (p : ∀ i, (P i).Monic J a)
    (hot : (L.slot J d).Van 1)
    (one : m.Epi J (d-a) 1)
    (yes : m.Epi J d 0) :
    m.Epi (insert a J) d 0 := by
  let q := Set.subset_insert a J
  have ex : Exact (D1.inlay T P q d 0)
      (twice T (fun i => ((p i).short d).δ 0 1 rfl)) := by
    apply twice_exact
    intro i
    exact ((p i).short d).exact_H_δ _ _ rfl
  intro x
  obtain ⟨w,e⟩ := one (twice T (fun i => ((p i).short d).δ 0 1 rfl) x)
  obtain ⟨y,rfl⟩ := surj_of_van ((l.short d).exact_δ_H 0 1 rfl) hot w
  rw [← h.delta hit l p] at e
  obtain ⟨z,k⟩ := (ex (x-m.head _ _ _ y)).mp (by rw [map_sub,e,sub_self])
  obtain ⟨z,rfl⟩ := yes z
  rw [h.inlay q bit] at k
  exact ⟨_ + y, by rw [map_add,k,sub_add_cancel]⟩

lemma chill
    (hit : Hits J a) (l : L.Monic J a) (p : ∀ i, (P i).Monic J a)
    (hot : ∀ i, ((P i).slot J d).Van 1)
    (yes : m.Epi (insert a J) d 0) :
    m.Epi J (d-a) 1 := by
  have surj : Surjective (twice T (fun i => ((p i).short d).δ 0 1 rfl)) :=
    twice_epi T fun i => surj_of_van (((p i).short d).exact_δ_H 0 1 rfl) (hot i)
  intro x
  obtain ⟨y,rfl⟩ := surj x
  obtain ⟨z,rfl⟩ := yes y
  exact ⟨_, (h.delta hit l p d z).symm⟩

lemma raised
    (bit : Bits J) (p : ∀ i, (P i).Waive J a)
    (yes : m.Epi J d j) :
    m.Epi J (d+a) j := by
  obtain ⟨i,-⟩ := (show ∀ᶠ _ in (u : Filter I), True by simp).exists
  have le : d ≤ d+a := le_add_of_nonneg_right (p i).monic.nonneg
  intro x
  obtain ⟨y,rfl⟩ := (grow_bij T p le le_rfl).2 x
  obtain ⟨z,rfl⟩ := yes y
  exact ⟨_, (h.grow bit le j z).symm⟩

lemma cheaper
    (bit : Bits J) (l : L.Waive J a) (p : ∀ i, (P i).Waive J a)
    (yes : m.Epi J (d+a) j) :
    m.Epi J d j := by
  have le : d ≤ d+a := le_add_of_nonneg_right l.monic.nonneg
  have bij : Bijective ((L.up J le).H j) :=
    Hom.quasi_of_bijective _ (l.bij_of le le_rfl) _
  intro x
  obtain ⟨y,e⟩ := yes (D1.grow T P J le j x)
  obtain ⟨z,rfl⟩ := bij.2 y
  rw [← h.grow bit] at e
  exact ⟨z,(grow_bij T p le le_rfl).1 e⟩

end Aligned
end Mallet

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
