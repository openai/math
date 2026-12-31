module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Sheet

/-!
# Working on a scalar sheet with finite indices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers

open Price Price.Counter
open scoped Classical

variable {A B J K : Type} [NormedField K]

def fold [Fintype A] (m : A → Mark J) (x : A → K) : Sheet K J :=
  ∑ i, x i • cell (m i)

lemma fold_apply [Fintype A] {m : A → Mark J} (hm : Function.Injective m) (x : A → K) (i) :
    fold m x (m i) = x i := by
  simp [fold, Finsupp.finsetSum_apply, cell_apply, hm.eq_iff]

lemma fold_zero [Fintype A] (m : A → Mark J) (x : A → K) {n} (hn : n ∉ Set.range m) :
    fold m x n = 0 := by
  have e (i) : m i ≠ n := fun h => hn ⟨i, h⟩
  simp [fold, Finsupp.finsetSum_apply, cell_apply, e]

lemma fold_get [Fintype A] {m : A → Mark J} (hm : Function.Injective m) (x : Sheet K J)
    (h : (x.support : Set _) ⊆ Set.range m) :
    fold m (fun i => x (m i)) = x := by
  ext n
  by_cases hn : n ∈ Set.range m
  · obtain ⟨i, rfl⟩ := hn
    exact fold_apply hm _ _
  rw [fold_zero _ _ hn, Finsupp.notMem_support_iff.mp (mt (@h n) hn)]

lemma fold_finset (x : Sheet K J) {S} (h : x.support ⊆ S) :
    fold (fun i : ↥S => i.1) (fun i => x i) = x :=
  fold_get Subtype.val_injective x (fun m hm => ⟨⟨m, h hm⟩, rfl⟩)

lemma fold_cross [Fintype A] [Fintype B]
    (m : A → Mark J) (n : B → Mark J) (x : A → K) (y : B → K) :
    fold (fun i : A × B => Sheet.zip (m i.1) (n i.2)) (fun i => x i.1 * y i.2) =
      Sheet.cross (fold m x) (fold n y) := by
  unfold fold
  rw [Fintype.sum_prod_type, map_sum Sheet.cross, LinearMap.sum_apply]
  simp [map_sum, Sheet.cross_cell, ← mul_smul, mul_comm]

lemma fold_smul [Fintype A] (m : A → Mark J) (c : K) (x : A → K) :
    fold m (c • x) = c • fold m x := by simp [fold, Finset.smul_sum, mul_smul]

/-- A finite rectangular patch of coordinates, with one site distinguished. -/
structure Strip (j : J) where
  T : Finset (Mark J)
  U : Finset ℕ
  blank (t : T) : t.val j = 0

namespace Strip

variable {j : J} (W : Strip j)

def mark (i : W.U × W.T) := i.2.val.update j i.1.val

lemma away (i : W.U × W.T) {z} (h : z ≠ j) : W.mark i z = i.2.val z := by
  simp [mark, Finsupp.update_apply, h]

lemma off (i l) : Sheet.Off {j} (W.mark i) (W.mark l) ↔ i.2 = l.2 := by
  have h (i : W.U × W.T) (z) (hz : z ∉ ({j} : Finset J)) : W.mark i z = i.2.val z := by
    exact W.away _ (by simpa using hz)
  constructor
  · intro e
    refine Subtype.ext (Finsupp.ext fun z => ?_)
    by_cases hz : z ∈ ({j} : Finset J)
    · have := Finset.mem_singleton.mp hz
      subst z
      rw [W.blank, W.blank]
    · rw [← h i z hz, ← h l z hz]
      exact e _ hz
  · intro e z hz
    rw [h i z hz, h l z hz, e]

lemma slot (i) : W.mark i j = i.1 := by simp [mark]

lemma inj : Function.Injective W.mark := by
  intro i l e
  refine Prod.ext (Subtype.ext ?_) ((W.off i l).mp ?_)
  · rw [← W.slot, ← W.slot, e]
  · intro z _; rw [e]

lemma covering (j : J) (ms : Finset (Mark J)) :
    ∃ W : Strip j, (ms : Set _) ⊆ Set.range W.mark := by
  let T := ms.image (fun m => m.update j 0)
  have e (t : T) : t.val j = 0 := by
    obtain ⟨m, -, h⟩ := Finset.mem_image.mp t.property
    rw [← h]; simp
  let W : Strip j := ⟨T, ms.image (· j), e⟩
  refine ⟨W, fun m hm => ⟨(⟨m j, Finset.mem_image_of_mem _ hm⟩,
    ⟨m.update j 0, Finset.mem_image_of_mem _ hm⟩), ?_⟩⟩
  simp [mark]

variable [IsUltrametricDist K]

lemma turn (a : Mat (o K)) (x : W.U × W.T → K) (u t) :
    Sheet.turn j a (fold W.mark x) (W.mark (u, t)) =
      ∑ v : W.U, (Mat.run a (cell v.val) u.val : K) * x (v, t) := by
  simp [fold, Fintype.sum_prod_type, Finsupp.finsetSum_apply, Sheet.turn_cell,
    Sheet.strip_val, off, slot, mul_comm]
  rfl

end Strip

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Whiskers
