module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.PlotShows

/-!
# Showing a coordinate decomposition

This asks for `Shows` on columns and rows indexed by *fixed*
vectors and covectors, not uniformly over indices/polynomial
growth conditions on varying vectors.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory Module

variable {R K V : Type*} [Ring R] [Field K] [Algebra K R] [AddCommGroup V] [Module K V]

structure Columns.Over {X Y : Raw R} (c : Columns K V X Y) (s : Subring R) : Prop where
  col v : (c.col v).over s
  row u : (c.row u).over s

namespace Plot

variable {I J : Type} {X Y : I → Raw R}

structure ShowsColumns (L : Plot R) (b : Budget I) (S : I → Subring R)
    (c : ∀ i, Columns K V (X i) (Y i)) : Prop where
  col v : L.Shows b S (fun i => (c i).col v)
  row u : L.Shows b S (fun i => (c i).row u)

variable {L : Plot R} {b : Budget I} {S : I → Subring R}

lemma Shows.sum {ι : Type*} (s : Finset ι) {f : ι → ∀ i, X i ⟶ Y i}
    (hx : b.Fits fun i => (X i).shape) (hy : b.Fits fun i => (Y i).shape)
    (hf : ∀ a ∈ s, L.Shows b S (f a)) :
    L.Shows b S (fun i => ∑ a ∈ s, f a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Shows.zero (L := L) (S := S) hx hy
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf _ (by simp)).add (ih (fun k hk => hf k (by simp [hk])))

namespace ShowsColumns

variable {c : ∀ i, Columns K V (X i) (Y i)}
    (h : L.ShowsColumns b S c)
include h

lemma over (i) : (c i).Over (S i) :=
  ⟨fun v => (h.col v).over i, fun u => (h.row u).over i⟩

lemma pull (r : J → I) {d} {T}
    (le : (b.comp r).Le d) (hS : ∀ j, S (r j) ≤ T j) :
    L.ShowsColumns d T (fun j => c (r j)) :=
  ⟨fun v => (h.col v).pull r le hS, fun u => (h.row u).pull r le hS⟩

lemma reindex (r : J → I) :
    L.ShowsColumns (b.comp r) (fun j => S (r j)) (fun j => c (r j)) :=
  h.pull r .rfl (fun _ => le_rfl)

lemma enlarge {T} (le : S ≤ T) : L.ShowsColumns b T c :=
  h.pull id .rfl le

lemma mono {d} (le : b.Le d) : L.ShowsColumns d S c :=
  h.pull id le (fun _ => le_rfl)

lemma of_col_comp {Z : I → Raw R} {f : ∀ i, Y i ⟶ Z i}
    (hf : ∀ v, L.Shows b S (fun i => (c i).col v ≫ f i)) :
    L.Shows b S f := by
  cases isEmpty_or_nonempty I
  · exact ((h.row 0).comp (hf 0)).congr fun i => isEmptyElim i
  obtain ⟨ι,_,a,_⟩ := (c (Classical.arbitrary _)).span
  refine (Shows.sum Finset.univ (h.col 0).good.row (hf 0).good.row
    (fun j _ => (h.row (a.coord j)).comp (hf (a j)))).congr fun i => ?_
  simp only [← Category.assoc, ← Preadditive.sum_comp, (c i).total, Category.id_comp]

lemma of_comp_row {Z : I → Raw R} {f : ∀ i, Z i ⟶ Y i}
    (hf : ∀ u, L.Shows b S (fun i => f i ≫ (c i).row u)) :
    L.Shows b S f := by
  cases isEmpty_or_nonempty I
  · exact ((hf 0).comp (h.col 0)).congr fun i => isEmptyElim i
  obtain ⟨ι,_,a,_⟩ := (c (Classical.arbitrary _)).span
  refine (Shows.sum Finset.univ (hf 0).good.col (h.col 0).good.row
    (fun j _ => (hf (a.coord j)).comp (h.col (a j)))).congr fun i => ?_
  simp only [Category.assoc, ← Preadditive.comp_sum, (c i).total, Category.comp_id]

lemma target : L.ShowsObj b S Y :=
  shows_id_iff.mp <| h.of_col_comp fun v => (h.col v).congr fun _ => (Category.comp_id _).symm

lemma tensor {X' Y' : I → Raw R} {W : Type*} [AddCommGroup W] [Module K W]
    {d : ∀ i, Columns K W (X' i) (Y' i)} (hd : L.ShowsColumns b S d)
    {f : ∀ i, X i ⟶ X' i} (hf : L.Shows b S f) (g : V →ₗ[K] W) :
    L.Shows b S (fun i => (c i).tensor (d i) (f i) g) :=
  h.of_col_comp fun v => (hf.comp (hd.col (g v))).congr fun i => by rw [Columns.col_tensor]

end ShowsColumns
end Plot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
