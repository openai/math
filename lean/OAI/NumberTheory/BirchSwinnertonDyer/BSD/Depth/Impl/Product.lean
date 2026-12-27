module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Chain

/-! # Composition and summability in `DCat` -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Depth.Impl

universe w v u₀

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {S : WSys.{w} C R} [S.Law]

lemma comp [IsTopCat C]
    {I : Type w} {X Y Z : I → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    {u l m r r' w w'}
    (h : DWt S u l r w F) (k : DWt S u m r' w' G) :
    DWt S u (fun i => l i * m i) (fun i => r i + r' i) (fun i => w i + w' i)
      (fun i => (F i).comp (G i)) := by
  have hh := DWt.chain_bound (X := fun i => Two.verts (X i) (Y i) (Z i))
    (l := fun i => Two.edges (l i) (m i))
    (r := fun i => Two.edges (r i) (r' i))
    (w := fun i => Two.edges (w i) (w' i))
    (F := fun i => Two.arrows (F i) (G i))
    (.const ..) h.source (Two.join h k) (h.regular.mul k.regular)
    (fun _ => Two.chainBound _ _)
  simp only [Two.sum_edges, Mat.chain_two] at hh
  exact hh

variable {X Y Z W : DSeq C} {F : Mat X Y} {G : Mat Y Z} {H : Mat Z W}
    {l m n : Label} {r s t : R}

lemma pair (h : DBound S l r F) (k : DBound S m s G) :
    F.Pair G := by
  refine (Mat.summablePath_two_iff (X := Two.verts X Y Z)
    (Two.arrows F G)).mp (IsPropagator.summablePath (S := S) ?_)
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact h.isPropagator
  · exact k.isPropagator

lemma triple (h : DBound S l r F) (k : DBound S m s G) (j : DBound S n t H) :
    F.Triple G H := by
  let V : Fin (3+1) → DSeq C := consV X (Two.verts Y Z W)
  refine (Mat.summablePath_three_iff (X := V)
    (consV F (Two.arrows G H))).mp (IsPropagator.summablePath (S := S) ?_)
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact h.isPropagator
  · exact k.isPropagator
  · exact j.isPropagator

end BSD.Depth.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
