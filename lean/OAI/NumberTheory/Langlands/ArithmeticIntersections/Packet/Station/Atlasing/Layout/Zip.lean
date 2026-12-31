module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Layout.Reblock
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Pair rectangles in block coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing

open Set
open scoped Ac

namespace Layout

open Mat

variable (L : Layout) {X Y Z : Word} {a b : Mat}

theorem map_pull (X : Word) (u : Idx b → Idx a) :
    (L.block X).map (pull u) =
      pull (a := L.block X a) (b := L.block X b) (fun k => (u k.1, k.2)) := by
  change kron (pull u) (aid (L.mat X)) = pull _
  rw [← pull_id]
  exact kron_ext_pull _ _ _ (fun _ _ => rfl)

/-- Change of coordinates from blocked (over the paired word)
to literal product of the two physical axes. -/
def zip (X Y : Word) (a b : Mat) :
    IsoA (L.block (X.pair Y) (Mat.prod a b))
      (Mat.prod (L.block X a) (L.block Y b)) where
  hom := pull fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  inv := pull fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  hom_inv := by erw [← pull_comp]; exact pull_id
  inv_hom := by erw [← pull_comp]; exact pull_id

theorem zip_col (j : Idx b) (y : Idx (L.mat Y)) :
    (L.zip X Y a b).hom ≫ₐ col (j, y) =
    (L.block (X.pair Y)).map (col j) ≫ₐ pull ((L.left y).axis a) := by
  unfold zip col
  dsimp only
  erw [map_pull, ← pull_comp, ← pull_comp]; rfl

theorem zip_row (i : Idx a) (x : Idx (L.mat X)) :
    (L.zip X Y a b).hom ≫ₐ row (i, x) =
    (L.block (X.pair Y)).map (row i) ≫ₐ pull ((L.right x).axis b) := by
  unfold zip row
  dsimp only
  erw [map_pull, ← pull_comp, ← pull_comp]; rfl

variable (S : PP Mat)

theorem cols_extend (p : S.pred (L.block X a)) :
    ((S.pull (L.block (X.pair Y))).cols b (L.extend S (X.inl Y) p) :
      S.pred (L.block (X.pair Y) (Mat.prod a b))) =
    S.pre (L.zip X Y a b).hom (S.cols (L.block Y b) p) := by
  refine eq_of_forall_le_iff fun q => ?_
  refine (PP.le_cols (S.pull _)).trans (Iff.trans ?_ ((PP.le_cols S).symm.trans S.map_le_iff))
  change (∀ j, S.map ((L.block (X.pair Y)).map (col j)) q ≤ L.extend S _ p) ↔
    (∀ k, S.map (col k) (S.map (L.zip X Y a b).hom q) ≤ p)
  simp only [le_extend, ← S.map_seq]
  constructor
  · rintro h ⟨j, y⟩
    erw [zip_col]
    exact h _ _
  · intro h j u
    obtain ⟨y, rfl⟩ := L.exists_left u
    rw [← zip_col]
    exact h _

theorem rows_extend (p : S.pred (L.block Y b)) :
    ((S.pull (L.block (X.pair Y))).rows a (L.extend S (X.inr Y) p) :
      S.pred (L.block (X.pair Y) (Mat.prod a b))) =
    S.pre (L.zip X Y a b).hom (S.rows (L.block X a) p) := by
  refine eq_of_forall_le_iff fun q => ?_
  refine (PP.le_rows (S.pull _)).trans (Iff.trans ?_ ((PP.le_rows S).symm.trans S.map_le_iff))
  change (∀ j, S.map ((L.block (X.pair Y)).map (row j)) q ≤ L.extend S _ p) ↔
    (∀ k, S.map (row k) (S.map (L.zip X Y a b).hom q) ≤ p)
  simp only [le_extend, ← S.map_seq]
  constructor
  · rintro h ⟨j, y⟩
    erw [zip_row]
    exact h _ _
  · intro h j u
    obtain ⟨y, rfl⟩ := L.exists_right u
    rw [← zip_row]
    exact h _

theorem rect_extend (p : S.pred (L.block X a)) (q : S.pred (L.block Y b)) :
    ((S.pull (L.block (X.pair Y))).rect
      (L.extend S (X.inl Y) p) (L.extend S (X.inr Y) q) :
      S.pred (L.block (X.pair Y) (Mat.prod a b))) =
    S.pre (L.zip X Y a b).hom (S.rect p q) := by
  rw [RawPP.rect, RawPP.rect, S.pre_inf]
  exact congrArg₂ (· ⊓ ·) (L.cols_extend S p) (L.rows_extend S q)

theorem corect_extend (p : S.pred (L.block X a)) (q : S.pred (L.block Y b)) :
    ((S.pull (L.block (X.pair Y))).corect
      (L.extend S (X.inl Y) p) (L.extend S (X.inr Y) q) :
      S.pred (L.block (X.pair Y) (Mat.prod a b))) =
    S.pre (L.zip X Y a b).hom (S.corect p q) := by
  rw [RawPP.corect, RawPP.corect, S.pre_hom_sup]
  exact congrArg₂ (· ⊔ ·) (L.cols_extend S p) (L.rows_extend S q)

end Layout
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing
