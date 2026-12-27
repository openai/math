module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Faces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Attach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceRead

/-!
# Positive augmentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable {D : Type*} [Category* D] [Abelian D]

lemma fan_cocycle (X : Faces K ⥤ D) {A : D} (b : ∀ s, A ⟶ X.obj s)
    (w : ∀ ⦃s t⦄ (f : s ⟶ t), b s ≫ X.map f = b t)
    (s : Faces K) (hs : (fan K).deg s = 1) :
    (fan K).δ X b s = 0 := by
  have hc : s.val.card = 0 + 2 := by rw [fan_deg] at hs; omega
  change (simplex K).δ X b s = 0
  have : (Finset.univ : Finset (Fin (0 + 2))) = {0,1} := by decide
  rw [FaceRead.δ s hc, this, Finset.sum_pair (by decide)]
  simp [w]

namespace PosSys
open HomologicalComplex

variable (X : PosSys S C K) (M : (T ⥤ C) ⥤ CochainComplex D ℤ)

/-- Simplex augmentation, from tuple to face total. -/
def aug : M.obj X.tuple.obj ⟶ (fan K).total (X.faces ⋙ M) :=
  (fan K).attach _ (fun s => M.map (X.strand s))
    (fan_cocycle _ _ fun _ _ f => by
      erw [Functor.comp_map, ← M.map_comp, strand_map])

@[reassoc]
lemma aug_π (n : ℤ) (s : Faces K) (hs : (fan K).deg s = 0) :
    (X.aug M).f n ≫ (fan K).totalπ (X.faces ⋙ M) n n s =
      (M.map (X.strand s)).f n :=
  (fan K).attach_π _ _ _ _ _ hs

@[reassoc]
lemma aug_π_zero (n q : ℤ) (s : Faces K) (h : n ≠ q) :
    (X.aug M).f n ≫ (fan K).totalπ (X.faces ⋙ M) n q s = 0 :=
  (fan K).attach_π_zero _ _ _ _ _ _ h

/-- Compare any two augmentations via a map of strands. -/
lemma aug_naturality {C' : Type*} [Category* C'] [Abelian C']
    (Y : PosSys S C' K) (N : (T ⥤ C') ⥤ CochainComplex D ℤ)
    (f : X.faces ⋙ M ⟶ Y.faces ⋙ N)
    (a : M.obj X.tuple.obj ⟶ N.obj Y.tuple.obj)
    (h : ∀ s, (fan K).deg s = 0 →
      a ≫ N.map (Y.strand s) = M.map (X.strand s) ≫ f.app s) :
    a ≫ Y.aug N = X.aug M ≫ (fan K).totalMap f :=
  (fan K).attach_naturality _ _ _ _ _ _ _ h

@[reassoc]
lemma aug_naturality_right {N : (T ⥤ C) ⥤ CochainComplex D ℤ} (g : M ⟶ N) :
    g.app X.tuple.obj ≫ X.aug N =
      X.aug M ≫ (fan K).totalMap (Functor.whiskerLeft X.faces g) :=
  X.aug_naturality M X N _ _ (fun _ _ => (g.naturality _).symm)

variable {X M} in
@[reassoc]
lemma Hom.aug {Y : PosSys S C K} (f : Hom [] X Y)
    (M : (T ⥤ C) ⥤ CochainComplex D ℤ) :
    M.map (f.map .nil).hom ≫ Y.aug M =
      X.aug M ≫ (fan K).totalMap (Functor.whiskerRight f.faces M) :=
  X.aug_naturality M Y M _ _ fun s _ => by
    rw [← M.map_comp, map_strand, M.map_comp]
    rfl

/-- Restriction of the total to a subfan. -/
abbrev totalRes (u : L ⊆ K) :
    (fan K).total (X.faces ⋙ M) ⟶ (fan L).total ((X.sub u).faces ⋙ M) :=
  (subfan u).totalRes _

@[reassoc]
lemma totalRes_π (u : L ⊆ K) (n q : ℤ) (s : Faces L) :
    (X.totalRes M u).f n ≫ (fan L).totalπ ((X.sub u).faces ⋙ M) n q s =
      (fan K).totalπ (X.faces ⋙ M) n q (subfan u s) :=
  (subfan u).totalRes_totalπ _ _ _ _

@[reassoc]
lemma res_aug (u : L ⊆ K) :
    M.map (X.res u).hom ≫ (X.sub u).aug M = X.aug M ≫ X.totalRes M u := by
  ext n; apply Cell.totalπ_ext
  intro q s hs
  rw [comp_f, comp_f, Category.assoc, Category.assoc, totalRes_π]
  rcases eq_or_ne n q with rfl|ne
  · have h : (fan L).deg s = 0 := by omega
    erw [aug_π _ _ _ _ h, aug_π _ _ _ _ (show (fan K).deg (subfan u s) = 0 from h)]
    erw [← comp_f, ← M.map_comp, res_strand]
  · erw [aug_π_zero _ _ _ _ _ ne, aug_π_zero _ _ _ _ _ ne, comp_zero]

end PosSys
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
