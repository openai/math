module

public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.CpxMatrix
import OAI.NumberTheory.Langlands.Cube.Sign

/-!
# The total complex as a cone along any axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open _root_.CategoryTheory DG
universe u v
variable {n : ℕ} {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
variable {X Y : Vtx n ⥤ C}
open Limits Preadditive Functor DG.cpx

/-- Chain map of totals. -/
def totMap (f : X ⟶ Y) : (cpx C).Z (tot X) (tot Y) :=
  along _ _ (Equiv.refl _) (fun _ => rfl) f.app fun _ _ => (naturality_delta ..).symm

lemma ent_totMap (f : X ⟶ Y) (s t) :
    ent (totMap f) s t = col (tot Y).cell s (f.app s) t := rfl

variable (n C)

/-- Total complex as a functor. -/
def totFunctor : (Vtx n ⥤ C) ⥤ (cpx C).Obj where
  obj := tot
  map f := (cpx C).π (totMap f)
  map_id X := by
    rw [← DGCat.π_zid]
    congr 1
    refine ent_ext fun s t => ?_
    rw [ent_totMap]
    obtain rfl | w := eq_or_ne s t
    · rw [col_eq, ent_zid]; rfl
    rw [col_ne _ w, ent_zid_zero w]
  map_comp {X Y Z} f g := by
    rw [← DGCat.π_zcomp]
    congr 1
    refine ent_ext fun s t => ?_
    simp only [ent_zcomp, ent_totMap]
    rw [col_sum]
    obtain rfl | w := eq_or_ne s t
    · rw [col_eq, col_eq]; rfl
    rw [col_ne _ w, col_ne _ w, comp_zero]

instance : (totFunctor n C).Additive where
  map_add {X Y} f g := by
    change (cpx C).π _ = (cpx C).π (totMap f) + (cpx C).π (totMap g)
    rw [← _root_.map_add]
    congr 1
    refine ent_ext fun s t => ?_
    rw [ent_add, ent_totMap, ent_totMap, ent_totMap]
    obtain rfl | w := eq_or_ne s t
    · rw [col_eq, col_eq, col_eq]; rfl
    rw [col_ne _ w, col_ne _ w, col_ne _ w, add_zero]

variable {n C} (i : Fin (n+1)) (X : Vtx (n+1) ⥤ C)

private abbrev cone := (tw.coneOf (totMap (whiskerRight (link i) X))).obj

private def split : Vtx n ⊕ Vtx n ≃ Vtx (n+1) :=
  (show Vtx n ⊕ Vtx n ≃ Bool × Vtx n from
    { toFun := Sum.elim (Prod.mk false) (Prod.mk true)
      invFun := fun
        | (false,s) => .inl s
        | (true,s) => .inr s
      left_inv := by intro s; cases s <;> rfl
      right_inv := by rintro ⟨_ | _, s⟩ <;> rfl }).trans (faceEquiv i)

private def flip (s : Vtx n) : X.obj (face i false s) ≅ X.obj (face i false s) where
  hom := orient i s • 𝟙 _
  inv := orient i s • 𝟙 _
  hom_inv_id := by rw [zsmul_comp, Category.id_comp, ← mul_smul, orient_sq, one_smul]
  inv_hom_id := by rw [zsmul_comp, Category.id_comp, ← mul_smul, orient_sq, one_smul]

variable (s t : Vtx n)

/-- Differential within a face, with explicit cell types. -/
private def fd (b) : X.obj (face i b s) ⟶ X.obj (face i b t) :=
  delta (faceF i b ⋙ X) s t

omit [Linear ℚ C] in
private lemma fd_le (b) (h : s ≤ t) :
    fd i X s t b = sign s t • X.map (hom ((face_le ..).mpr ⟨le_rfl,h⟩)) :=
  delta_le (faceF i b ⋙ X) h

omit [Linear ℚ C] in
private lemma fd_zero (b) (h : ¬ Edge s t) : fd i X s t b = 0 :=
  delta_zero (faceF i b ⋙ X) h

private def flipBoth :
    ∀ s : Vtx n ⊕ Vtx n, (cone i X).cell s ≅ (tot X).cell (split i s)
  | .inl s => flip i X s
  | .inr _ => .refl _

omit [Linear ℚ C] in
private lemma flip_front :
    (orient i s • 𝟙 _) ≫ delta X (face i false s) (face i false t) =
      (-fd i X s t false) ≫ (orient i t • 𝟙 _) := by
  rw [zsmul_comp, Category.id_comp, comp_zsmul, Category.comp_id]
  by_cases e : Edge s t
  · rw [delta_le _ ((edge_same i false).mpr e).le, fd_le _ _ _ _ _ e.le,
      ← neg_smul, ← mul_smul, ← mul_smul, sign_false, mul_comm]
  rw [delta_zero _ (by rwa [edge_same]), fd_zero _ _ _ _ _ e, neg_zero,
    smul_zero, smul_zero]

omit [Linear ℚ C] in
private lemma flip_cross :
    (orient i s • 𝟙 _) ≫ delta X (face i false s) (face i true t) =
      col (fun t => X.obj (face i true t)) s (X.map (hom (face_step i s).edge.le)) t ≫ 𝟙 _ := by
  rw [Category.comp_id, zsmul_comp, Category.id_comp]
  obtain rfl | w := eq_or_ne s t
  · rw [delta_le _ (face_step i s).edge.le, sign_cross, ite_eq_left rfl,
      ← mul_smul, orient_sq, one_smul, col_eq]
  rw [delta_zero _ (by rwa [edge_cross]), col_ne _ w, smul_zero]

private lemma exists_iso : Nonempty (cone i X ≅ tot X) := by
  refine ⟨permIso _ _ (split i) ?_ (flipBoth i X) ?_⟩
  · rintro (s|s)
    · change (codim s : ℤ) + 1 = codim (face i false s)
      simp [codim_face]
    · change (codim s : ℤ) = codim (face i true s)
      simp [codim_face]
  · rintro (s|s) (t|t)
    · exact flip_front ..
    · exact flip_cross ..
    · change 𝟙 _ ≫ delta X (face i true s) (face i false t) = 0 ≫ (flip i X t).hom
      rw [zero_comp, Category.id_comp, delta_zero _ (not_edge_back i)]
    · change 𝟙 _ ≫ delta X (face i true s) (face i true t) = fd i X s t true ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
      by_cases e : Edge s t
      · rw [delta_le _ ((edge_same ..).mpr e).le, fd_le _ _ _ _ _ e.le, sign_true]
      rw [delta_zero _ (by rwa [edge_same]), fd_zero _ _ _ _ _ e]

/-- Splitting triangle along any axis. -/
theorem tri : ∃ g : _ ⟶ tot X,
    (cpx C).Tri ((totFunctor n C).map (whiskerRight (link i) X)) g := by
  obtain ⟨e⟩ := exists_iso i X
  exact ⟨_, _, tw.coneOf (totMap (whiskerRight (link i) X)), e, rfl, rfl⟩

end OAI.NumberTheory.Langlands.Cube
