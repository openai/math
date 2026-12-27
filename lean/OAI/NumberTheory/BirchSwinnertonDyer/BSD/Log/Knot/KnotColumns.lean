module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns

/-!
# External coordinates via knots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
open CategoryTheory Module

variable {R k V : Type*} [Ring R] [Field k] [Algebra k R] [AddCommGroup V] [Module k V]
  {S T W : Subring R}
  {X X' Y Y' U Z Z' A : Raw R}

open Proj

section
variable (K : Knot X Y Z) (K' : Knot X' Y' Z')

@[simp] theorem map_smul₂ (f : X ⟶ X') (g : Y ⟶ Y') (c : k) :
    K.map K' f (c • g) = c • K.map K' f g := by
  have : grid f (c • g) = c • grid f g :=
    Hom.ext_matrix (Matrix.ext fun _ _ => mul_smul_comm ..)
  simp [map,this]

theorem map_sum₂ (f : X ⟶ X') {ι : Type*} (s : Finset ι) (g : ι → (Y ⟶ Y')) :
    K.map K' f (∑ i ∈ s, g i) = ∑ i ∈ s, K.map K' f (g i) :=
  map_sum ({ toFun := K.map K' f, map_zero' := map_zero₂ .., map_add' := map_add₂ K K' f }
    : (Y ⟶ Y') →+ (Z ⟶ Z')) g s
end

namespace Tight

variable {K : Knot X Y Z} {L : Knot X U A}
    (hk : K.Tight) (hl : L.Tight) (hc : Cross S T W) (hx : X.over S)
    {D : Columns k V U Y} (hd : D.Over T)

/-- External columns on the right. -/
def columns (hk : K.Tight) (hl : L.Tight) (hc : Cross S T W) (hx : X.over S)
    (hd : D.Over T) : Columns k V A Z where
  col v := L.map K (𝟙 X) (D.col v)
  row u := K.map L (𝟙 X) (D.row u)
  col_row v u := by
    rw [hk.map_comp L L hc hx hx.id (hd.row u), Category.id_comp, D.col_row,
      map_smul₂, hl.map_id]
  span := by
    obtain ⟨ι,_,b,h⟩ := D.span
    refine ⟨ι, inferInstance, b, ?_⟩
    simp only [hl.map_comp K K hc hx hx.id (hd.col _), Category.id_comp]
    rw [← map_sum₂,h,hk.map_id]

@[simp] lemma columns_col (v) :
    (hk.columns hl hc hx hd).col v = L.map K (𝟙 X) (D.col v) := rfl

@[simp] lemma columns_row (u) :
    (hk.columns hl hc hx hd).row u = K.map L (𝟙 X) (D.row u) := rfl

include hk hl hc hx hd

/-- The knot K is determined by its row maps. -/
theorem ext_row {K' : Knot X Y Z} (hk' : K'.Tight)
    (e : ∀ u, K.map L (𝟙 X) (D.row u) = K'.map L (𝟙 X) (D.row u)) :
    K = K' :=
  hk.ext hk' <| (hk.columns hl hc hx hd).row_ext <| fun u => by
    rw [columns_row, hk.hom_map L hc hx _ (hd.row u), e,
      hk'.hom_map L hc hx _ (hd.row u)]

end Tight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
