module

public import OAI.NumberTheory.Langlands.DG.DGShrink
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Stable full subcategories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

namespace DGCat

variable (D : DGCat)

theorem stable_full [Stable D] {P : D.Obj → Prop}
    (h : D.triCat.Stable P) : Stable (D.full P) := by
  refine D.stable_reindex _ ?_ ?_ ?_
  · obtain ⟨X,hX⟩ := Stable.zero (C := D)
    have z : IsZero X := (IsZero.iff_id_eq_zero X).mpr (by
      have : D.zid X = 0 := Subtype.ext hX
      rw [←π_zid, this, map_zero])
    exact ⟨⟨X,h.via_zero z⟩, hX⟩
  · intro X n
    exact ⟨⟨_, ((D.shift X.1 n).stable_iff h).mpr X.2⟩, rfl⟩
  · intro X Y f
    exact ⟨⟨_, h.right ⟨_, _, (D.cone f).tri⟩ X.2 Y.2⟩, rfl⟩

theorem ι_qff (P : D.Obj → Prop) : (D.ι P).QFF := D.reindex_qff _

end DGCat

theorem Diag.factor_full {D : DGCat} (P : D.Obj → Prop)
    {K : Shape} (X : Diag K D) (h : ∀ i, P (X.ob i)) :
    ∃ Y, ((D.ι P).post K).obj Y = X :=
  Diag.factor_reindex _ X (fun i => ⟨⟨_,h i⟩,rfl⟩)

end OAI.NumberTheory.Langlands.DG
