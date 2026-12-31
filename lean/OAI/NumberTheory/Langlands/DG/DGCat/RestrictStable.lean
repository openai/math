module

public import OAI.NumberTheory.Langlands.DG.DGCat.Reindex
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.DG.DGShrink
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Restriction to stable object classes
-/

public section

namespace OAI.NumberTheory.Langlands.DG.DGCat

open CategoryTheory Limits

theorem stable_restrict (C : DGCat) [Stable C] {P : C.Obj → Prop}
    (h : C.triCat.Stable P) : Stable (C.reindex (Subtype.val (p := P))) := by
  apply stable_reindex
  · obtain ⟨X,z⟩ := Stable.zero (C := C)
    refine ⟨⟨X,h.via_zero ((IsZero.iff_id_eq_zero X).mpr ?_)⟩,z⟩
    have : C.zid X = 0 := Subtype.ext z
    rw [← π_zid, this, map_zero]
  · exact fun X n => ⟨⟨_,((C.shift X n).stable_iff h).mpr X.2⟩, rfl⟩
  · exact fun X Y f => ⟨⟨_,h.right ⟨_,_,(C.cone f).tri⟩ X.2 Y.2⟩, rfl⟩

end OAI.NumberTheory.Langlands.DG.DGCat
