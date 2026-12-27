module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# No overlap in the guarded pair

The two prescribed seams never have a point with positive depth in common,
since already the archimedean costs there would be infinite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

variable {P Q : Rx} {G : Pole}

open Guard

lemma Guards.no_overlap (h : Guards P Q G) (z : TimeAxis) (hp : 0 < P.seam z)
    (hq : 0 < Q.seam z) : False := by
  obtain ⟨F,h⟩ := h
  obtain ⟨v⟩ := (inferInstance : Nonempty (IPlace F))
  let x := F.resTime z
  have m : some x ∈ points (chart v x.g) :=
    Or.inr ⟨x, Or.inl rfl, rfl⟩
  have a : 0 < P.seam.down F x := h.left.seam.down_resTime z ▸ hp
  have b : 0 < Q.seam.down F x := h.right.seam.down_resTime z ▸ hq
  apply (lt_of_le_of_lt (h.bound (.infinite v)) ENNReal.ofReal_lt_top).not_ge
  refine le_iSup_of_le x.g ?_
  refine le_iSup₂_of_le _ m (le_iSup₂_of_le _ m (le_iSup₂_of_le a b ?_))
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
