module

public import OAI.NumberTheory.Langlands.AG.Dormant.Effect
import OAI.NumberTheory.Langlands.AG.Dormant.Quotient
import OAI.NumberTheory.Langlands.AG.KoszETensor

/-! # Calibration on lines and slices -/

public section
namespace OAI.NumberTheory.Langlands.AG.Dormant

universe u
variable {k : Type} [Field k]

lemma slice_full {X : Space k} {G : GD X} (L : ELine G) (s : EStamp G)
    {t} (h : Set.univ ⊆ t) (e : s.supp ⊆ t) :
    WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s e) =
      WK.enlarge h (WK.LE L) - WK.enlarge h (WK.LE (L.mul s.L)) := by
  obtain rfl := h.antisymm (Set.subset_univ _)
  rw [WK.koszE_univ,map_sub,WK.mul_one,← WK.LE_mul]
  simp [WK.LE]

variable [CladAPI k] [DressAPI k] [EulerAPI k] [TriangleAPI.{max 1 u} k]
  {C : Clock.{u} k} [Forge C] [Confluent C] (i : C.I)

lemma effect_line (h : i.room.Full) {L} (a : Seen i.atAge L) :
    effect i (WK.enlarge h (WK.LE L)) = shade i (i.atAge.price L) := by
  obtain ⟨P,r,e⟩ := EulerAPI.line i.room h L
  rw [← e]
  exact bare_effect r (.band (.line h a (.refl _)))

lemma effect_slice (g : i.room.Full ∨ i.room.Thin i.room.cap)
    {L} (a : Seen i.atAge L) {s : EStamp i.room.gd}
    (b : Seen i.atAge s.L) (h : s.supp ⊆ i.room.cap) :
    effect i (WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s h)) =
      shade i (i.atAge.price L - i.atAge.price (L.mul s.L)) := by
  rcases g with f | t
  · rw [slice_full _ _ f,map_sub,effect_line _ _ a,effect_line _ _ (a.mul b),map_sub]
  · obtain ⟨d,u,v⟩ := t.mono h
    obtain ⟨M,m⟩ : ∃ M, Slice M L s := quotient _
    obtain ⟨P,r,e⟩ := EulerAPI.slice i.room L s h u v m
    rw [← e]
    exact bare_effect r (.band (.slice ⟨b,h,t.mono h⟩ a m))

end OAI.NumberTheory.Langlands.AG.Dormant
