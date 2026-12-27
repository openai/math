module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBounds

/-!
# Truncating an anchor cover
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- A seam covering two anchors continues to do so on a compact
sub-seam. -/
lemma Seam.compact_covers {s : Seam} {A B : Pole} (hs : 0 ≤ s) (h : s.Covers A B) :
    ∃ t : Seam, 0 ≤ t ∧ t ≤ s ∧ t.Compact ∧ t.Covers A B := by
  obtain ⟨x,hx⟩ := A.exists_boundedBy
  obtain ⟨y,hy⟩ := B.exists_boundedBy
  refine ⟨s.cut (x+y), cut_nonneg hs _, cut_le hs _, cut_compact .., h.left, h.right, ?_⟩
  intro u v hu hv
  have hu' : |u.t| ≤ x := hx.size ((Pole.thick_pos _ _).mp hu).ne'
  have hv' : |v.t| ≤ y := hy.size ((Pole.thick_pos _ _).mp hv).ne'
  have hm : |(u/v).t| ≤ x+y := by
    simpa using (abs_sub _ _).trans (add_le_add hu' hv')
  change _ ≤ _ * s.cut (x+y) (u/v)
  rw [cut_eq s hm]
  exact h.bound u v hu hv

lemma edge_covers {P : Type*} [AddCommGroup P] [PartialOrder P] [HasOrdinary P]
    {a b : P} {s : Seam} (hs : 0 ≤ s) (h : covers a b s) :
    ∃ t, 0 ≤ t ∧ t ≤ s ∧ edge t ∧ covers a b t := by
  rcases h with ⟨A,B,rfl,rfl,l,r,c⟩
  obtain ⟨t,i,j,k,m⟩ := Seam.compact_covers hs c
  exact ⟨t,i,j,k,A,B,rfl,rfl,l,r,m⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
