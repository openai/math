module

public import OAI.Geometry.PlaneColoring.PipesDefinitions
public import OAI.Geometry.PlaneColoring.Cover.AdjacentReadings
public import OAI.Geometry.PlaneColoring.Cover.SeamPinning
public import OAI.Geometry.PlaneColoring.Fan.ColorSetSemantics

/-!
# The cyclic order on a crown
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Pipes.Score

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

variable {H : Cover} {x : ℂ} {a b c : Color} {s : Score H}

lemma next.crown (h : s.next x a b) : H.Crown x := by
  obtain ⟨hx,-⟩ := h; exact hx

lemma next.edge (h : s.next x a b) : H.Edge x a b := by
  obtain ⟨hx,i,rfl,rfl⟩ := h; exact (s.sectors x hx).edge i

lemma next_at_color (s : Score H) (hx : H.Crown x) (i : ℤ) :
    s.next x ((s.sectors x hx).color i) ((s.sectors x hx).color (i+1)) :=
  ⟨hx,i,rfl,rfl⟩

lemma next.unique (h : s.next x a b) (h' : s.next x a c) : b = c := by
  obtain ⟨hx,i,rfl,rfl⟩ := h
  obtain ⟨_,j,eq,rfl⟩ := h'
  exact (s.sectors x hx).eq_iff.mpr (((s.sectors x hx).eq_iff.mp eq.symm).add_right 1)

lemma next.unique_pred (h : s.next x a b) (h' : s.next x c b) : a = c := by
  obtain ⟨hx,i,rfl,rfl⟩ := h
  obtain ⟨_,j,rfl,eq⟩ := h'
  let S := s.sectors x hx
  exact S.eq_iff.mpr (by simpa using ((S.eq_iff.mp eq.symm).add_right (-1)))

lemma next.anti (h : s.next x a b) : ¬ s.next x b a := by
  obtain ⟨hx,i,rfl,rfl⟩ := h
  intro h'
  let S := s.sectors x hx
  have h := S.eq_iff.mp (h'.unique (s.next_at_color hx (i+1)))
  change i ≡ i+1+1 [ZMOD S.n] at h
  rcases S.card with e|e <;> rw [e, Int.ModEq] at h <;> omega

variable (s : Score H)

lemma exists_next (hx : H.Crown x) (ha : a ∈ H.M x) : ∃ b, s.next x a b := by
  obtain ⟨i,rfl⟩ := (s.sectors x hx).mem_iff.mp ha
  exact ⟨_,s.next_at_color hx i⟩

lemma exists_prev (hx : H.Crown x) (ha : a ∈ H.M x) : ∃ b, s.next x b a := by
  obtain ⟨i,rfl⟩ := (s.sectors x hx).mem_iff.mp ha
  exact ⟨_,by simpa using s.next_at_color hx (i-1)⟩

lemma orient (hx : H.Crown x) (he : H.Edge x a b) : s.next x a b ∨ s.next x b a := by
  let S := s.sectors x hx
  obtain ⟨i,e⟩ := S.edge_iff.mp he
  have h : PairHas {a,b} (fun a b => s.next x a b ∨ s.next x b a) :=
    ⟨_,_,(S.edge i).ne,e,.inl (s.next_at_color hx i)⟩
  exact h.get (fun _ _ => Or.symm) rfl

end OAI.Geometry.PlaneColoring.Pipes.Score
