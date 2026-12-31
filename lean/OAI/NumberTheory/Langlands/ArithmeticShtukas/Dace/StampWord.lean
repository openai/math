module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
# Stamp words across disjoint slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply


variable {F G : Face} {s : ℕ}

lemma name_union (h : Disjoint F.slots G.slots) (hs : s ∈ F.slots) :
    Face.name (F ∪ G) s = F.name s := by
  have v (k : ℕ) : (s,k) ∉ G :=
    fun m => Finset.disjoint_left.mp h hs (Face.slot_mem m)
  have w := Face.mem_slots.mp hs
  have u : ∃ k, (s,k) ∈ F ∪ G := w.imp fun _ => Finset.mem_union_left _
  rw [Face.name, Face.name, dite_eq_left u, dite_eq_left w]
  apply le_antisymm
  · exact Nat.find_min' u (Finset.mem_union_left _ (Nat.find_spec w))
  · exact Nat.find_min' w ((Finset.mem_union.mp (Nat.find_spec u)).resolve_right (v _))


lemma last_disjoint (l : Lane) (h : Disjoint F.slots G.slots) :
    Disjoint (l.last F).word (l.last G).word := by
  unfold Marker.word
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp ht'
  obtain rfl : u = s := congrArg Token.slot e
  exact Finset.disjoint_left.mp h hs hu

private lemma last_image (l : Lane) (h : Disjoint F.slots G.slots) :
    F.slots.image (l.last (F ∪ G)).token = (l.last F).word := by
  refine Finset.image_congr fun s hs => ?_
  simp [Lane.last, Lane.marker, Marker.token, name_union h hs]

lemma last_union (l : Lane) (h : Disjoint F.slots G.slots) :
    (l.last (F ∪ G)).word = (l.last F).word ∪ (l.last G).word := by
  have sl : (l.last (F ∪ G)).slots = F.slots ∪ G.slots := Finset.image_union _ _
  rw [Marker.word, sl, Finset.image_union, last_image l h, Finset.union_comm F, last_image l h.symm]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
