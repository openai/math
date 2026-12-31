module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Cofinal timers

A `CoTimer e e' K` hypothesis says that at the slot with cuts K,
deep tails in e' are deep in e. Extract CapSeen and CapTo.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D} {e e' : ℝ →+o D} {K L : Set D} {d : D}

theorem Covers.insert (h : F.Covers K L) (c : D) :
    F.Covers (insert c K) (insert c L) := by
  apply ofGuards
  rintro a (rfl|ha) nn
  · exact F.guard_mem (Set.mem_insert ..) nn
  · exact (h.trans (F.covers_subset (Set.subset_insert ..))).guard (F.guard_mem ha nn)

theorem Covers.panes (h : F.Covers K L) (S) (t) :
    F.Covers (panes S K t) (panes S L t) := by
  induction S with
  | nil => exact h
  | cons e S ih => exact ih.insert (e t)

theorem Covers.capTo (h : F.Covers K L) (S) (d) :
    F.CapTo S K d S L d :=
  ⟨le_rfl, fun t ht => ⟨t, ht, (h.panes S t).to _⟩⟩

def CoTimer (F : Fabric R D) (e e' : ℝ →+o D) (K : Set D) : Prop :=
  ∀ t, 0 ≤ t → ∃ u, 0 ≤ u ∧ F.Guard (insert (e t) K) (e' u)

namespace CoTimer

lemma restrict (h : F.CoTimer e e' K) (k : F.Covers K L) :
    F.CoTimer e e' L :=
  fun t ht =>
    let ⟨u, hu, hg⟩ := h t ht
    ⟨u, hu, (k.insert _).guard hg⟩

lemma refl (F : Fabric R D) (e : ℝ →+o D) (K : Set D) : F.CoTimer e e K :=
  fun t ht => ⟨t, ht, F.guard_mem (Set.mem_insert ..) (map_nonneg _ ht)⟩

lemma step (h : F.CoTimer e e' K) (t) (ht : 0 ≤ t) :
    ∃ u, 0 ≤ u ∧ F.Covers (insert (e' u) K) (insert (e t) K) := by
  obtain ⟨u, hu, hg⟩ := h t ht
  refine ⟨u, hu, Covers.ofGuards ?_⟩
  rintro a (rfl | ha) nn
  · exact hg
  · exact F.guard_mem (Set.mem_insert_of_mem _ ha) nn

lemma trans {e''} (h : F.CoTimer e e' K) (h' : F.CoTimer e' e'' K) :
    F.CoTimer e e'' K := by
  intro t ht
  obtain ⟨u, hu, hg⟩ := h.step t ht
  obtain ⟨v, hv, hg'⟩ := h' u hu
  exact ⟨v, hv, hg.guard hg'⟩

lemma capTo (h : F.CoTimer e e' K) (d) :
    F.CapTo [e'] K d [e] K d :=
  ⟨le_rfl, fun t ht =>
    let ⟨u, hu, hg⟩ := h.step t ht
    ⟨u, hu, hg.to d⟩⟩

lemma seen (h : F.CoTimer e e' K) (s : F.Seen e K d) :
    F.Seen e' K d := by
  obtain ⟨t, ht, het⟩ := s
  obtain ⟨u, hu, hg⟩ := h t ht
  refine ⟨u, hu, (hg.le _).trans ?_⟩
  rw [sub_add_cancel,F.den_insert (map_nonneg _ ht)]
  exact sup_le het le_rfl

lemma cap_seen (h : F.CoTimer e e' K) (d) :
    F.CapSeen e' [e] K d :=
  fun t ht =>
    let ⟨u, hu, hg⟩ := h t ht
    ⟨u, hu, by simpa [panes] using hg.le (d-e' u)⟩

lemma capSeen (h : F.CoTimer e e' K) {S} (s : F.CapSeen e S K d) :
    F.CapSeen e' S K d :=
  fun t ht => (h.restrict (F.covers_subset (subset_panes ..))).seen (s t ht)

end CoTimer

variable [IsOrderedAddMonoid D]

lemma CapTo.map_bij {S T} {c}
    (h : F.CapTo S K d T L c) (g : F.CapTo T L c S K d) :
    Bijective h.map.f :=
  ⟨LeftInverse.injective (g := g.map.f) (fun _ => by rw [map_trans,map_self]),
    fun y => ⟨g.map.f y, by rw [map_trans,map_self]⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
