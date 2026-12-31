module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Gated
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone

/-!
# Circuit action fixes divisor cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open BlochKato.Square Mark

theorem Supports.map_gate {S : Space} [Gated S] {s} {x : Cut S}
    (h : Supports s x) (hs : Local s) (c : Circuit) (hc : Moves sᶜ c) :
    x.map (Gated.gate c) = x := by
  obtain ⟨_,_,_,rfl,_,hp⟩ := h.exists_place hs
  rw [Cut.map_place, Gated.local_gate hs hp c hc]

theorem Pack.not_isMarker (p : Pack) : ¬IsMarker p.wire.tag := by simp [IsMarker, tag]

theorem Pack.moves (p : Pack) (c : Circuit) : Moves {p.wire}ᶜ c := by
  have := subsingleton_alpha p.not_isMarker
  have h : ∀ x y, Agree ({p.wire}ᶜ)ᶜ x y := by
    intro x y w hw
    simp at hw
    subst w
    exact Subsingleton.elim _ _
  exact ⟨fun x => h _ _, fun x y g => (g.eq (h _ _)) ▸ Agree.refl _ _⟩

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

@[simp]
theorem Slots.Divisor.map_gate [Gated S] {A : Slots G ι S} (D : A.Divisor)
    (P : Chart G ι) (c : Circuit) : (D P).map (Gated.gate c) = D P :=
  (D.supports P).map_gate (.of_finite (Set.finite_singleton _)) c (P.pack.moves c)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
