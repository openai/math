module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomSpace

/-!
# Representing magnified arrays
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter

variable [Zoom] {S : Space} {k : ℕ}

/-- The family X represents x. Only depends on the germ. -/
def Cut.ZRep (x : Cut (zoom S k)) (X : ZIdx → Cut S) : Prop :=
  ∃ t : Cut (zSeq S), x = t.map (zCls k) ∧
    (fun i => t.map (RawPP.proj _ i)) =ᶠ[thinU.f] X

namespace Cut.ZRep

variable {x : Cut (zoom S k)} {X Y : ZIdx → Cut S}

lemma congr (h : x.ZRep X) (e : X =ᶠ[thinU.f] Y) : x.ZRep Y :=
  h.imp fun _ h => ⟨h.1, h.2.trans e⟩

lemma of_map (k : ℕ) (t : Cut (zSeq S)) :
    (t.map (zCls k)).ZRep (fun i => t.map (RawPP.proj _ i)) :=
  ⟨t, rfl, .refl _ _⟩

end Cut.ZRep

structure Ivl.ZRep (i : Ivl (zoom S k)) (I : ZIdx → Ivl S) : Prop where
  lo : i.lo.ZRep (fun j => (I j).lo)
  hi : i.hi.ZRep (fun j => (I j).hi)

namespace Ivl.ZRep

lemma congr {i : Ivl (zoom S k)} {I J : ZIdx → Ivl S}
    (h : i.ZRep I) (e : I =ᶠ[thinU.f] J) : i.ZRep J where
  lo := h.lo.congr (e.mono fun _ => congrArg Ivl.lo)
  hi := h.hi.congr (e.mono fun _ => congrArg Ivl.hi)

end Ivl.ZRep

/-- Magnified class of a family of cuts. Requires fixed finite keys almost everywhere. -/
def zCut (k : ℕ) (X : ZIdx → Cut S) : Cut (zoom S k) := by
  classical
  exact if h : ∃ x : Cut (zoom S k), x.ZRep X then h.choose else ⊥

/-- Magnified class of a family of intervals. Requires fixed finite keys almost everywhere. -/
def zIvl (k : ℕ) (I : ZIdx → Ivl S) : Ivl (zoom S k) := by
  classical
  exact if h : ∃ i : Ivl (zoom S k), i.ZRep I then h.choose else default

lemma Cut.ZRep.of_exists {X : ZIdx → Cut S} (h : ∃ x : Cut (zoom S k), x.ZRep X) :
    (zCut k X).ZRep X := by
  rw [zCut, dite_eq_left h]
  exact h.choose_spec

lemma Ivl.ZRep.of_exists {I : ZIdx → Ivl S} (h : ∃ i : Ivl (zoom S k), i.ZRep I) :
    (zIvl k I).ZRep I := by
  rw [zIvl, dite_eq_left h]
  exact h.choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
