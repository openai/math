module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered

/-!
# Variable rectangle for a RAMPA trial
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Gait.Desk

/-- Letting a desk vary over given baseline and stamp-place set. -/
structure Plays (d : Desk K) (D : Cadre K) (S : Finset (Place ℚ)) : Prop extends d.Valid where
  b : d.b = D.b
  seats : d.S = S

theorem fresh (d : Desk K) (h : Rendered d.b) (s : Finset ℕ) :
    ∃ x ∉ s, d.b x = 1 ∧ d.v x = 0 := by
  obtain ⟨x,hx,n⟩ := h.one.exists_notMem_finset (s ∪ d.v.support)
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at n
  exact ⟨x,n.1,hx,n.2⟩

end Gait.Desk

abbrev Studio.Cadre.baseline (D : Cadre K) (S : Finset (Place ℚ)) : Gait.Desk K :=
  ⟨D.b,S,0⟩

theorem Studio.Cadre.baseline_plays (D : Cadre K) {S : Finset (Place ℚ)}
    (h : (Gait.window S).Nonempty) : (D.baseline S).Plays D S where
  warm x := by simpa [Gait.Desk.width,baseline] using D.pos x
  openWindow := h
  b := rfl
  seats := rfl

end OAI.NumberTheory.Langlands.BlochKato.TP
