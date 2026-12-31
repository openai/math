module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Drench

/-!
Exchange target: compensate width loss and preserve all lattice ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {R : Rates K}

class Mirror (R : Rates K) : Prop where
  compensation {L : Type} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
    {W : Box (Pole K) → L} {t : Weight} (h : Price (coin R) t W) {i j} (ne : i ≠ j)
    {p} (hs : Hush R p) :
    ∃ B, drift B = loss i j p ∧ Twin W (fun C => soak W i j p (B+C))

variable {L : Type} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

variable [Mirror R] {p : Seam K}

namespace Price

/-- Subtraction stays sharp. -/
theorem soaked (h : Price (coin R) t W) (ne : i ≠ j) (hs : Hush R p) :
    Price (coin R) (t.drench i j p) (soak W i j p) := by
  obtain ⟨B, eq, tw⟩ := Mirror.compensation h ne hs
  have sh := (h.twin tw).shift (-B)
  unfold Weight.atBox at sh
  simpa only [map_neg, eq, add_neg_cancel_left] using! sh

/-- Model pair for recuperation. -/
theorem model (h : Price (coin R) t W) (ne : i ≠ j) (hs : Hush R p) :
    ∃ V : Box (Pole K) → L, Price (coin R) (t.lift (loss i j p)) V ∧
      Twin (soak V i j p) W := by
  obtain ⟨B, eq, tw⟩ := Mirror.compensation h ne hs
  rw [← eq]
  refine ⟨_, h.shift B, ?_⟩
  have e : soak (fun C => W (B+C)) i j p = fun C => soak W i j p (B+C) :=
    funext (fun _ => sieve_add ..)
  rw [e]
  exact fun term => (tw term).symm

end Price

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
