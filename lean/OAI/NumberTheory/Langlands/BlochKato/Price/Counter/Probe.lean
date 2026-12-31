module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Ladder
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Deck

/-!
# Interface for probing with independent environments

Here D is a large pre-room (no price assumed), admitting an
environment z that probes all independent-column powers. For each n,
we'll read degree n entirely on supply classes. Multilinear extraction
can amplify by a positive integer: the factor is a tag multiplicity,
not a field scalar, harmless for side deals and their cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I}
variable (C D : Pre (o k) k (p : Set I)) (t : Test k I)

/-- On nth powers the reading returns independent-column words;
on all other powers it returns zero. -/
def Reads (ext : C.Hom D) (z : ℕ → D.V) (n r : ℕ)
    (read : D.Doc Unit →+ C.Doc (Jobs n)) (P : Pencil k I) :=
  ∀ (m : ℕ) (x : C.Doc Unit),
    read (D.bill (D.eval P z) ^ m * push ext x) =
      if m = n then Nat.cast r * (deck C P n * fan C _ x) else 0

def ProbeAPI : Prop :=
  ∀ {k I : Type} [NormedField k] [IsUltrametricDist k] {p : Finset I},
    p.Nonempty → ∀ (C : Pre (o k) k (p : Set I)) (t : Test k I), t.On p →
      ∃ (D : Pre (o k) k (p : Set I)) (ext : C.Hom D) (z : ℕ → D.V),
        ∀ n, ∃ (r : ℕ) (read : D.Doc Unit →+ C.Doc (Jobs n)),
          0 < r ∧ Monotone read ∧ Reads C D ext z n r read t.P ∧
          Reads C D ext z n r read t.Q ∧
          Draws C D read

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
