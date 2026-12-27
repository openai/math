module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Pad.Fill

/-!
# Global readings of the grid
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common P2 Filter
open scoped Classical

variable {M : Dyad} {g : Pipe M} {I : Type} {R : Grid M Ω I}
variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

/-- Rectangular array of global readings. `S` is the power of the spacing line;
`j` is a jet order starting at zero; `u` indexes a basis column. -/
structure Scroll (g : Pipe M) (R : Grid M Ω I) where
  row (S : ℕ) (i : I) (j : ℕ) (u : g.P.HMon S) : Ω
  field : ∀ᶠ F : Level in atTop, ∀ S i j u, row S i j u ∈ F.toIntermediateField

/-- Compatibility of the readings with the disc frame.
In particular `row`, on mapping to any geometric venue,
has **simultaneous** bounds for both the pencil metric comparison and
the local Taylor rows. -/
def Scroll.Visible (s : Scroll g R) (e : Ω →+* K) (b : ℝ) (S : ℕ) : Prop :=
  ∃ l : g.Lens e b S, ∀ (D : Bud K) (i : I),
    ∃ γ η : K, ‖γ‖ = 1 ∧ ‖η‖ = ‖M.m * D.δ‖ ∧ ∀ (j : ℕ) (f),
      Pad.note D (R.map e) i j (l.view f) = γ * η^j * ∑ u, e (s.row S i j u) * f u

def Scroll.TrueReadings (s : Scroll g R) : Prop :=
  (∀ (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
    (e : Ω →+* K) b, 1 < b → Cap K b → ∀ᶠ S in atTop, s.Visible e b S) ∧
  ∀ᶠ p in cofinite, ∀ (e : Ω →+* Cp p) b, 1 ≤ b → ∀ S, s.Visible e b S

structure Pipe.Scored (g : Pipe M) : Prop extends g.Keyed where
  readings {I : Type} [Fintype I] (R : Grid M Ω I) : ∃ s : Scroll g R, s.TrueReadings

/-- Compass goal. -/
def Scores : Prop :=
  ∀ M, ∃ g : Pipe M, g.Scored

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
