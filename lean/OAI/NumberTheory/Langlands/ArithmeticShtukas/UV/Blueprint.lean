module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Promo
public import OAI.NumberTheory.Langlands.Mask.Tiny

/-!
# UV ledger allowances

Reservation contract. A test bench will want a finite list of poses which
can be chosen *before* visiting late stations, with a guaranteed fraction
of each cell's size captured by their rectangular test. One contract
suffices for all tolerances, masks and widths, though the stations to
which each list applies may vary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications _root_.Filter
open PIT Supply Cuisine Tide Anchor Origin

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

variable {U : UFrame I} {L : Lamps M} {T : Theme I}
variable {o : Origin l a} {t : Stereo.Twin} {σ : Strait t}

/-- Two fleets at a station. -/
structure StripPair (l : S.Scope p) (U : UFrame I) (L : Lamps M) where
  x : Fleet l U L
  y : Fleet l U L

/-- Finite selections at given widths, tolerance, mask and depth threshold. -/
structure Blueprint (l : S.Scope p) where
  approves (x y : Qty) (ε : ℝ) (Ω : Plaque S) (D : Finset (Pose l × Pose l)) (n : ℝ) : Prop

def Blueprint.Good (o : Origin l a) (σ : Strait t) (B : Blueprint l) : Prop :=
  ∀ ⦃x y ε⦄, σ.left.Wide x → σ.right.Wide y → 0 < ε →
    ∀ᶠ Ω in Mask.tiny, ∃ D, (∀ i ∈ D, o.Offer Ω i.1 i.2) ∧
      ∃ n : ℝ, 0 < n ∧ B.approves x y ε Ω D n


/-- Lower inequality for every test. -/
def StripPair.BaseAt (o : Origin l a) (σ : Strait t) (m : T.Records)
    (P : StripPair l U L) (r : Recipe U L (Plaque S)) : Prop :=
  ∀ ⦃x A y B x' m₁ k y' m₂ n z' m₃ c⦄, σ.left.Wide x → σ.right.Wide y →
    Swell M (m.station U t.fx) x A x' m₁ k →
    Swell M (m.station U t.fy) y B y' m₂ n →
    Swell M (m.station U t.face) (x+y) (A.mul B) z' m₃ c →
      Base o P.x P.y r x y A B

/-- Captured size from tested pairs at this depth. -/
def Blueprint.Quota (o : Origin l a) (σ : Strait t) (m : T.Records)
    (fee : Qty → Plaque S → ℝ)
    (P : StripPair l U L) (b : Blueprint l) (h : ℝ) : Prop :=
  ∀ ⦃x A y B x' m₁ k y' m₂ n z' m₃ c⦄, σ.left.Wide x → σ.right.Wide y →
    Swell M (m.station U t.fx) x A x' m₁ k →
    Swell M (m.station U t.fy) y B y' m₂ n →
    Swell M (m.station U t.face) (x+y) (A.mul B) z' m₃ c →
    ∀ ⦃ε Ω D d⦄, b.approves x y ε Ω D d → d ≤ h →
      Numeric o P.x P.y x y A B D ((1-ε)*c*fee (x+y) Ω)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
