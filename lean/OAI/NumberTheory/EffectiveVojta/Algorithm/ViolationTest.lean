module

public import OAI.NumberTheory.EffectiveVojta.ProofSearchAlgorithms
public import OAI.NumberTheory.EffectiveVojta.HeightTest
public import OAI.NumberTheory.EffectiveVojta.ContactCosts

/-!
# Violations of the height inequality

The predicate `Bad` compares real heights and contact costs over a number field.
It uses an absolute degree bound and the discriminant of that field. The proof
search needs no decision procedure for the real inequality.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

/-- Context for search. -/
structure World where
  F : Type
  [field : Field F]
  [nf : NumberField F]
  β : F
  xs : List F
  slack : ℕ

attribute [instance] World.field World.nf

instance : Nonempty World :=
  ⟨{ F := ℚ, β := 0, xs := [], slack := 0 }⟩

/--
Violation at readings of patch recipes and given amount of slack,
with degree bound. The cut solver will also test that:

* β is root of the number field polynomial;
* xs satisfies patch equations at β.

We only need the search to rule out Bad off its returned cut and
with enough slack.
-/
def Bad (w : World) (r : Packet) (params : Params) : Prop :=
  Module.finrank ℚ w.F ≤ params.1.1 ∧
  ∃ k a c : ℝ,
    HeightReading r.1 w.β w.xs k ∧
    HeightReading r.2.1 w.β w.xs a ∧
    ContactReading r.2.2 w.β w.xs c ∧
    ¬ k ≤ c + OAI.NumberTheory.Vojta.normalizedLogDiscriminant w.F + (params.1.2.val : ℝ) * a + budget params.2 w.slack

end OAI.NumberTheory.EffectiveVojta.Algorithm
