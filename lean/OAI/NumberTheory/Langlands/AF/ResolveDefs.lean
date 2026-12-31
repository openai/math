module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AbelConcrete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D E : Ac} [Abel D]

namespace AF

/--
`i` identifies `C` with a full subcategory of `D` closed under subobjects and supplying covers
of all objects. Equivalently, viewing `C` as a regular category, exhibits its exact completion.
-/
structure Resolves (i : AF C D) : Prop where
  full : i.Full
  faithful : i.Faithful
  sub {X : C} {Y : D} (g : Mor Y (i X)) : g.Monic → ∃ Z, Nonempty (IsoA (i Z) Y)
  cover (Y : D) : ∃ (X : C) (f : Mor (i X) Y), f.Epic

variable [Abel E]

/-- Criterion for right-exact extension along `i`: takes short exact sequences
(test after `i`) to right exact sequences. -/
def RelRightExact (i : AF C D) (F : AF C E) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA (i.map f) (i.map g) →
    ExactA (F.map f) (F.map g) ∧ (F.map g).Epic

/-- Criterion for exact extension: as above, and preserves all monos. -/
structure RelExact (i : AF C D) (F : AF C E) : Prop where
  rightExact : RelRightExact i F
  mono : ∀ ⦃X Y⦄ ⦃f : Mor X Y⦄, (i.map f).Monic → (F.map f).Monic

/-- Criterion for extension of an additive invariant. -/
def RelAdditive (i : AF C D) {G : Type*} [AddCommGroup G] (φ : C → G) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
    ShortExactA (i.map f) (i.map g) → φ Y = φ X + φ Z

end AF
end OAI.NumberTheory.Langlands
