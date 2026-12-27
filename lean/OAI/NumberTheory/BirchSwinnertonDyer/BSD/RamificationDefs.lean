module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Higher ramification groups at a finite place

For number fields we use the usual lower and upper numbering, as subgroups
of the *global* Galois group. We extend the upper numbering on `(-1, ∞)`
to all real indices by returning inertia at *every* nonpositive index;
in particular we use no decomposition-group step here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Herbrand

variable {G : Type*} [Group G]

/-- The upper index corresponding to lower index `i ≥ 0`. -/
def phi (lower : ℕ → Subgroup G) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (Nat.card (lower (j+1)) : ℝ) / Nat.card (lower 0)

/-- Change from lower to upper numbering: take the first lower index
whose associated upper index is at least `r`. -/
def upper (lower : ℕ → Subgroup G) (r : ℝ) :=
  lower (sInf {i | r ≤ phi lower i})

end BSD.Common.Herbrand

namespace BSD.FPlace

variable {F : Type} [Field F] [NumberField F] [Places F]
variable (K : Type) [Field K] [Algebra K F]

/-- `i`-th lower ramification group, via the congruence modulo
`w.asIdeal ^ (i+1)` on the global ring of integers. -/
def lower (w : FPlace F) (i : ℕ) : Subgroup Gal(F/K) :=
  (w.asIdeal ^ (i+1)).inertia _

/-- Upper ramification group; at all nonpositive indices we take inertia. -/
def upper (w : FPlace F) (r : ℝ) : Subgroup Gal(F/K) :=
  Common.Herbrand.upper (w.lower K) r

end BSD.FPlace

end OAI.NumberTheory.BirchSwinnertonDyer
