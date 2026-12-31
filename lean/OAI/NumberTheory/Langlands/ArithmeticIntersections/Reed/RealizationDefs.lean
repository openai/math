module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MorphP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousIndex
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.Score.Positive

/-!
# Ramps and weights

Paper 1 scalar "sheet" of the pairing argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Mixed

/-- Slot and index families of cuts over a Galois field,
at a single width, in an abstract ranked lattice. -/
structure Reed (K : GField) (L : Type*) where
  slot : Profile K.G → L
  index : Ix → L

namespace Reed

variable {K : GField} {L : Type*}

section
variable [CompleteLattice L] [Ranked L]

/-- Rank and join rules (positive widths). -/
structure Valid (D : Reed K L) (r w : ℝ) : Prop extends MorphP D.slot w where
  rank_top : rk (⊤ : L) = r * w
  index_rank {i : Ix} : 0 ≤ i → rk (D.index i) = r * min w i.degree
  index_sup {i j : Ix} : 0 ≤ i → 0 ≤ j → D.index (i ⊔ j) = D.index i ⊔ D.index j

/-- Optionally the slot rules extend beyond step profiles. -/
structure Full (D : Reed K L) (r w : ℝ) : Prop extends D.Valid r w where
  slot_rank (f) : rk (D.slot f) = r * min w f.mass
  slot_sup (f g) : D.slot (f ⊔ g) = D.slot f ⊔ D.slot g

end

section
variable {M : Type*}

/-- Compatibility along width decrements and other projections.
The index `i` should be nonnegative. -/
structure Steps (D : Reed K L) (D' : Reed K M) (i : Ix) (q : L → M) : Prop where
  slot {f : Profile K.G} : f.Step → q (D.slot f) = D'.slot f
  index {j : Ix} : 0 ≤ j → q (D.index (i + j)) = D'.index j

/-- Project both families. -/
def project (D : Reed K L) (i : Ix) (q : L → M) : Reed K M where
  slot f := q (D.slot f)
  index j := q (D.index (i + j))

end

section
variable [CompleteLattice L]

/-- Unit duration, proportional thickness ramp score. -/
def ramp (D : Reed K L) (f : Profile K.G) : Score L :=
  .ofPositive fun s => D.slot ((1-s).toNNReal • f)

/-- Single-prime index score; nominal index at score s is `max (t-s) 0`. -/
def weight (D : Reed K L) (p : Nat.Primes) (t : ℝ) : Score L :=
  .ofPositive fun s => D.index (Finsupp.single p (max (t-s) 0))

/-- General thickness ramp score. For `f` bounded by a multiple of `g`. -/
def taper (D : Reed K L) (f g : Profile K.G) : Score L :=
  .ofPositive fun s => D.slot (f - s.toNNReal • g)

end

end Reed

namespace Reed

variable {K : GField} {L M : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

/-- Existence of paired scores. -/
structure Admits (D : Reed K L) (P : ScorePair L M) : Prop where
  ramp {f : Profile K.G} : f.Step → ∃ y, P.rel (D.ramp f) y
  weight (p t) : ∃ y, P.rel (D.weight p t) y

/-- Pairing of the canonical scores at a common width. -/
structure Sync (D : Reed K L) (E : Reed K M) (P : ScorePair L M) : Prop where
  ramp {f : Profile K.G} : f.Step → P.rel (D.ramp f) (E.ramp f)
  weight (p t) : P.rel (D.weight p t) (E.weight p t)

end Reed

end OAI.NumberTheory.Langlands.ArithmeticIntersections
