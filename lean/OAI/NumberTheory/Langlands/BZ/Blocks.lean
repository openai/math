module

public import OAI.NumberTheory.Langlands.BZ.Segment
public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.BZ.Occurs

/-!
# Cuspidal support and Langlands classification data

These are definitions, made via their characterizing properties
so as not to depend on the actual proofs of existence or uniqueness.

Conventions: blocks are segments. The irrep with a single such block
is a generalized Steinberg with real twist (`Seg.st`).
The classification assigns to a multiset of segments the unique
irreducible subrepresentation of the induction of the corresponding
generalized Steinbergs, in *ascending* exponent order; equivalently
the unique irreducible quotient for *descending* order (Langlands
quotient of its standard module). All parabolics are upper and
inductions normalized.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

namespace Irr

section

variable (n : ℕ) (P : Irr K → Prop)

@[no_expose]
def pickVal : SmRep.Irr (MGL n K) := Classical.epsilon (fun v => P ⟨n, v⟩)

/-- Pick an irrep of given rank, satisfying P if possible. -/
@[instance_reducible]
def pick : Irr K := ⟨n, pickVal n P⟩

lemma pick_spec (h : ∃ x, x.rank = n ∧ P x) : P (pick n P) := by
  rcases h with ⟨⟨_, v⟩, rfl, hv⟩
  exact Classical.epsilon_spec (p := fun v => P ⟨_, v⟩) ⟨v, hv⟩

end

variable [LocalFld K] [IsUltrametricDist K]

/-- Cuspidal support relation: a product of these letters has
x as a subquotient. -/
def HasSupport (x : Irr K) (m : Multiset (Letter K)) : Prop :=
  ∃ l : List (Letter K), ↑l = m ∧ x.Occurs (induce (l.map Letter.toIrr))

/-- Cuspidal support. -/
@[no_expose]
def support (x : Irr K) : Multiset (Letter K) :=
  Classical.epsilon x.HasSupport

lemma support_spec (x : Irr K) (h : ∃ m, x.HasSupport m) : x.HasSupport x.support :=
  Classical.epsilon_spec h

/-- Unique generic irrep with the specified cuspidal support. -/
@[instance_reducible]
def ofSupport (m : Multiset (Letter K)) : Irr K :=
  pick (m.map Letter.rank).sum (fun x => x.Generic ∧ x.support = m)

@[simp] lemma rank_ofSupport (m : Multiset (Letter K)) :
    (ofSupport m).rank = (m.map Letter.rank).sum := rfl

end Irr

variable [LocalFld K] [IsUltrametricDist K]

/-- The generalized Steinberg of the segment, including real twist:
unique generic at the segment's support. -/
@[instance_reducible]
def Seg.st (s : Seg K) : Irr K :=
  .pick s.rank (fun x => x.Generic ∧ x.support = ↑s.letters)

@[simp] lemma Seg.rank_st (s : Seg K) : s.st.rank = s.rank := rfl

namespace Irr

/-- Langlands multisegment of x, via subrepresentation in ascending
order. -/
def HasBlocks (x : Irr K) (m : Multiset (Seg K)) : Prop :=
  ∃ l : List (Seg K), ↑l = m ∧
    l.Pairwise (fun s t => s.exp ≤ t.exp) ∧
    x.Embeds (induce (l.map Seg.st))

/-- Langlands multisegment. -/
@[no_expose]
def blocks (x : Irr K) : Multiset (Seg K) :=
  Classical.epsilon x.HasBlocks

lemma blocks_spec (x : Irr K) (h : ∃ m, x.HasBlocks m) : x.HasBlocks x.blocks :=
  Classical.epsilon_spec h

/-- Inverse to `blocks`: the Langlands quotient. -/
@[instance_reducible]
def ofBlocks (m : Multiset (Seg K)) : Irr K :=
  pick (m.map Seg.rank).sum (fun x => x.HasBlocks m)

@[simp] lemma rank_ofBlocks (m : Multiset (Seg K)) :
    (ofBlocks m).rank = (m.map Seg.rank).sum := rfl

/-- Tempered irreducible: Langlands exponents are zero. -/
def Tempered (x : Irr K) : Prop :=
  ∀ s ∈ x.blocks, s.exp = 0

end Irr

end OAI.NumberTheory.Langlands.BZ
