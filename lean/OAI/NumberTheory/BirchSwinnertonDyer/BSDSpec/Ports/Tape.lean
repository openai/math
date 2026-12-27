module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain

/-!
# Integral streams and literal matrices

A `Reel` indexes slots by depth. Each slot has a lattice
(`Grain`); the complexified slots form an object in the
category of entire matrices (`Dock`). At each prime-power
precision there is a reduction object in Δ, of lower-bounded
sequences in the reductions of the slots (i.e. union in Δ of
tail products, **not** requiring literal lower boundedness for
arbitrary generalized elements).

A `Roll` is a literal matrix between reels: each entry a lattice
map, row finiteness on tails, bounded depth below on tails.
The complexified matrix must be an arrow in the dock (constant
in the analytic parameter). Reduction at each precision acts
by the matrix of reduced entries (finite sums).

Besides the actual integral data — slots, lattice maps — various
canonical constructions are included explicitly as fields with
laws: objects in Δ at each precision, arrows between them, and
objects/arrows in the dock.

In detail, `separates` embeds `tape` into the slot product, `writes`
puts every tail product inside, `above` projects onto tails, and
`exhaust` says these tails jointly generate. Hence the union (sum
of subobjects) as claimed. Then `literal` fully determines `map` by
its restrictions to each such tail, `arch_entry` and `arch_const`
fully determine `arch`. Vanishing of `arch` on an **entry** (as in
`lower`/`higher`, testing before complexification) also implies
vanishing of its lattice and reduction arrows, by `mono`/`epi`
in the grain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits BSDSpec.Laurent

namespace BSDSpec.Ports

variable {P : Plaza} {L : Alphabet P} (C : Chamber L) (D : Dock C.Z)

/-- Integral stream, indexed by depth. -/
structure Reel where
  /-- Complexified archimedean stream. -/
  room : D.Obj
  /-- Slot-wise lattice. -/
  slot : D.ι room → Grain C.R
  fits (i) : C.cplx.obj (slot i).arch = D.slot room i

  /-- Reduction at each prime-power precision: the coproduct-like
  object of lower-bounded sequences (union of tail products). -/
  tape (p : Nat.Primes) (n : ℕ) : P.Δ
  read (p n i) : tape p n ⟶ (slot i).red p n
  separates (p n) {U} (x y : U ⟶ tape p n) :
    (∀ i, x ≫ read p n i = y ≫ read p n i) → x = y
  writes (p n) (k : ℤ) {U} (x : ∀ i, U ⟶ (slot i).red p n) :
    (∀ i, D.depth room i < k → x i = 0) →
      ∃ y, ∀ i, y ≫ read p n i = x i

  /-- Tail projection. -/
  above (p n) (k : ℤ) : tape p n ⟶ tape p n
  above_read (p n k i) :
    above p n k ≫ read p n i =
      if k ≤ D.depth room i then read p n i else 0
  exhaust (p n) {U} (f g : tape p n ⟶ U) :
    (∀ k, above p n k ≫ f = above p n k ≫ g) → f = g

  /-- Transition to lower precision. -/
  reduce (p) {m n} (h : m ≤ n) : tape p n ⟶ tape p m
  reduce_read (p) {m n} (h : m ≤ n) (i) :
    reduce p h ≫ read p m i = read p n i ≫ (slot i).cut p h

variable {C D}

namespace Reel

variable (X : Reel C D)

/-- Slot indices. -/
abbrev ι := D.ι X.room

/-- Slot depth. -/
abbrev d : X.ι → ℤ := D.depth X.room

/-- Tail of depth at least k. -/
abbrev depth (p n) (k : ℤ) : Subobject (X.tape p n) :=
  imageSubobject (X.above p n k)

/-- All slots have nonnegative depth. -/
def Nonneg : Prop := ∀ i, 0 ≤ X.d i

/-- Tame finite summand condition w.r.t. a basic lattice Ω;
rounding cost condition in terms of depth. -/
structure Nice (Ω : Grain C.R) : Prop where
  split : Grain.Layered X.slot Ω X.d
  gentle : Grain.Gentle X.slot X.d

end Reel

/-- Literal matrix of lattice maps. -/
structure Roll (X Y : Reel C D) where
  entry (j : Y.ι) (i : X.ι) : (X.slot i).Map (Y.slot j)
  /-- Takes each tail into some tail. -/
  lower (k : ℤ) :
    ∃ l : ℤ, ∀ j i, k ≤ X.d i → Y.d j < l → (entry j i).arch = 0
  /-- Each tail receives some tail; in particular rows are finite on tails. -/
  higher (l : ℤ) :
    ∃ k : ℤ, ∀ j i, k ≤ X.d i → Y.d j < l → (entry j i).arch = 0

  /-- Reduction acting on lower-bounded sequences, by finite sums. -/
  map (p n) : X.tape p n ⟶ Y.tape p n
  literal (p n) (k : ℤ) {U} (x : U ⟶ X.tape p n) (j)
    (hx : ∀ i, X.d i < k → x ≫ X.read p n i = 0) :
    ∃ s : Finset X.ι,
      (∀ i ∉ s, x ≫ X.read p n i ≫ (entry j i).red p n = 0) ∧
        x ≫ map p n ≫ Y.read p n j =
          ∑ i ∈ s, x ≫ X.read p n i ≫ (entry j i).red p n

  /-- Complexified archimedean realization in the dock. -/
  arch : X.room ⟶ Y.room
  arch_entry (j i) :
    eqToHom (X.fits i) ≫ D.entry arch j i 0 =
      C.cplx.map (entry j i).arch ≫ eqToHom (Y.fits j)
  arch_const (j i n) : D.entry arch j i (n+1) = 0

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
