module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Archive
public import OAI.NumberTheory.Langlands.OC.PrimeSector
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LLift

/-!
# Synchronizing literal matrices with ordinary coordinates

A possible compatibility along changes uses the effective sizes `Lens.index`
rather than an exact rounding prescription reapplied at each node. This file
states an invariant. In grade one we sample literal matrices. We allow
a passive tensor factor to get the block ranks right; it is global per
size parameter (independent of prime and block). Also, our isomorphisms
identifying the blocks are global bundle isomorphisms. Literal matrices
take entries locally; we require their actions to match on each sector,
for bounded entries. Here we state the requirement at bound zero.
We do *not* demand that all the ordinary-coordinate matrices are sampled.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {s : OC.Scale} {B : Base}

abbrev Centers (B : Base) := ∀ (F : LField) (v : Place F), (B.place F v).Central

abbrev active (l : Lens s) (d : Realization s B) (a : PosReal) (X : Block) : B.R.Bundle :=
  d.atom (l.space a X)

variable {F : LField} {p : Nat.Primes} {X Y : Block}

/-- The local ordinary action in active grade one. -/
@[implicit_reducible]
def act (l : Lens s) (d : Realization s B) (a : PosReal) (v : Place F)
    [(B.place F v).Central] (M : Ink X Y v.Comp) :
    (B.place F v).Lhom (active l d a X) (active l d a Y) :=
  d.loc v (.leaf _) (.leaf _) (l.sample a M)

/-- Bundle identifications. -/
structure Seating (l : Lens s) (d : Realization s B) (b : Archive B) where
  pad : PosReal → B.R.Bundle
  neutral (a) : (pad a).Neutral
  rank (a) : (pad a).rank = (a : ℝ)⁻¹
  iso (a) (p : Nat.Primes) (X : Block) :
    IsoA ((b p).bundle a X).obj ((active l d a X).tensor (pad a)).obj

variable {l : Lens s} {d : Realization s B} {b : Archive B}

abbrev Seating.side (e : Seating l d b) (a : PosReal) (X : Block) : B.R.Bundle :=
  (active l d a X).tensor (e.pad a)

/-- Restrict an archive map to another place (intended for sectors). -/
@[implicit_reducible]
def restriction (b : Archive B) (a : PosReal) (u : B.R.Place) [u.Central]
    (M : Ink X Y (QpBar p)) :
    u.Lhom ((b p).bundle a X) ((b p).bundle a Y) :=
  letI := (b p).central
  (B.prime p).resL u (((b p).shelf a).map M)

def embed {K L : Type} (f : K → L) (M : Ink X Y K) : Ink X Y L :=
  fun i => (M i).map f

variable [SlopeTensor B.R]

/-- Agreement for one arrow. -/
def Square (e : Seating l d b) (a : PosReal) (v : Place F) [(B.place F v).Central]
    (M : Ink X Y v.Comp) (N : Ink X Y (QpBar p)) : Prop :=
  let u := B.place F v
  restriction b a u N ≫ₐ u.ambToL (e.iso a p Y).hom =
  u.ambToL (e.iso a p X).hom ≫ₐ (act l d a v M ⊗ₐ aid (u.atL (e.pad a).inB))

/-- Agreement on integral literal arrows at every sector. -/
def Agrees (C : Centers B) (T : PlaceTower) (e : Seating l d b) : Prop :=
  ∀ (a) (p : Nat.Primes) (n) (v : AbovePrime (T.K n) p) (X Y : Block)
    (M : Ink X Y (Place.finite v.val).Comp), M.Bound 0 →
      letI := C _ (Place.finite v.val)
      Square e a (Place.finite v.val) M (embed (T.castComp _ v) M)

/-- For given sampling sizes and ordinary realization, a tower-synchronized archive. -/
def Synced (C : Centers B) (l : Lens s) (d : Realization s B)
    (T : PlaceTower) (b : Archive B) : Prop :=
  ∃ e : Seating l d b, Agrees C T e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
