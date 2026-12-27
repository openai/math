module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistDefs
public import Mathlib.Algebra.Group.Subgroup.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Predicate on effective poles interpreted as apartness/disjointness
on the axis; similarly on seams. In some applications (e.g. with legs)
can be *stronger* than disjointness of cuts as defined on their own axes. -/
class Apart (P : Type*) [Zero P] where
  apart : P → P → Prop
  symm : ∀ ⦃p q⦄, apart p q → apart q p
  zero_left : ∀ p, apart 0 p

export Apart (apart)

/-- Subgroup of seams with zero packet. -/
class Nulls (S : Type*) [AddCommGroup S] where
  subgroup : AddSubgroup S

def nulls (S : Type*) [AddCommGroup S] [Nulls S] : AddSubgroup S :=
  Nulls.subgroup

section Pole

variable (P : Type*) {W : Type*}
variable [AddCommGroup P] [PartialOrder P] [Apart P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]

/-- Choice of rays for chart localization. -/
structure Atlas where
  ray : Bool → W →+o P
  mass_ray (b : Bool) (w : W) : mass (ray b w) = w
  apart_ray {x y : W} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    apart (ray false x) (ray true y)


/-- Unary geometry has atlases, and fresh increments for moves
across any single mark. -/
class PoleSite : Prop where
  atlas_exists : Nonempty (Atlas P)
  fresh : ∀ {p : P} {w : W}, 0 ≤ p → 0 ≤ w → ∃ q, 0 ≤ q ∧ apart p q ∧ mass q = w

end Pole

variable {I P S W : Type*}

/-- The two constituents (+,−) of each of two switches. -/
@[ext]
structure SwitchPair (S : Type*) where
  plus : Bool → S
  minus : Bool → S

variable [AddCommGroup S] [PartialOrder S] [Apart S] [Nulls S]

/-- An individual switch. -/
def SwitchPair.part (t : SwitchPair S) (b : Bool) : S := t.plus b + t.minus b

def SwitchPair.total (t : SwitchPair S) : S := t.part false + t.part true

/-- A witness that t switches the packet of s. -/
structure SwitchPair.Fits (t : SwitchPair S) (s : S) : Prop where
  plus_nonneg (b : Bool) : 0 ≤ t.plus b
  minus_nonneg (b : Bool) : 0 ≤ t.minus b
  plus_packet (b : Bool) : t.plus b - s ∈ nulls S
  minus_packet (b : Bool) : t.minus b + s ∈ nulls S
  apart_parts : apart (t.part false) (t.part true)

/-- Effective seams have separated contact if they have apart
effective null majorants. -/
def Separated (s t : S) : Prop :=
  ∃ a ∈ nulls S, ∃ b ∈ nulls S, s ≤ a ∧ t ≤ b ∧ apart a b

variable [SeamFlip S]

variable (S) in
/-- Pair geometry sufficient for plain (not necessarily cheap)
allowances and reversal of orientation. -/
class SeamSite : Prop where
  rev_mem_nulls : ∀ ⦃s : S⦄, s ∈ nulls S → rev s ∈ nulls S
  apart_rev : ∀ ⦃s t : S⦄, apart s t → apart (rev s) (rev t)
  switch : ∀ s : S, ∃ t : SwitchPair S, t.Fits s

def SeamTuple.Null (s : SeamTuple I S) : Prop :=
  ∀ i j, s i j ∈ nulls S

def Twist.Null (D : Twist I P S) : Prop := D.seam.Null

variable [AddCommGroup W] [PartialOrder W] [Mass S W]

def Allowance (s : S) (a b : W) : Prop :=
  ∃ t : SwitchPair S, t.Fits s ∧ mass t.total = a ∧ mass (rev t.total) = b

/-- Certificate of choices of allowances on U. -/
structure SeamTuple.Bill (s : SeamTuple I S) (U : Set I) (c : I → I → W) : Prop where
  applies : ∀ i ∈ U, ∀ j ∈ U, Allowance (s i j) (c i j) (c j i)
  finite : ∀ i ∈ U, (U ∩ Function.support (c i)).Finite

/-- The widths/budgets suffice to house allowances for all internal
seams. -/
def SeamTuple.Fits (s : SeamTuple I S) (U : Set I) (budget : I → W) : Prop :=
  ∃ c : I → I → W, s.Bill U c ∧ ∀ i ∈ U, ∑ᶠ j ∈ U, c i j ≤ budget i

namespace Twist

section Wide

variable [AddCommGroup P] [PartialOrder P] [Mass P W]

/-- Widths meet the allowances internal to U (plus specified margins). -/
def BigOn (D : Twist I P S) (U : Set I) (margin : I → W) : Prop :=
  D.seam.Fits U (D.width - margin)

def WideWith (margin : I → W) (D : Twist I P S) : Prop := D.BigOn Set.univ margin

def Wide (D : Twist I P S) : Prop := D.WideWith 0

end Wide

section Local

variable {J : Type*}

/-- Constant reference pole, zero seams. -/
def base (r : P) : Twist I P S := rectangle (fun _ => r)

variable [AddCommGroup P]

/-- The axes where a twist is not the trivial passive base. -/
def live (r : P) (D : Twist I P S) : Set I := (D - base r).support

/-- Extend with passive axes at the reference twist. -/
def inflate (r : P) (f : I ↪ J) (D : Twist I P S) : Twist J P S :=
  (D - base r).extend f + base r

/-- Boxplus with reference twist (for product on disjoint blocks). -/
def boxplus (r : P) (D E : Twist I P S) : Twist I P S := D + E - base r

end Local

end Twist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
