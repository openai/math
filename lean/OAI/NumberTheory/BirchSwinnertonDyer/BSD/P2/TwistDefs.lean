module
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Monoid.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Mass of a pole or an oriented seam (measured at the source of its orientation). -/
class Mass (P : Type*) (W : outParam (Type*)) [AddCommGroup P] [PartialOrder P]
    [AddCommGroup W] [PartialOrder W] where
  mass : P →+o W

export Mass (mass)

class SeamFlip (S : Type*) [AddCommGroup S] [PartialOrder S] where
  rev : S →+o S
  rev_rev (s) : rev (rev s) = s

export SeamFlip (rev)
attribute [simp] SeamFlip.rev_rev

@[ext]
structure SeamTuple (I : Type*) (S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S] where
  atPair : I → I → S
  diagonal (i : I) : atPair i i = 0
  symm (i j : I) : SeamFlip.rev (atPair i j) = atPair j i

@[ext]
structure Twist (I : Type*) (P : Type*) (S : Type*)
    [AddCommGroup S] [PartialOrder S] [SeamFlip S] where
  pole : I → P
  seam : SeamTuple I S


variable {I J P S W : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]

namespace SeamTuple

instance : CoeFun (SeamTuple I S) (fun _ => I → I → S) := ⟨atPair⟩

theorem inj : Function.Injective (atPair (I := I) (S := S)) :=
  fun _ _ h => SeamTuple.ext h

attribute [simp] diagonal symm

instance : Zero (SeamTuple I S) :=
  ⟨⟨0, by simp, by simp⟩⟩

instance : Add (SeamTuple I S) :=
  ⟨fun x y => ⟨x.atPair + y.atPair, by simp, by simp⟩⟩

instance : Neg (SeamTuple I S) :=
  ⟨fun x => ⟨-x.atPair, by simp, by simp⟩⟩

instance : Sub (SeamTuple I S) :=
  ⟨fun x y => ⟨x.atPair - y.atPair, by simp, by simp⟩⟩

instance : SMul ℕ (SeamTuple I S) :=
  ⟨fun n x => ⟨n • x.atPair, by simp, by simp⟩⟩

instance : SMul ℤ (SeamTuple I S) :=
  ⟨fun n x => ⟨n • x.atPair, by simp, by simp⟩⟩

instance : AddCommGroup (SeamTuple I S) :=
  inj.addCommGroup atPair rfl (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl)

instance : PartialOrder (SeamTuple I S) := .lift atPair inj

instance [IsOrderedAddMonoid S] : IsOrderedAddMonoid (SeamTuple I S) where
  add_le_add_left _ _ h z i j := add_le_add_left (h i j) (z i j)

end SeamTuple

namespace Twist

instance [Zero P] : Zero (Twist I P S) := ⟨⟨0, 0⟩⟩

section Add

variable [AddCommGroup P]

instance : Add (Twist I P S) :=
  ⟨fun x y => ⟨x.pole + y.pole, x.seam + y.seam⟩⟩

instance : Neg (Twist I P S) :=
  ⟨fun x => ⟨-x.pole, -x.seam⟩⟩

instance : Sub (Twist I P S) :=
  ⟨fun x y => ⟨x.pole - y.pole, x.seam - y.seam⟩⟩

instance : SMul ℕ (Twist I P S) :=
  ⟨fun n x => ⟨n • x.pole, n • x.seam⟩⟩

instance : SMul ℤ (Twist I P S) :=
  ⟨fun n x => ⟨n • x.pole, n • x.seam⟩⟩

instance : AddCommGroup (Twist I P S) :=
  Function.Injective.addCommGroup (fun x => (x.pole, x.seam))
    (by rintro ⟨_,_⟩ ⟨_,_⟩ h; exact Twist.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

end Add

instance [PartialOrder P] : PartialOrder (Twist I P S) :=
  .lift (fun x => (x.pole, x.seam))
    (fun _ _ h => Twist.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

instance [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] :
    IsOrderedAddMonoid (Twist I P S) where
  add_le_add_left _ _ h z := ⟨fun i => add_le_add_left (h.1 i) (z.pole i),
    add_le_add_left h.2 z.seam⟩

end Twist

open scoped Classical

def SeamTuple.pair (i j : I) (s : S) : SeamTuple I S where
  atPair a b :=
    if a = b then 0 else if a = i ∧ b = j then s else if b = i ∧ a = j then rev s else 0
  diagonal _ := by simp
  symm a b := by
    by_cases h : a = b
    · subst b; simp
    by_cases h₁ : a = i ∧ b = j
    · rcases h₁ with ⟨rfl,rfl⟩
      simp [h, Ne.symm h]
    by_cases h₂ : b = i ∧ a = j
    · rcases h₂ with ⟨rfl,rfl⟩
      simp [h, Ne.symm h]
    · simp [h, Ne.symm h, h₁, h₂]

namespace Twist

/-- Put poles at all axes. -/
def rectangle (p : I → P) : Twist I P S := ⟨p, 0⟩

/-- A pole on a single axis. -/
def unary [Zero P] (i : I) (p : P) : Twist I P S :=
  rectangle fun j => if j = i then p else 0

/-- A seam on an oriented pair. Defined as zero if the axes coincide. -/
def pair [Zero P] (i j : I) (s : S) : Twist I P S :=
  ⟨0, SeamTuple.pair i j s⟩

end Twist

def SeamTuple.restrict (s : SeamTuple I S) (f : J → I) : SeamTuple J S where
  atPair a b := s (f a) (f b)
  diagonal _ := s.diagonal _
  symm _ _ := s.symm _ _

def SeamTuple.extend (s : SeamTuple I S) (f : I ↪ J) : SeamTuple J S where
  atPair a b := if ha : ∃ i, f i = a then
    if hb : ∃ i, f i = b then s ha.choose hb.choose else 0
    else 0
  diagonal a := by by_cases h : ∃ i, f i = a <;> simp [h]
  symm a b := by
    by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b <;> simp [ha, hb]

def Twist.restrict (D : Twist I P S) (f : J → I) : Twist J P S :=
  ⟨fun j => D.pole (f j), D.seam.restrict f⟩

def Twist.extend [Zero P] (D : Twist I P S) (f : I ↪ J) : Twist J P S :=
  ⟨fun j => if h : ∃ i, f i = j then D.pole h.choose else 0, D.seam.extend f⟩

/-- Axes touched by a pole or seam. -/
def Twist.support [Zero P] (D : Twist I P S) : Set I :=
  {i | D.pole i ≠ 0 ∨ ∃ j, D.seam i j ≠ 0}

variable [AddCommGroup W] [PartialOrder W] [Mass S W]

/-- Total mass of incident seams measured in i-units. -/
def SeamTuple.offset (s : SeamTuple I S) (i : I) : W :=
  ∑ᶠ j, mass (s i j)

variable [AddCommGroup P] [PartialOrder P] [Mass P W]

/-- Adjusted width of a twist. For infinite axes, used only when the seam
family is locally finite. -/
def Twist.width (D : Twist I P S) (i : I) : W :=
  mass (D.pole i) + D.seam.offset i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
