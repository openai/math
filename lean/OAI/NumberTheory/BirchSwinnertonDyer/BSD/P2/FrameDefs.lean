module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
public import Mathlib.Data.Set.Card


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

abbrev Rules (T : Type*) [Zero T] [Preorder T] := Cut T → Cut T → Cut T → Prop

section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

abbrev KSlot (R : ChDiagram T C) (ps : List (Cut T)) : ChDiagram T C :=
  (slot (C := C) ps).obj R

/-- The increase g vanishes on slot cohomology, at all twists. -/
def IsGuard (R : ChDiagram T C) (ps : List (Cut T)) (g : Cut T) : Prop :=
  ∀ (d : T) (n : ℤ), (cohom (KSlot R ps) n).map (homOfLE
    (show d ≤ d + g.val from le_add_of_nonneg_right g.2)) = 0

end

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

local notation "T" => Twist I P S


/-- One pure cut. -/
inductive OneCut : Cut T → Prop where
  | unary (i : I) (p : Cut P) : OneCut (unaryCut i p)
  | seam {i j : I} (h : i ≠ j) (s : Cut S) : OneCut (seamCut i j s)

/-- Contacts, in one order. -/
inductive Contact : Cut T → Cut T → Prop where
  | unary {i j : I} (h : i ≠ j) (p q : Cut P) : Contact (unaryCut i p) (unaryCut j q)
  | seam {i j : I} (h : i ≠ j) (s : Cut S) (p : Cut P) :
      Contact (seamCut i j s) (unaryCut i p)
  | separated {i j : I} (h : i ≠ j) {s t : Cut S} (hst : Separated s.val t.val) :
      Contact (seamCut i j s) (seamCut i j t)

structure Inertia (lo hi : I → W) (R : ChDiagram T C) : Prop where
  lower {D : T} {U : Set I} (h : (-D).BigOn U lo) : (R.obj D).IsGE U.ncard
  upper {D : T} {U : Set I} (h : D.BigOn U hi) : (R.obj D).IsLE (Nat.card I - (U.ncard : ℤ))

def Chinese (R : ChDiagram T C) : Prop :=
  ∀ (i : I) {p q : Cut P}, apart p.val q.val → ∀ D,
    ((KSlot R [unaryCut i p, unaryCut i q]).obj D).Acyclic

structure Expected (R : ChDiagram T C) (ps : List (Cut T)) : Prop where
  ge (D) : ((KSlot R ps).obj D).IsGE 0
  le (D) : ((KSlot R ps).obj D).IsLE (Nat.card I - (ps.length : ℤ))


structure IsFrame (lo hi : I → W) (G : Rules T) (R : ChDiagram T C) : Prop
    extends Inertia lo hi R where
  cr : Chinese R
  single {p} (h : OneCut p) : Expected R [p]
  contact {p q} (h : Contact p q) : Expected R [p,q]
  pair {p q g} (h : G p q g) : Expected R [p,q]
  guard {p q g} (h : G p q g) : IsGuard R [p,q] g

variable (I S) in
def Atlas.rays (A : Atlas P) : RayData I W (Twist I P S) where
  ray i b := (Twist.unaryHom i).comp (A.ray b)

variable (P S) in
abbrev WideTwist (hi : I → W) := {D : Twist I P S // D.WideWith hi}

/-- The inclusion of a predicate in a preorder. -/
def includePred {J : Type*} [Preorder J] (p : J → Prop) : Subtype p ⥤ J :=
  (show Monotone (Subtype.val : Subtype p → J) from fun _ _ h => h).functor

@[simp] theorem includePred_obj {J : Type*} [Preorder J] (p : J → Prop) (x : Subtype p) :
    (includePred p).obj x = x.val := rfl

def H0wide (hi : I → W) (R : ChDiagram T C) : WideTwist P S hi ⥤ C :=
  includePred _ ⋙ H0 R

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
