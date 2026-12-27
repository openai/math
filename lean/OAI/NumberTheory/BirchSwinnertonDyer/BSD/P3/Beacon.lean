module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameGrid

/-!
# Slot costs needed for translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 QSlot
open scoped ENNReal NNReal

variable {I P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ}


def ticket (p : Cut T) : ℝ :=
  ∑ᶠ i, p.val.width i

@[simp]
lemma ticket_unary {I P : Type*} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P] (i : I) (p : Cut P) :
    ticket (unaryCut i p : Cut (Twist I P Seam)) = mass p.val := by
  unfold ticket
  rw [finsum_eq_single _ i]
  · simp
  · intro j h; simp [h]

variable (S : Sounder X Q c)

include S in
lemma Sounder.regular_gates {vs} {ps}
    (g : Gates Twist.rectangleHom vs ps) (n : vs.Nodup) :
    Regular X ps :=
  S.frame.gates_regular S.sheaf g n


/-- More detailed cost control on gates:
* `flat` full gates length formula.
* `still` at most one free axis: length unaffected on changing twist
  if its width on the free axis is unchanged.
-/
structure Sounder.Beacon : Prop where
  flat {vs} {ps} (g : Gates Twist.rectangleHom vs ps)
    (n : vs.Nodup) (all : ∀ i, i ∈ vs) (d : T) :
    len (S.read ps (S.regular_gates g n) d) = c * (ps.map ticket).prod
  still {vs} {ps} (g : Gates Twist.rectangleHom vs ps)
    (n : vs.Nodup) (one : Set.Subsingleton {i | i ∉ vs})
    (x y : T) (h : ∀ i, i ∉ vs → x.width i = y.width i) :
    len (S.read ps (S.regular_gates g n) x) = len (S.read ps (S.regular_gates g n) y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
