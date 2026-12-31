module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Price

/-!
# Boundary of a twin room

Low and high cuts in the common room. Staked versions are just
cylinders. The sum of the two low cuts is the clearance modulus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

section
variable (X : q.N) (g : PIT.Grade)

def loD : Sb (q.Room w X g) :=
  q.wash w _ (q.plateD w X g).q.lo

def hiD : Sb (q.Room w X g) :=
  q.wash w _ (q.plateD w X g).q.hi

def loA : Sb (q.Room w X g) :=
  q.ship w _ (fun i => (q.plateA w X g i).q.lo)

def hiA : Sb (q.Room w X g) :=
  q.ship w _ (fun i => (q.plateA w X g i).q.hi)

/-- Clearance modulus. -/
def J := q.loD w X g ⊔ q.loA w X g

lemma priceDs_bot :
    q.priceDs w g X ⊥ = q.loD w X g := by
  erw [priceDs, (q.D.socket w).lcyl_bot]
  rfl

lemma priceDs_top :
    q.priceDs w g X ⊤ = q.hiD w X g := by
  erw [priceDs, (q.D.socket w).lcyl_top]
  rfl

lemma priceAs_bot :
    q.priceAs w g X (fun _ => ⊥) = q.loA w X g :=
  congrArg (q.ship w (X ⊗ₒ q.coeff g)) (funext fun i =>
    congrArg (q.plateA w X g i).q.pull ((q.A.socket w).lcyl_bot (q.each X i)))

lemma priceAs_top :
    q.priceAs w g X (fun _ => ⊤) = q.hiA w X g :=
  congrArg (q.ship w (X ⊗ₒ q.coeff g)) (funext fun i =>
    congrArg (q.plateA w X g i).q.pull ((q.A.socket w).lcyl_top (q.each X i)))

end

section
variable (g : PIT.Grade)

abbrev rootLoD := q.priceD w g ⊥
abbrev rootLoA := q.priceA w g (fun _ => ⊥)
abbrev rootHiD := q.priceD w g ⊤
abbrev rootHiA := q.priceA w g (fun _ => ⊤)

def rootJ := q.rootLoD w g ⊔ q.rootLoA w g

end

variable (X : q.N) (g : PIT.Grade)

lemma loD_stake : q.loD w X g = q.stake w g X (q.rootLoD w g) :=
  (q.priceDs_bot ..).symm.trans (q.priceDs_eq ..)

lemma hiD_stake : q.hiD w X g = q.stake w g X (q.rootHiD w g) :=
  (q.priceDs_top ..).symm.trans (q.priceDs_eq ..)

lemma loA_stake : q.loA w X g = q.stake w g X (q.rootLoA w g) :=
  (q.priceAs_bot ..).symm.trans (q.priceAs_eq ..)

lemma hiA_stake : q.hiA w X g = q.stake w g X (q.rootHiA w g) :=
  (q.priceAs_top ..).symm.trans (q.priceAs_eq ..)

lemma J_stake : q.J w X g = q.stake w g X (q.rootJ w g) := by
  rw [J, loD_stake, loA_stake, rootJ, stake_sup]

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
