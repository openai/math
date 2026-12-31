module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat
public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket

/-!
# Fleet

A boat wears coats: the stationary ambient graded algebra, with
coatings for D and each actual cabin. No coats on the endpoint:
we will work there modulo the sum of two ideal cuts instead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

/-- Coat with given ambient algebra, grade fixed to token grades. -/
structure Suit {N : Ac.{0}} [Tensor N] (B : Graded N PIT.Grade) where
  R : Graded N PIT.Grade
  A : Graded N PIT.Grade
  π : B.Hom A
  i : R.Hom A
  σ (g) : Mor (A.v g) (B.v g)
  ρ (g) : Mor (A.v g) (R.v g)
  σπ (g) : σ g ≫ₐ π.app g = aid _
  iρ (g) : i.app g ≫ₐ ρ g = aid _

variable {N : Ac.{0}} [Tensor N]

@[instance_reducible]
def Suit.coat {B : Graded N PIT.Grade} (s : Suit B) : Coat s.R :=
  {s with B}

def dress {R : Graded N PIT.Grade} (c : Coat R) : Suit c.B :=
  {c with R}

structure Uniform extends Boat where
  K : Ac.{0}
  [tensor : Tensor K]
  [rat : QLinear K]
  home : TFun K pos.N
  ambient : Graded K.op PIT.Grade

attribute [instance] Uniform.tensor Uniform.rat

namespace Uniform

variable (q : Uniform)

abbrev reed : TFun q.K.op q.N₀ :=
  (q.home.seq (q.U.bconst q.pos)).op

abbrev spineD := q.reed.seq q.inD

abbrev spineA := q.home.op.seq q.a.armorInner.incl

abbrev spine := q.reed.seq q.inE

abbrev baseD := q.ambient.moveAlong q.spineD

abbrev baseA := q.ambient.moveAlong q.spineA

abbrev R := q.ambient.moveAlong q.spine

/-- Common wire for an ambient grade. -/
abbrev coeff (g : PIT.Grade) : q.N := q.reed (q.ambient.v g)

/-- The unstaked EP room. -/
abbrev Plain (w : Height) (g : PIT.Grade) :=
  q.ev w (q.coeff g)

abbrev Room (w : Height) (X : q.N) (g : PIT.Grade) :=
  q.ev w (X ⊗ₒ q.coeff g)

end Uniform

structure Fleet extends Uniform where
  dressD : Suit toUniform.baseD
  dressA (i : I) : Suit toUniform.baseA

namespace Fleet

variable (q : Fleet) (w : Height)

abbrev gearD := q.dressD.R
abbrev gearA (i) := (q.dressA i).R
abbrev CD := q.dressD.coat
abbrev CA (i) := (q.dressA i).coat

abbrev plateD (X : q.N) (g) := q.CD.plate (q.D.eye w) X g

abbrev plateA (X : q.N) (g) (i) := (q.CA i).plate (q.A.eye w) (q.each X i) g

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
