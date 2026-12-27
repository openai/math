module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Common Hodge
open scoped _root_.Matrix

namespace WOp

variable {I : Type} (X Y Z : Primary) (j : I) (c : ℝ)

/-- Two-letter tensor coefficient map, in common cutoff. -/
abbrev polar (f : X.obj.tensor Y.obj ⟶ Z.obj) :
    WOp (Wrd.ins (.plus X) j c * Wrd.ins (.plus Y) j c) (Wrd.ins (.plus Z) j c) :=
  (WAtom.coeff _ _ f.matrix).op

/-- Reverse two-letter tensor coefficient map. -/
abbrev copolar (f : Z.obj ⟶ X.obj.tensor Y.obj) :
    WOp (Wrd.ins (.plus Z) j c) (Wrd.ins (.plus X) j c * Wrd.ins (.plus Y) j c) :=
  (WAtom.coeff _ _ f.matrix).op

end WOp

namespace Polar

variable (X Y Z : Primary) (p : Nat.Primes)

/-- Period column of a pure tensor. -/
abbrev product (u : X.dR p) (v : Y.dR p) : X.obj.ι × Y.obj.ι → BDR p :=
  fun i => Periods.col p u.val i.1 * Periods.col p v.val i.2

/-- Tensor product maps to vector. -/
def Combines (f : X.obj.tensor Y.obj ⟶ Z.obj) (u : X.dR p) (v : Y.dR p) (w : Z.dR p) : Prop :=
  f.matrix.castInt (BDR p) *ᵥ product X Y p u v = Periods.col p w.val


/-- Vector maps to sum of pure tensors. -/
def Disperses (f : Z.obj ⟶ X.obj.tensor Y.obj) (w : Z.dR p)
    {ι : Type*} [Fintype ι] (u : ι → X.dR p) (v : ι → Y.dR p) : Prop :=
  f.matrix.castInt (BDR p) *ᵥ Periods.col p w.val = ∑ i, product X Y p (u i) (v i)

end Polar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
