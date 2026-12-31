module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.KEnd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scalar

/-! # Meter on a bundle or form -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve
open scoped Ac

variable (R : Arith) {k : Type} [Field k]

/-- Scalar action on the generic category from integral scalars. -/
def genericScalar (s : k →+* R.k) (a : k) (X : R.G) : Mor X X :=
  tScalar (R.ηT.mapUnit (R.kEnd (s a))) X

variable (s : k →+* R.k)

instance : KAction (R.genericScalar s) where
  one X := by
    rw [genericScalar, map_one, map_one, show (1 : Mor (tUnit R.C) _) = aid _ from rfl]
    simp
  add a b X := by simp [genericScalar]
  mul a b X := by
    rw [genericScalar, map_mul, map_mul]
    exact (congrArg (tScalar · X) (R.ηT.mapUnit_seq _ _)).trans (tScalar_seq ..)
  nat _ f := tScalar_nat _ f

instance : KTensor (R.genericScalar s) where
  left _ _ _ := (tScalar_tensor_left ..).symm

abbrev End (X) := KEnd (R.genericScalar s) X

variable {R}

def Form.meter {X : R.G} (L : Form X) : Meter k (R.End s X) where
  rat f := L.pole L (KEnd.hom f) < ⊤
  height f := (L.pole L (KEnd.hom f)).toReal / R.rank X

abbrev Bundle.meter (A : R.Bundle) := A.form.meter s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
