module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Page
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot

/-!
# Specification of an exact chart
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)
    (d : Anchor) (r : Page) (w : ℝ)

@[instance_reducible]
def reel : SeqA H :=
  SeqA.mk _ (fun n => k.roll d w n r)

abbrev spool (X : H) : SeqA H := k.reel d r w ⊗ₒ SeqA.const H X

structure Plate where
  F : AF R.C (Prolongation H)
  exact : F.Exact
  showIso (X : H) : IsoA (Q H (k.spool d r w X)) (F (i X))

variable {k d r w}

@[instance_reducible]
def Plate.shot (C : k.Plate d r w) (X : H) : Shot (C.F (i X)) :=
  ⟨_,C.showIso X⟩

variable (k d r w)

structure Chart extends k.Plate d r w where
  pose {X Y : H} (f : Mor X Y) :
    (toPlate.shot X).Pose (toPlate.shot Y) (F.map (i.map f))
      (fun n => k.obj (r.slot w n) ◁ₐ f)
  veil {X} (S : Sb (i X)) :
    (toPlate.shot X).Veil (F.sub S) (fun n => k.mask (r.slot w n) S)


end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
