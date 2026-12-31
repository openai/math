module

public import OAI.NumberTheory.Langlands.ED.Line
public import OAI.NumberTheory.Langlands.ED.Division
public import OAI.NumberTheory.Langlands.AG.QC.Linear

/-! # Realization of the division-line catalogue -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG Division LineData
open scoped Classical

noncomputable section

variable {d : Type}

/-- The coordinate row. -/
def axisRow (i : d) : d → GaussRat := Pi.single i 1

lemma axis_eq (i : d) :
    axis i = Width.sq (axisRow i) + Width.sq (axisRow i) := by
  unfold axis
  rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]
  rfl

namespace LineData

variable [Curve] [OriginData] [LineData] [Fintype d]

/-- Identification of the line for an axis. -/
def axisIso (i : d) :
    (QC.pull (TE.eval (axisRow i))).obj (theta.sheaf.tensor theta.sheaf) ≅
      (L (axis i)).sheaf :=
  QC.tensorIso (evalIso _) (evalIso _) ≪≫ mulIso _ _ ≪≫
    eqToIso (congrArg (fun W => (L W).sheaf) (axis_eq i).symm)

/-- Pull a section of the squared origin line to an axis. -/
def axisSec (i : d) (s : QC.unit E ⟶ theta.sheaf.tensor theta.sheaf) :
    QC.unit (TE d) ⟶ (L (axis i)).sheaf :=
  (QC.pull (TE.eval (axisRow i))).map s ≫ (axisIso i).hom

end LineData

/-- Identification of the abstract arrow spaces and their operations. -/
class Realize [Curve] [OriginData] [LineData] [Division] where
  realize {d : Type} [Fintype d] {W V : Width d} :
    Arrow W V ≃ₗ[K0] ((L W).sheaf ⟶ (L V).sheaf)
  realize_id {d : Type} [Fintype d] (W : Width d) :
    realize (Division.id W) = 𝟙 _
  realize_comp {d : Type} [Fintype d] {W V U : Width d} (f : Arrow W V) (g : Arrow V U) :
    realize (comp f g) = realize f ≫ realize g
  realize_tensor {d : Type} [Fintype d] {W V U X : Width d}
      (f : Arrow W V) (g : Arrow U X) :
    realize (tensor f g) =
      (mulIso W U).inv ≫ QC.tensorHom (realize f) (realize g) ≫ (mulIso V X).hom
  realize_box {d e : Type} [Fintype d] [Fintype e] {W V : Width d} {U X : Width e}
      (f : Arrow W V) (g : Arrow U X) :
    realize (box f g) =
      (boxIso W U).inv ≫ QC.tensorHom
        ((QC.pull (TE.restrict Sum.inl)).map (realize f))
        ((QC.pull (TE.restrict Sum.inr)).map (realize g)) ≫ (boxIso V X).hom
  realize_pull {d e : Type} [Fintype d] [Fintype e] (T : Matrix d e GaussRat)
      {W V : Width d} (f : Arrow W V) :
    realize (pull T f) =
      (pullIso T W).inv ≫ (QC.pull (TE.change T)).map (realize f) ≫ (pullIso T V).hom
  realize_s {d : Type} [Fintype d] (W : Width d) (i : d) {A} (x : TE d A)
      (m : (L W).sheaf.obj x) :
    (realize (s W i)).app x m =
      (mulIso W (axis i)).hom.app x (QC.tmul m ((axisSec i thetaS).app x 1))
  realize_t {d : Type} [Fintype d] (W : Width d) (i : d) {A} (x : TE d A)
      (m : (L W).sheaf.obj x) :
    (realize (t W i)).app x m =
      (mulIso W (axis i)).hom.app x (QC.tmul m ((axisSec i thetaT).app x 1))

export Realize (realize realize_id realize_comp realize_tensor realize_box realize_pull
  realize_s realize_t)

end

end OAI.NumberTheory.Langlands.ED
