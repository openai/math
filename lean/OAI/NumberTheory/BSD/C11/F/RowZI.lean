module

public import OAI.NumberTheory.BSD.AG.Rel.Shape
public import OAI.NumberTheory.BSD.AG.End.Turn
public import OAI.NumberTheory.BSD.AG.Marks.I
public import OAI.NumberTheory.BSD.C11.F.ZI

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom.Map
open AG

variable {X Y : Shape}

abbrev rt (X : Shape) := algebraMap Kalg (O X.sp) Kalg.I

@[simp] theorem rt_sq (X : Shape) : rt X ^ 2 = -1 := by
  simp [rt, ← map_pow]

/-- Multiplication by i on channels. -/
def rotate : Map X M →+ Map X M where
  toFun f := ⟨Curve.rot (rt X) f.raw⟩
  map_add' f g := ext_raw (map_add (Curve.rot (rt X)) f.raw g.raw)
  map_zero' := ext_raw (map_zero (Curve.rot (rt X)))

@[simp] theorem rotate_apply (f : Map X M) (x : X.K) :
    rotate f x = Curve.turn (LR.of Kalg) Kalg.I (f x) :=
  Curve.rot_apply (rt_sq X) f.raw (X.val x)

theorem rotate_comp (f : Map Y M) (g : Map X Y) :
    (rotate f).comp g = rotate (f.comp g) := by
  have e := Curve.rot_comp (rt_sq Y) f.raw g.hom
  rw [show g.hom.reg (rt Y) = rt X from g.isOver _] at e
  exact ext_raw e

theorem rotate_rotate [Curve.TurnAPI] (f : Map X M) :
    rotate (rotate f) = -f :=
  ext_raw (Curve.rot_rot (rt_sq X) f.raw)

variable {ι : Type} [Fintype ι]

/-- A Gaussian row channel on a power. -/
def rowZI : (ι → ZI) →+ Map (pow ι) M where
  toFun u := row (ZI.re ∘ u) + rotate (row (ZI.im ∘ u))
  map_add' u v := by
    simp only [row, Function.comp_apply, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_zero' := by simp [row]

theorem rowZI_def (u : ι → ZI) :
    rowZI u = row (ZI.re ∘ u) + rotate (row (ZI.im ∘ u)) := rfl

@[simp] theorem rowZI_intCast (u : ι → ℤ) :
    rowZI (fun i => (u i : ZI)) = row u := by
  simp [rowZI_def, row]

theorem rowZI_I [Curve.TurnAPI] (u : ι → ZI) :
    rowZI (ZI.I • u) = rotate (rowZI u) := by
  rw [rowZI_def, rowZI_def, map_add, rotate_rotate]
  simp [row]
  exact add_comm _ _

theorem rowZI_comp (u : ι → ZI) (f : Map X (pow ι)) :
    (rowZI u).comp f =
      (∑ i, ZI.re (u i) • (proj i).comp f) + rotate (∑ i, ZI.im (u i) • (proj i).comp f) := by
  simp only [rowZI_def, row, add_comp, rotate_comp, sum_comp, zsmul_comp, Function.comp_apply]

end OAI.NumberTheory.BSD.C11.AuxGeom.Map
