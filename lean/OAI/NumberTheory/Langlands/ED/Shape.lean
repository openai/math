module

public import OAI.NumberTheory.Langlands.ED.Squares
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.Width.WidthPolar

/-!
# Width shapes and signed paths
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open Analysis.Langlands

@[expose] public section

/-- Formal symmetric square of rows. Unlike widths keeps an actual rational
tensor for bills, rather than modding out by the Gaussian phase. -/
abbrev Shape (d : Type) := Square ℚ (d → GaussRat)

/-- Signed path, a list in each direction. -/
structure Signed (d : Type) where
  rise : List (d → GaussRat)
  fall : List (d → GaussRat)

variable {d e : Type}

def Signed.width (l : Signed d) := advance l.rise - advance l.fall

def shapeStep (x : d → GaussRat) : Shape d := (2 : ℚ) • Square.sq ℚ x

def Signed.shape (l : Signed d) : Shape d :=
  (l.rise.map shapeStep).sum - (l.fall.map shapeStep).sum

def leftRowMap (d e : Type) : (d → GaussRat) →ₗ[ℚ] (d ⊕ e → GaussRat) where
  toFun := leftRow
  map_add' _ _ := by funext i; cases i <;> simp [leftRow]
  map_smul' _ _ := by funext i; cases i <;> simp [leftRow]

def rightRowMap (d e : Type) : (e → GaussRat) →ₗ[ℚ] (d ⊕ e → GaussRat) where
  toFun := rightRow
  map_add' _ _ := by funext i; cases i <;> simp [rightRow]
  map_smul' _ _ := by funext i; cases i <;> simp [rightRow]

def shapeWidth : Shape d →ₗ[ℚ] Width d :=
  (2 : ℚ)⁻¹ • Square.lift (LinearMap.mk₂ ℚ (Width.cross (d := d) (K := GaussRat))
    Width.cross_add_left
    (fun r x y => by
      let f := AddMonoidHom.mk' (fun z => Width.cross z y) (fun z t => Width.cross_add_left ..)
      exact map_rat_smul f r x)
    Width.cross_add_right
    (fun r x y => by
      let f := AddMonoidHom.mk' (Width.cross x) (fun z t => Width.cross_add_right ..)
      exact map_rat_smul f r y))

lemma shapeWidth_sq (x : d → GaussRat) :
    shapeWidth (Square.sq ℚ x) = Width.sq x := by
  have e : Width.cross x x = (2 : ℚ) • Width.sq x := by
    rw [two_smul]
    ext i j : 2
    simp [Width.sq_val, Matrix.vecMulVec_apply]
  rw [shapeWidth,LinearMap.smul_apply,Square.lift_sq,LinearMap.mk₂_apply,e]
  rw [inv_smul_smul₀ (by norm_num : (2 : ℚ) ≠ 0)]

lemma shapeWidth_step (x : d → GaussRat) : shapeWidth (shapeStep x) = twice x := by
  rw [shapeStep,map_smul,shapeWidth_sq]; rfl

lemma Signed.shape_width (l : Signed d) : shapeWidth l.shape = l.width := by
  simp [Signed.shape, Signed.width, map_list_sum, Function.comp_def, shapeWidth_step, advance]

lemma shapeWidth_left (a : Shape d) :
    shapeWidth (Square.map (leftRowMap d e) a) = (shapeWidth a).sum (0 : Width e) := by
  have h : shapeWidth.comp (Square.map (leftRowMap d e)) =
      (Width.sumLinear ℚ).comp ((LinearMap.inl ℚ (Width d) (Width e)).comp shapeWidth) := by
    apply Square.ext_sq
    intro x
    simp only [LinearMap.comp_apply,Square.map_sq,shapeWidth_sq]
    change Width.sq (leftRow x) = (Width.sq x).sum (0 : Width e)
    ext (i|i) (j|j) : 2 <;> simp [Width.sq_val,Matrix.vecMulVec_apply,leftRow]
  exact DFunLike.congr_fun h a

lemma shapeWidth_right (a : Shape e) :
    shapeWidth (Square.map (rightRowMap d e) a) = (0 : Width d).sum (shapeWidth a) := by
  have h : shapeWidth.comp (Square.map (rightRowMap d e)) =
      (Width.sumLinear ℚ).comp ((LinearMap.inr ℚ (Width d) (Width e)).comp shapeWidth) := by
    apply Square.ext_sq
    intro x
    simp only [LinearMap.comp_apply,Square.map_sq,shapeWidth_sq]
    change Width.sq (rightRow x) = (0 : Width d).sum (Width.sq x)
    ext (i|i) (j|j) : 2 <;> simp [Width.sq_val,Matrix.vecMulVec_apply,rightRow]
  exact DFunLike.congr_fun h a

open FundamentalCurve Forms

lemma Framed.liftOf_signed [Division] [Fintype d]
    {k R : Type} [Field k] [Algebra K0 k] [CommRing R] [Algebra k R]
    [Points k] [Points.FramesAPI k]
    (p : Framed k d R)
    {E : Type*} [AddCommGroup E] [Module ℚ E] (f : E →ₗ[ℚ] Phi (.of k R))
    (v : (d → GaussRat) →ₗ[ℚ] E) (hv : ∀ x, f (v x) = p.phi x) (l : Signed d) :
    Phi.LiftOf f (Square.map v l.shape)
      ((p.pathSystem 0 l.rise).term - (p.pathSystem 0 l.fall).term) := by
  simp only [Signed.shape,map_sub,map_list_sum,List.map_map,Function.comp_def,
    shapeStep,map_smul,Square.map_sq]
  exact (p.liftOf_path f v hv ..).sub (p.liftOf_path f v hv ..)

end
end OAI.NumberTheory.Langlands.ED
