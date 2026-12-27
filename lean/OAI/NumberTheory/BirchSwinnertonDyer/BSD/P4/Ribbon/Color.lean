module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff

/-!
# Normalizing matrix profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 CategoryTheory

variable (X Y Z : Ribbon)

/-- The coefficient system at the root. -/
abbrev system (X : Ribbon) : Coeff := X.coeff.coeff

/-- Normalize a matrix profile. -/
def normalize : Signal X Y ≃+ Signal X Y where
  toFun φ ℓ g := Y.system.act ℓ (g Y.star.root)⁻¹ * φ ℓ g * X.system.act ℓ (g X.star.root)
  invFun φ ℓ g := Y.system.act ℓ (g Y.star.root) * φ ℓ g * X.system.act ℓ (g X.star.root)⁻¹
  left_inv φ := by
    funext ℓ g
    dsimp
    erw [Matrix.mul_assoc _ (_ * _ * _), Matrix.mul_assoc (_ * _),
      ← map_mul (X.system.act ℓ), mul_inv_cancel, map_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← map_mul (Y.system.act ℓ), mul_inv_cancel, map_one, Matrix.one_mul]
  right_inv φ := by
    funext ℓ g
    dsimp
    erw [Matrix.mul_assoc _ (_ * _ * _), Matrix.mul_assoc (_ * _),
      ← map_mul (X.system.act ℓ), inv_mul_cancel, map_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← map_mul (Y.system.act ℓ), inv_mul_cancel, map_one, Matrix.one_mul]
  map_add' _ _ := by funext ℓ g; simp [Matrix.mul_add,Matrix.add_mul]

lemma normalize_apply (φ ℓ g) :
    normalize X Y φ ℓ g =
      Y.system.act ℓ (g Y.star.root)⁻¹ * φ ℓ g * X.system.act ℓ (g X.star.root) := rfl

lemma denormalize_apply (φ ℓ g) :
    (normalize X Y).symm φ ℓ g =
      Y.system.act ℓ (g Y.star.root) * φ ℓ g * X.system.act ℓ (g X.star.root)⁻¹ := rfl

lemma normalize_mul (φ : Signal X Y) (ψ : Signal Y Z) :
    normalize X Z (fun ℓ g => ψ ℓ g * φ ℓ g) =
      fun ℓ g => normalize Y Z ψ ℓ g * normalize X Y φ ℓ g := by
  funext ℓ g
  simp only [normalize_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Y.system.act ℓ (g Y.star.root)), ← map_mul, mul_inv_cancel,map_one,Matrix.one_mul]

lemma denormalize_mul (φ : Signal X Y) (ψ : Signal Y Z) :
    (normalize X Z).symm (fun ℓ g => ψ ℓ g * φ ℓ g) =
      fun ℓ g => (normalize Y Z).symm ψ ℓ g * (normalize X Y).symm φ ℓ g := by
  apply (normalize X Z).injective
  rw [AddEquiv.apply_symm_apply, normalize_mul X Y Z,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

@[simp] lemma normalize_one : normalize X X 1 = 1 := by
  funext ℓ g
  simp [normalize_apply]
  erw [← map_mul (X.system.act ℓ), inv_mul_cancel, map_one]

@[simp] lemma denormalize_one : (normalize X X).symm 1 = 1 := by
  apply (normalize X X).injective
  simp

/-- Normalized signal from a constant PMat matrix. -/
def color : Msg X Y →+ Signal X Y where
  toFun f := normalize X Y (signal X Y f)
  map_zero' := by simp
  map_add' := by simp

lemma color_eq (f) : color X Y f = normalize X Y (signal X Y f) := rfl

lemma color_apply (f ℓ g) :
    color X Y f ℓ g =
      Y.system.act ℓ (g Y.star.root)⁻¹ * f.castInt _ * X.system.act ℓ (g X.star.root) := rfl

lemma color_mul (f g) :
    color X Z (g*f) = fun ℓ h => color Y Z g ℓ h * color X Y f ℓ h := by
  rw [color_eq,signal_mul X Y Z,normalize_mul X Y Z,color_eq,color_eq]

@[simp] lemma color_one : color X X 1 = 1 := by
  have h : signal X X 1 = 1 := funext fun _ => funext fun _ => Matrix.castInt_one _
  rw [color_eq,h,normalize_one]

variable {X Y}

/-- Compatibility with coefficient action at the same root means the
PMat constant matrix also gives the normalized signal. -/
lemma color_eq_signal {f : Msg X Y} (r : X.star.root = Y.star.root)
    (h : X.system.IsEquivariant Y.system f) :
    color X Y f = signal X Y f := by
  funext ℓ g
  rw [color_apply,signal_apply,r,h,Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,
    Matrix.mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
