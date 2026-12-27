module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.MatP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Strict comparison with single-fiber raw matrices

`MatP` and `Log.Raw` both describe finite projective matrices.
This file identifies them functorially, including under base change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Idempotents

namespace BSD

open SharedCat Log

variable {R S : Type*} [Ring R] [Ring S]

namespace Log.Raw

/-- From raw matrices to projective matrices. -/
@[instance_reducible]
def toMatP (R : Type*) [Ring R] : Raw R ⥤ MatP R where
  obj X := {
    X := .of X.shape
    p := ⟨X.proj⟩
    idem := Mat.hom_ext X.proj_idem
  }
  map f := ⟨⟨f.matrix⟩, Mat.hom_ext (by simp)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toMatP R).Additive where
  map_add := rfl

theorem toMatP_baseChange (φ : R →+* S) :
    baseChange φ ⋙ toMatP S = toMatP R ⋙ MatP.prolong φ := rfl

@[simp] theorem toMatP_X (X : Raw R) :
    ((toMatP R).obj X).X = .of X.shape := rfl

@[simp] theorem toMatP_p (X : Raw R) :
    (((toMatP R).obj X).p).mat = X.proj := rfl

@[simp] theorem toMatP_map {X Y : Raw R} (f : X ⟶ Y) :
    (((toMatP R).map f).f).mat = f.matrix := rfl

end Log.Raw

namespace SharedCat.MatP

/-- From projective matrices to raw matrices. -/
@[instance_reducible]
def toRaw (R : Type*) [Ring R] : MatP R ⥤ Raw R where
  obj P := Raw.mk (.of P.X.ι) P.p.mat (congrArg Mat.Hom.mat P.idem)
  map f := Raw.hom f.f.mat (congrArg Mat.Hom.mat (Karoubi.p_comp f))
    (congrArg Mat.Hom.mat (Karoubi.comp_p f))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toRaw R).Additive where
  map_add := rfl

theorem toRaw_prolong (φ : R →+* S) :
    prolong φ ⋙ toRaw S = toRaw R ⋙ Raw.baseChange φ := rfl

@[simp] theorem toRaw_shape (P : MatP R) :
    ((toRaw R).obj P).shape = .of P.X.ι := rfl

@[simp] theorem toRaw_proj (P : MatP R) :
    ((toRaw R).obj P).proj = P.p.mat := rfl

@[simp] theorem toRaw_matrix {P Q : MatP R} (f : P ⟶ Q) :
    ((toRaw R).map f).matrix = f.f.mat := rfl

theorem toRaw_toMatP : toRaw R ⋙ Raw.toMatP R = 𝟭 _ := rfl

theorem toMatP_toRaw : Raw.toMatP R ⋙ toRaw R = 𝟭 _ := rfl

theorem toRaw_unit : (toRaw R).obj (unit R) = Raw.unit R := rfl

theorem toRaw_scalar (r : R) :
    (toRaw R).map (scalar r) = Raw.scalar R r := rfl

/-- Equivalence underlying the strict comparison. -/
@[instance_reducible]
def rawEquivalence (R : Type*) [Ring R] : MatP R ≌ Raw R where
  functor := toRaw R
  inverse := Raw.toMatP R
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : (toRaw R).IsEquivalence :=
  inferInstanceAs (rawEquivalence R).functor.IsEquivalence

end SharedCat.MatP

namespace Log.Raw

theorem toMatP_unit : (toMatP R).obj (unit R) = MatP.unit R := rfl

theorem toMatP_scalar (r : R) :
    (toMatP R).map (scalar R r) = MatP.scalar r := rfl

instance : (toMatP R).IsEquivalence :=
  inferInstanceAs (MatP.rawEquivalence R).inverse.IsEquivalence

end Log.Raw
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
