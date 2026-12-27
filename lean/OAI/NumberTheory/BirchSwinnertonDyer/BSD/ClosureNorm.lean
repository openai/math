module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch

/-!
# Norms on algebraic closures at places

`open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalNorm OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceNorm` for these norms; just
`LocalNorm` suffices if only using the finite places case.

Instance convention: don't equip the completion at an arbitrary
`Place` with extra instances such as `LocalFld`. (Unfolding the
norm on the algebraic closure uses cases on the place; it only
reduces if the place constructor is known.) If working at a finite
place, use a variable of type `FPlace` from the start; likewise
for infinite places and `IPlace`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD


/-! ## Typeclass bridges at rational places

Definitionally (`.instances` transparency),
`(ratPlace p).Completion` and `(Place.finite (ratPlace p)).Completion`
are `ℚ_[p]`, and similarly for `ratInf` and `ℝ`.
Typeclass search may not see this
(the discrimination tree and unifier can reduce differently).
Below we provide explicit instances to help in common cases.
As a rule of thumb, at places of ℚ prefer writing out
`ℚ_[p]` and `ℝ` (or at least the `FPlace` / `IPlace` version,
not the `Place` version).

For `Algebra ℚ` diamonds, e.g. on `AlgebraicClosure ℚ`, try

`attribute [local implicit_reducible] Rat.castHom`.
-/

section
variable {L : Type} [Field L] [NumberField L] [Places L]

instance (priority := 90) (v : FPlace ℚ) :
    NontriviallyNormedField (Place.finite v).Completion :=
  (inferInstance : NontriviallyNormedField v.Completion)

instance (priority := 90) (v : IPlace ℚ) :
    NontriviallyNormedField (Place.infinite v).Completion :=
  (inferInstance : NontriviallyNormedField v.Completion)

instance (priority := 90) (v : FPlace ℚ) : LocalFld (Place.finite v).Completion :=
  (inferInstance : LocalFld v.Completion)

instance (priority := 90) (w : FPlace L) :
    NormedAlgebra (ratPlace w.p).Completion w.Completion :=
  (inferInstance : NormedAlgebra ℚ_[w.p] w.Completion)

instance (priority := 90) (w : IPlace L) :
    NormedAlgebra ratInf.Completion w.Completion :=
  (inferInstance : NormedAlgebra ℝ w.Completion)

end

namespace PlaceNorm
open scoped LocalNorm

section Arch
variable (F : Type) [NontriviallyNormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]

/-- Choose the complex norm via the same equivalence as `IPlace.toComplex`. -/
def archEquiv : AlgebraicClosure F ≃ₐ[ℝ] ℂ :=
  letI : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  IsAlgClosure.equivOfAlgebraic ℝ F _ _

scoped instance (priority := 900) : NormedField (AlgebraicClosure F) :=
  NormedField.induced _ _ (archEquiv F) (archEquiv F).injective

scoped instance (priority := 900) : NormedAlgebra F (AlgebraicClosure F) where
  norm_smul_le r x := by
    have h : ‖algebraMap F (AlgebraicClosure F) r‖ = ‖r‖ :=
      norm_algHom_of_finite
        ((archEquiv F).toAlgHom.comp (IsScalarTower.toAlgHom ℝ F _)) r
    rw [Algebra.smul_def, norm_mul, h]

end Arch

variable {K : Type} [Field K] [NumberField K] [Places K]

@[instance_reducible]
def byCases (v : Place K) : NormedField (AlgebraicClosure v.Completion) :=
  Place.rec (motive := fun w : Place K => NormedField (AlgebraicClosure w.Completion))
    (fun _ => inferInstance) (fun _ => inferInstance) v

-- Fix the field projection definitionally even when the place is variable.
scoped instance (v : Place K) : NormedField (AlgebraicClosure v.Completion) where
  toNorm := (byCases v).toNorm
  toMetricSpace := (byCases v).toMetricSpace
  dist_eq := by
    cases v <;> exact NormedField.dist_eq
  norm_mul := by
    cases v <;> exact norm_mul

scoped instance (v : Place K) :
    NormedAlgebra v.Completion (AlgebraicClosure v.Completion) where
  norm_smul_le := by
    cases v <;> exact norm_smul_le

end PlaceNorm

open IntermediateField in
lemma norm_algHom {k F L : Type*} [NontriviallyNormedField k] [CompleteSpace k]
    [NormedField F] [NormedField L] [NormedAlgebra k F] [NormedAlgebra k L]
    [Algebra.IsAlgebraic k F] (f : F →ₐ[k] L) (x : F) :
    ‖f x‖ = ‖x‖ := by
  have : FiniteDimensional k k⟮x⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact norm_algHom_of_finite (f.comp k⟮x⟯.val) ⟨x, mem_adjoin_simple_self _ _⟩

open scoped LocalNorm PlaceNorm
variable {K : Type} [Field K] [NumberField K] [Places K]

namespace Place
variable (v : Place K)

/-- Absolute value attached to a place.
Nonarchimedean: normalized to extend the one on `ℚ_[p]`.
Archimedean: modulus. The product formula uses weights `localDegree`. -/
def abs : AbsoluteValue K ℝ :=
  (NormedField.toAbsoluteValue _).comp (algebraMap K v.Completion).injective

/-- Extension of the absolute value using our chosen prolongation. -/
def absClosure : AbsoluteValue (AlgebraicClosure K) ℝ :=
  (NormedField.toAbsoluteValue _).comp v.prolong.toRingHom.injective

lemma abs_apply (x : K) : v.abs x = ‖algebraMap K v.Completion x‖ := rfl

lemma absClosure_apply (x : AlgebraicClosure K) :
    v.absClosure x = ‖v.prolong x‖ := rfl

lemma absClosure_algebraMap (x : K) :
    v.absClosure (algebraMap _ _ x) = v.abs x := by
  rw [absClosure_apply, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K v.Completion (AlgebraicClosure v.Completion),
    norm_algebraMap', abs_apply]

lemma absClosure_loc (σ : GalAbs v.Completion) (x : AlgebraicClosure K) :
    v.absClosure (v.loc σ x) = v.absClosure x := by
  rw [absClosure_apply, loc_apply]
  exact norm_algHom σ.toAlgHom _

end Place

namespace FPlace
variable (v : FPlace K)

abbrev abs := (Place.finite v).abs
abbrev absClosure := (Place.finite v).absClosure

lemma abs_apply (x : K) : v.abs x = ‖algebraMap K v.Completion x‖ := rfl

lemma absClosure_apply (x : AlgebraicClosure K) :
    v.absClosure x = ‖v.prolong x‖ := rfl

lemma absClosure_algebraMap (x : K) :
    v.absClosure (algebraMap _ _ x) = v.abs x :=
  Place.absClosure_algebraMap _ _

end FPlace

namespace IPlace
variable (v : IPlace K)

abbrev abs := (Place.infinite v).abs
abbrev absClosure := (Place.infinite v).absClosure

lemma abs_apply (x : K) : v.abs x = ‖algebraMap K v.Completion x‖ := rfl

lemma absClosure_apply (x : AlgebraicClosure K) :
    v.absClosure x = ‖v.prolong x‖ := rfl

lemma absClosure_algebraMap (x : K) :
    v.absClosure (algebraMap _ _ x) = v.abs x :=
  Place.absClosure_algebraMap _ _

end IPlace

lemma FPlace.isNonarchimedean_abs (v : FPlace K) : IsNonarchimedean v.abs := by
  intro x y
  rw [FPlace.abs_apply, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma FPlace.isNonarchimedean_absClosure (v : FPlace K) :
    IsNonarchimedean v.absClosure := by
  intro x y
  rw [FPlace.absClosure_apply, map_add]
  exact IsUltrametricDist.norm_add_le_max _ _

namespace IPlace
variable (v : IPlace K)

lemma abs_eq (x : K) : v.abs x = v.toInfinite x :=
  v.norm_eq x

lemma norm_toComplex (x : AlgebraicClosure v.Completion) :
    ‖v.toComplex x‖ = ‖x‖ := rfl

lemma isometry_toComplex : Isometry v.toComplex :=
  AddMonoidHomClass.isometry_of_norm _ v.norm_toComplex

lemma norm_complexClosure (x : AlgebraicClosure K) :
    ‖v.complexClosure x‖ = v.absClosure x := rfl

end IPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
