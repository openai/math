module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Interface to rational étale cohomology

To keep transitive imports/compilation under control, this file specifies only
the raw datum of the functors and the finite dimensionality input; concrete
model and classical proof obligations live apart. Conclusions about étale
cohomology require instantiating with the actual functors.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Opposite

/-- Interface for constant coefficients étale cohomology. -/
class Cohomology where
  H (l : ℕ) [Fact l.Prime] (i : ℕ) : (Space ℤ)ᵒᵖ ⥤ ModuleCat.{1} ℚ_[l]

export Cohomology (H)

/-- The fiber regarded as an absolute space. -/
abbrev Var.fiber {R : Type} [CommRing R] (X : Var R)
    (K : Type) [Field K] [Algebra R K] : Space ℤ :=
  pb X.obj.hom (sp (algebraMap R K))

/-- Finite dimensionality for smooth proper varieties on geometric fibers
of characteristic different from l. -/
class FiniteDimensionality [Cohomology] : Prop where
  finite (l : ℕ) [Fact l.Prime] (i : ℕ) {R : Type} [CommRing R] (X : Var R)
    (K : Type) [Field K] [Algebra R K] [IsAlgClosed K] [NeZero (l : K)] :
    FiniteDimensional ℚ_[l] ((H l i).obj (op (X.fiber K)))

namespace Cohomology

variable [Cohomology] (l : ℕ) [Fact l.Prime] (i : ℕ)

abbrev space (U : Space ℤ) : ModuleCat.{1} ℚ_[l] := (H l i).obj (op U)

/-- A small copy, in case of finite dimension. -/
def small (U : Space ℤ) : ModuleCat.{0} ℚ_[l] :=
  .of _ (Fin (Module.finrank ℚ_[l] (space l i U)) → ℚ_[l])

instance small_finite (U : Space ℤ) : FiniteDimensional ℚ_[l] (small l i U) :=
  inferInstanceAs <| FiniteDimensional ℚ_[l] (Fin _ → ℚ_[l])

def iso (U : Space ℤ) [FiniteDimensional ℚ_[l] (space l i U)] :
    small l i U ≃ₗ[ℚ_[l]] space l i U :=
  (Module.finBasis ℚ_[l] (space l i U)).equivFun.symm

variable {U V W : Space ℤ}
  [FiniteDimensional ℚ_[l] (space l i U)]
  [FiniteDimensional ℚ_[l] (space l i V)]
  [FiniteDimensional ℚ_[l] (space l i W)]

def pull (f : U ⟶ V) : small l i V →ₗ[ℚ_[l]] small l i U :=
  (iso l i U).symm.toLinearMap ∘ₗ ((H l i).map f.op).hom ∘ₗ (iso l i V).toLinearMap

lemma iso_pull (f : U ⟶ V) (v : small l i V) :
    iso l i U (pull l i f v) = (H l i).map f.op (iso l i V v) :=
  LinearEquiv.apply_symm_apply _ _

lemma pull_id : pull l i (𝟙 U) = LinearMap.id := by
  ext v
  apply (iso l i U).injective
  rw [iso_pull, op_id, (H l i).map_id]
  rfl

lemma pull_comp (f : U ⟶ V) (g : V ⟶ W) :
    pull l i (f ≫ g) = pull l i f ∘ₗ pull l i g := by
  ext v
  apply (iso l i U).injective
  rw [LinearMap.comp_apply, iso_pull, iso_pull, iso_pull, op_comp, Functor.map_comp]
  rfl

end Cohomology

namespace Var

open NumberTheory.Langlands

variable {R : Type} [CommRing R] (X : Var R)
variable (l : ℕ) [Fact l.Prime] (i : ℕ)
variable {K : Type} [Field K] [Algebra R K]

/-- Contravariant action on the geometric fibre. -/
def galMap (g : K ≃ₐ[R] K) : X.fiber K ⟶ X.fiber K :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ sp g)
    (by
      rw [Category.assoc, ← sp_comp,
        show (g : K →+* K).comp (algebraMap R K) = algebraMap R K
          from RingHom.ext g.commutes]
      exact pb.condition ..)

variable {X} {Y Z : Var R} (K)

def fiberMap (f : X.obj ⟶ Y.obj) : X.fiber K ⟶ Y.fiber K :=
  pb.lift (pb.fst .. ≫ f.left) (pb.snd ..)
    (by rw [Category.assoc, Over.w]; exact pb.condition ..)

attribute [local instance] FiniteDimensionality.finite

variable [Cohomology] [FiniteDimensionality] [IsAlgClosed K] [NeZero (l : K)]

variable (X) in
/-- Galois representation on geometric cohomology. -/
def realization : FRep ℚ_[l] (K ≃ₐ[R] K) where
  V := Cohomology.small l i (X.fiber K)
  ρ := {
    toFun := fun g => Cohomology.pull l i (X.galMap g)
    map_one' := Cohomology.pull_id l i
    map_mul' := fun g h => Cohomology.pull_comp l i (X.galMap g) (X.galMap h)
  }

/-- Pullback on Galois representations. -/
def pull (f : X.obj ⟶ Y.obj) :
    (Y.realization l i K).Hom (X.realization l i K) where
  toLinearMap := Cohomology.pull l i (fiberMap K f)
  isIntertwining' g :=
    (Cohomology.pull_comp l i (fiberMap K f) (Y.galMap g)).symm.trans
      (Cohomology.pull_comp l i (X.galMap g) (fiberMap K f))

lemma pull_id :
    pull l i K (𝟙 X.obj) = Representation.IntertwiningMap.id _ := by
  apply Representation.IntertwiningMap.ext
  exact Cohomology.pull_id l i (U := X.fiber K)

lemma pull_comp (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    pull l i K (f ≫ g) = (pull l i K f).comp (pull l i K g) := by
  apply Representation.IntertwiningMap.ext
  exact Cohomology.pull_comp l i (fiberMap K f) (fiberMap K g)

end Var

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
