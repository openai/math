module

public import OAI.NumberTheory.Langlands.FRep.MatrixIso

/-!
# Representations by matrices

`FRep.toMatrix`, `FRep.ofMatrix`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep
noncomputable section

open Module

variable {k : Type} [Field k] {G : Type*} [Group G]
variable (X : FRep k G)

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k X)

/-- Put a representation into a basis. -/
def toMatrix : G →* Matrix ι ι k :=
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp X.ρ

theorem toMatrix_apply (g : G) : X.toMatrix b g = LinearMap.toMatrix b b (X.ρ g) := rfl

theorem mulVec_toMatrix (g : G) (x : X) :
    (X.toMatrix b g).mulVec (b.equivFun x) = b.equivFun (X.ρ g x) := by
  rw [toMatrix_apply, b.equivFun_apply, LinearMap.toMatrix_mulVec_repr, b.equivFun_apply]

theorem char_eq_trace_toMatrix (g : G) :
    X.char g = Matrix.trace (X.toMatrix b g) :=
  LinearMap.trace_eq_matrix_trace k b _

theorem toMatrix_baseChange (L : Type) [Field L] [Algebra k L] :
    (X.baseChange L).toMatrix (Algebra.TensorProduct.basis L b) =
      (algebraMap k L).mapMatrix.toMonoidHom.comp (X.toMatrix b) :=
  MonoidHom.ext fun g => LinearMap.toMatrix_baseChange L (X.ρ g) b b

variable {X} in
theorem iso_of_toMatrix {Y : FRep k G} (c : Basis ι k Y)
    (h : X.toMatrix b = Y.toMatrix c) : X.Iso Y :=
  iso_of_toMatrix_eq b c (DFunLike.congr_fun h)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : G →* Matrix ι ι k)

/-- Matrix action on column vectors as a bundled representation. -/
@[instance_reducible]
def ofMatrix : FRep k G :=
  of (Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp M)

theorem ofMatrix_ρ (g : G) : (ofMatrix M).ρ g = Matrix.toLin' (M g) := rfl

theorem ofMatrix_ρ_apply (g : G) (x : ι → k) :
    (ofMatrix M).ρ g x = (M g).mulVec x :=
  Matrix.toLin'_apply _ _

/-- The coordinate basis in `ofMatrix M`. -/
@[instance_reducible]
def ofMatrixBasis : Basis ι k (ofMatrix M) :=
  Pi.basisFun k ι

theorem toMatrix_ofMatrixBasis :
    (ofMatrix M).toMatrix (ofMatrixBasis M) = M := by
  refine MonoidHom.ext fun g => ?_
  change LinearMap.toMatrix (Pi.basisFun k ι) (Pi.basisFun k ι) (Matrix.toLin' (M g)) = M g
  rw [LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrix'.apply_symm_apply _

theorem iso_ofMatrix (b : Basis ι k X) : X.Iso (ofMatrix (X.toMatrix b)) :=
  iso_of_toMatrix b (ofMatrixBasis _) (toMatrix_ofMatrixBasis _).symm

theorem char_ofMatrix (g : G) :
    (ofMatrix M).char g = Matrix.trace (M g) := by
  rw [char_eq_trace_toMatrix _ (ofMatrixBasis M), toMatrix_ofMatrixBasis]

theorem baseChange_ofMatrix_iso (L : Type) [Field L] [Algebra k L] :
    ((ofMatrix M).baseChange L).Iso
      (ofMatrix ((algebraMap k L).mapMatrix.toMonoidHom.comp M)) :=
  iso_of_toMatrix (Algebra.TensorProduct.basis L (ofMatrixBasis M)) (ofMatrixBasis _) <| by
    rw [toMatrix_baseChange, toMatrix_ofMatrixBasis, toMatrix_ofMatrixBasis]

theorem _root_.OAI.NumberTheory.Langlands.Matrix.exists_hom_lift
    {G : Type*} {ι : Type*} {R : Type*} {S : Type*} [Monoid G] [Semiring R] [Semiring S]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι S)
    (f : R →+* S) (hf : Function.Injective f)
    (h : ∀ g i j, ρ g i j ∈ Set.range f) :
    ∃ φ : G →* Matrix ι ι R, f.mapMatrix.toMonoidHom.comp φ = ρ := by
  choose m hm using h
  let A (g : G) : Matrix ι ι R := Matrix.of (m g)
  have himg g : f.mapMatrix (A g) = ρ g := Matrix.ext fun i j => hm g i j
  have hinj : Function.Injective (f.mapMatrix (m := ι)) :=
    fun _ _ e => Matrix.ext fun i j => hf (congrArg (fun a => a i j) e)
  have h1 : A 1 = 1 := hinj (by rw [himg, map_one, map_one])
  have hm (x y : G) : A (x * y) = A x * A y :=
    hinj (by rw [map_mul, himg, himg, himg, map_mul])
  exact ⟨.mk ⟨A, h1⟩ hm, MonoidHom.ext himg⟩

theorem map_ofMatrix_iso {L : Type} [Field L] (f : k →+* L) :
    ((ofMatrix M).map f).Iso (ofMatrix (f.mapMatrix.toMonoidHom.comp M)) := by
  let := f.toAlgebra
  exact baseChange_ofMatrix_iso M L

/-- Descent by a basis with entries in the smaller field. -/
theorem exists_map_iso_of_toMatrix {l : Type} [Field l] (b : Basis ι k X) (f : l →+* k)
    (h : ∀ g i j, X.toMatrix b g i j ∈ Set.range f) :
    ∃ Y : FRep l G, (Y.map f).Iso X := by
  obtain ⟨φ, hφ⟩ := Matrix.exists_hom_lift (X.toMatrix b) f f.injective h
  refine ⟨ofMatrix φ, (map_ofMatrix_iso φ f).trans ?_⟩
  rw [hφ]
  exact (X.iso_ofMatrix b).symm
