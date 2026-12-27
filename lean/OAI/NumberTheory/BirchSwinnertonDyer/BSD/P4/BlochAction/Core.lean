module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Point


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction

open CategoryTheory BSD.Common Matrix
open scoped TensorProduct

structure Core (A : AV ℚ) [A.BlochSetup] where
  d : ℕ
  d_pos : 0 < d
  d_one : A.dual.torsCount ∣ A.blochMult → d = 1
  lift : End A.toGS →+ End A.G
  lift_mul (f g) : lift f * lift g = d • lift (f * g)
  lift_one : lift 1 = d • (1 : End A.G)
  proj (f) : forgetEnd (lift f) ≫ A.projG = d • (A.projG ≫ forgetEnd f)
  torus : End A.toGS →+* Matrix (Fin A.rank) (Fin A.rank) ℤ
  tor (f) (i : Fin A.rank) :
    A.torG i ≫ forgetEnd (lift f) = d • ∑ j, torus f j i • A.torG j
  coords : (ℂ ⊗[ℤ] A.pts ℚ) ≃ₗ[ℂ] (Fin A.rank → ℂ)
  comm (f) (x) :
    (torus f).map (Int.castRingHom ℂ) *ᵥ coords x =
      coords (A.ptAction ℂ (algebraMap ℚ ℚ) (1 ⊗ₜ f) x)
  act : ℂ ⊗[ℤ] End A.toGS →ₐ[ℂ] ℂ ⊗[ℤ] End A.G
  act_tmul (z : ℂ) (f) : act (z ⊗ₜ f) = (z / d) ⊗ₜ lift f

/-!
## Coordinate representation
-/

noncomputable section

section matrix

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
  (e : V ≃ₗ[ℂ] (ι → ℂ))

/-- Conjugate an operator to matrix coordinates. -/
def coordinate : Module.End ℂ V ≃ₐ[ℂ] Matrix ι ι ℂ :=
  (e.conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv'

lemma coordinate_eq {f : Module.End ℂ V} {M : Matrix ι ι ℂ}
    (h : ∀ x, M *ᵥ e x = e (f x)) :
    coordinate e f = M := by
  apply Matrix.toLinAlgEquiv'.injective
  rw [coordinate, AlgEquiv.trans_apply, Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  refine LinearMap.ext fun y => ?_
  rw [LinearEquiv.conjAlgEquiv_apply, Matrix.toLinAlgEquiv'_apply]
  obtain ⟨x,rfl⟩ := e.surjective y
  simp [h]

/-- A point projector of rank r in coordinates identifies a direct summand
of coordinate space of dimension r. -/
lemma coordinate_factor {f : Module.End ℂ V} (hf : IsIdempotentElem f) :
    ∃ (L : Matrix ι (Fin (Module.finrank ℂ (LinearMap.range f))) ℂ)
      (R : Matrix (Fin (Module.finrank ℂ (LinearMap.range f))) ι ℂ),
      L * R = coordinate e f ∧ R * L = 1 := by
  have : Module.Finite ℂ V := Module.Finite.equiv e.symm
  let d := (Module.finBasis ℂ (LinearMap.range f)).equivFun
  let l := e.toLinearMap ∘ₗ (LinearMap.range f).subtype ∘ₗ d.symm.toLinearMap
  let r := d.toLinearMap ∘ₗ LinearMap.rangeRestrict f ∘ₗ e.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : l ∘ₗ r = e.conjAlgEquiv ℂ f := by
      refine LinearMap.ext fun x => ?_
      simp [l, r]
    rw [this]; rfl
  · rw [← LinearMap.toMatrix'_comp]
    have : r ∘ₗ l = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, r, l, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Submodule.coe_subtype, LinearMap.id_apply]
      apply d.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      exact (LinearMap.IsIdempotentElem.mem_range_iff hf).mp (d.symm x).property
    rw [this, LinearMap.toMatrix'_id]

end matrix

section integral

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

lemma integral_of_cast (ρ : R →+* Matrix ι ι ℂ) (M : R → Matrix ι ι ℤ)
    (h : ∀ x, ρ x = (M x).map (Int.castRingHom ℂ)) :
    ∃ M' : R →+* Matrix ι ι ℤ, ∀ x, M' x = M x := by
  let p : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
  change ∀ x, ρ x = p (M x) at h
  have hp : Function.Injective p := by
    intro x y h
    ext i j
    apply Int.cast_injective (α := ℂ)
    exact congrArg (fun z => z i j) h
  exact ⟨{
    toFun := M
    map_one' := hp (by rw [← h, map_one, map_one])
    map_zero' := hp (by rw [← h, map_zero, map_zero])
    map_add' x y := hp (by rw [← h, map_add, map_add, ← h, ← h])
    map_mul' x y := hp (by rw [← h, map_mul, map_mul, ← h, ← h])
  }, fun _ => rfl⟩

end integral

variable {A : AV ℚ} [A.BlochSetup]

def Core.matrix (c : Core A) :
    ℂ ⊗[ℤ] End A.toGS →ₐ[ℂ] Matrix (Fin A.rank) (Fin A.rank) ℂ :=
  (coordinate c.coords).toAlgHom.comp (A.ptAction ℂ (algebraMap ℚ ℚ))

lemma Core.matrix_tmul (c : Core A) (z : ℂ) (f : End A.toGS) :
    c.matrix (z ⊗ₜ f) = z • (c.torus f).map (Int.castRingHom ℂ) := by
  have h : c.matrix (1 ⊗ₜ f) = (c.torus f).map (Int.castRingHom ℂ) :=
    coordinate_eq _ (c.comm f)
  rw [← h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction
