module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Range
public import Mathlib.Basic.Complex.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation

namespace BSD.Common

variable {R : Type} [CommRing R]

namespace GS

variable (A : GS R) (k : Type*) [CommRing k]
variable (F : Type) [CommRing F] [Algebra R F]

/-- Galois action on points, with coefficients. -/
def ptsRep : Representation k Gal(F/R) (k ⊗[ℤ] A.pts F) :=
  (Representation.ofDistribMulAction ℤ Gal(F/R) (A.pts F)).baseChange k

@[simp] theorem ptsRep_tmul (g : Gal(F/R)) (x : k) (P : A.pts F) :
    A.ptsRep k F g (x ⊗ₜ P) = x ⊗ₜ (g • P) := rfl

variable {k}

theorem ptAction_comm (e : k ⊗[ℤ] End A) (g : Gal(F/R)) (y : k ⊗[ℤ] A.pts F) :
    A.ptAction k (algebraMap R F) e (A.ptsRep k F g y) =
      A.ptsRep k F g (A.ptAction k (algebraMap R F) e y) :=
  ptAction_naturality _ e _ g.toAlgHom.comp_algebraMap y

/-- Galois action on projected points. -/
def projPtsRep (e : k ⊗[ℤ] End A) :
    Representation k Gal(F/R) (LinearMap.range (A.ptAction k (algebraMap R F) e)) :=
  rangeRep _ _ (A.ptAction_comm F e)

@[simp] theorem coe_projPtsRep (e : k ⊗[ℤ] End A) (g : Gal(F/R))
    (x : LinearMap.range (A.ptAction k (algebraMap R F) e)) :
    (A.projPtsRep F e g x).val = A.ptsRep k F g x := rfl

def projPtsRepOne : A.projPtsRep F 1 ≃ᵣ A.ptsRep k F :=
  rangeRep.equivFull (map_one _)

end GS

open _root_.Representation.IntertwiningMap Representation.IntertwiningMap in
private theorem finrank_intertwiner_congr {G T V W : Type*} [Monoid G]
    [AddCommGroup T] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ T] [Module ℂ V] [Module ℂ W]
    (τ : Representation ℂ G T) {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ ≃ᵣ σ) :
    Module.finrank ℂ (τ →ᵣ ρ) = Module.finrank ℂ (τ →ᵣ σ) := by
  refine LinearEquiv.finrank_eq (_root_.LinearEquiv.ofLinearMap
    (llcomp _ _ _ e.toIntertwiningMap)
    (llcomp _ _ _ e.symm.toIntertwiningMap) ?_ ?_)
  · ext f x
    exact e.apply_symm_apply (f x)
  · ext f x
    exact e.symm_apply_apply (f x)

namespace AV

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {T : Type*} [AddCommGroup T] [Module ℂ T]

def twistMultiplicity (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (τ : Representation ℂ Gal(F/K) T) :
    ℕ :=
  Module.finrank ℂ (τ →ᵣ A.projPtsRep F e)

theorem twistMultiplicity_one (A : AV K) (τ : Representation ℂ Gal(F/K) T) :
    A.twistMultiplicity 1 τ = Module.finrank ℂ (τ →ᵣ A.ptsRep ℂ F) :=
  finrank_intertwiner_congr τ (A.projPtsRepOne F)

/-- Projected point rank. -/
def projRank (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) : ℕ :=
  Module.finrank ℂ (LinearMap.range (A.ptAction ℂ (algebraMap K K) e))

theorem projRank_one_finrank (A : AV K) :
    A.projRank 1 = Module.finrank ℂ (ℂ ⊗[ℤ] A.pts K) :=
  (A.projPtsRepOne (k := ℂ) K).toLinearEquiv.finrank_eq

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
