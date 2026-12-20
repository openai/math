module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineFP
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Tensor
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pi
import OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.Tensor
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Sections over affine opens of tensor products; stability of QC and FP
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry Function
open scoped TensorProduct

/-- Two finitely presented modules have finitely presented tensor product. -/
lemma Module.FinitePresentation.tensor (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [FinitePresentation R M] [FinitePresentation R N] :
    FinitePresentation R (M ⊗[R] N) := by
  -- as in Mathlib.Algebra.Module.FinitePresentation base change instance
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' R N
  have : Module.Finite R (LinearMap.ker f) :=
    .of_fg (Module.FinitePresentation.fg_ker f hf)
  have : FinitePresentation R (M ⊗[R] (Fin n → R)) :=
    .of_equiv (TensorProduct.piScalarRight R R M (Fin n)).symm
  refine Module.finitePresentation_of_surjective (f.lTensor M)
    (LinearMap.lTensor_surjective M hf) ?_
  rw [LinearMap.exact_iff.mp (lTensor_exact M f.exact_subtype_ker_map hf)]
  exact Module.Finite.iff_fg.mp inferInstance

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {U : X.Opens} (M N : X.Mod)

def secTensor (U : X.Opens) :
    M.Sec U ⊗[X.𝒪.Sec U] N.Sec U →ₗ[X.𝒪.Sec U] (M.tensor N).Sec U :=
  TensorProduct.lift ((M.tmul N).sec U)

lemma secTensor_tmul (s : M.Sec U) (t : N.Sec U) (x : X) (hx) :
    M.secTensor N U (s ⊗ₜ[X.𝒪.Sec U] t) x hx = s x hx ⊗ₜ[X.𝒪 x] t x hx := rfl

variable {M N}

lemma models_secTensor (h : M.SecModels U) (h' : N.SecModels U) :
    (M.tensor N).Models U (RingHom.id _) (M.secTensor N U) where
  bc x hx := by
    have e : (fun t => M.secTensor N U t x hx) =
        TensorProduct.map (M.germ U x hx) (N.germ U x hx) := by
      change ⇑(((M.tensor N).germ U x hx).comp (M.secTensor N U)) = _
      funext t
      induction t with
      | tmul => rfl
      | add _ _ a b => rw [map_add, map_add, a, b]
    rw [e]; exact OAI.NumberTheory.Transcendence.PeriodRelations.Ogus.tensorBC (h.bc x hx) (h'.bc x hx)

lemma bijective_secTensor (h : M.QC) (h' : N.QC) (hU : IsAffineOpen U) :
    Bijective (M.secTensor N U) :=
  (models_secTensor (h.secModels hU) (h'.secModels hU)).bijective hU.affineData

lemma QC.tensor (h : M.QC) (h' : N.QC) : (M.tensor N).QC := by
  intro x
  obtain ⟨U,hU,hx,-⟩ := exists_affine (x := x) Filter.univ_mem
  exact (models_secTensor (h.secModels hU) (h'.secModels hU)).qcAt hx

lemma FP.tensor (h : M.FP) (h' : N.FP) : (M.tensor N).FP := by
  intro x
  obtain ⟨U,hU,hx,-⟩ := exists_affine (x := x) Filter.univ_mem
  have := h.finitePresentation_sec hU
  have := h'.finitePresentation_sec hU
  have := Module.FinitePresentation.tensor (X.𝒪.Sec U) (M.Sec U) (N.Sec U)
  exact (models_secTensor (h.qc.secModels hU) (h'.qc.secModels hU)).fpAt hx

section Pi
variable {ι : Type} [Finite ι] {P : ι → X.Mod}

lemma QC.pi (h : ∀ i, (P i).QC) : (pi P).QC := by
  intro x
  obtain ⟨U,hU,hx,-⟩ := exists_affine (x := x) Filter.univ_mem
  have e : (ModSh.pi P).Models U (RingHom.id _) (piSec P U).symm.toLinearMap :=
    ⟨fun y hy => IsBC.pi fun i => ((h i).secModels hU).bc y hy⟩
  exact e.qcAt hx

lemma FP.pi (h : ∀ i, (P i).FP) : (pi P).FP := by
  apply fp_of_sec (QC.pi fun i => (h i).qc)
  intro U hU
  have := fun i => (h i).finitePresentation_sec hU
  exact .of_equiv (piSec P U).symm

end Pi

end OAI.NumberTheory.Transcendence.ModSh
