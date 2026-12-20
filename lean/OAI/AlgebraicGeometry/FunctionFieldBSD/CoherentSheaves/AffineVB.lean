module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineFP
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Vector bundles on affine opens -/

@[expose] public section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod} {U : X.Opens}

lemma SecModels.flat_sec (hm : M.SecModels U) (hU : IsAffineOpen U)
    (h : ∀ x ∈ U, Module.Flat (X.𝒪 x) (M x)) :
    Module.Flat (X.𝒪.Sec U) (M.Sec U) := by
  -- Adapted from FlatOver.flat_sec (QC.SectionsBC)
  let x (p : Ideal (X.𝒪.Sec U)) [p.IsMaximal] :=
    hU.affineData.toSpec.symm ⟨p, inferInstance⟩
  let := M.germModule U
  have loc (p : Ideal (X.𝒪.Sec U)) [p.IsMaximal] :
      IsLocalizedModule.AtPrime p (M.germLinear U (x p)) := by
    have e : (hU.affineData.toSpec (x p)).asIdeal = p :=
      congrArg PrimeSpectrum.asIdeal (hU.affineData.toSpec.apply_symm_apply _)
    simpa only [e] using (secModels_iff_loc hU.affineData).mp hm (x p)
  refine @Module.flat_of_isLocalized_maximal _ (X.𝒪.Sec U) _ _ _ _ _ _ _ _
    (fun p _ => M (x p)) _ _ _ _ (fun p _ => M.germLinear U (x p)) loc ?_
  intro p _
  let := (X.𝒪.germ U (x p) ⟨(x p).property⟩).toAlgebra
  have : IsScalarTower (X.𝒪.Sec U) (X.𝒪 (x p)) (M (x p)) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : Module.Flat (X.𝒪.Sec U) (X.𝒪 (x p)) := hU.affineData.germ_flat _ _
  have := h _ (x p).property
  exact Module.Flat.trans _ (X.𝒪 (x p)) (M (x p))

lemma VB.flat_sec (hm : M.VB) (hU : IsAffineOpen U) : Module.Flat (X.𝒪.Sec U) (M.Sec U) := by
  apply (hm.fp.qc.secModels hU).flat_sec hU
  intro x _
  have := (hm x).free
  infer_instance

lemma VB.projective_sec (hm : M.VB) (hU : IsAffineOpen U) :
    Module.Projective (X.𝒪.Sec U) (M.Sec U) := by
  have := hm.fp.finitePresentation_sec hU
  have := hm.flat_sec hU
  exact Module.Flat.projective_of_finitePresentation

lemma FP.vb_of_flat_sec (hm : M.FP)
    (h : ∀ U : X.Opens, IsAffineOpen U → Module.Flat (X.𝒪.Sec U) (M.Sec U)) :
    M.VB := by
  intro x
  have : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  obtain ⟨U,hU,hx,_⟩ := exists_affine (x := x) Filter.univ_mem
  have := h U hU
  exact (hm x).vbAt_of_flat (hm.qc.isBC_germ hU x ⟨hx⟩).flat

end OAI.NumberTheory.Transcendence.ModSh
