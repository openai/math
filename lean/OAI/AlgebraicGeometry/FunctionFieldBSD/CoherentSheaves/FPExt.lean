module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineFP
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsExact

/-!
# Extensions of quasi-coherent and finitely presented modules
-/

open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh.ShortExact

variable {X : Scheme.{0}} {M N P : X.Mod} {f : M.Hom N} {g : N.Hom P}
variable (s : ShortExact f g)
include s

variable {U : X.Opens}

private lemma affine (hM : M.QC) (hu : IsAffineOpen U) :
    OAI.NumberTheory.Transcendence.MixedTate.KTheory.ShortExact (f.sec U) (g.sec U) where
  inj := (f.homRegOn U).injective_sec_of fun x _ ↦ s.inj x
  surj := s.surjective_sec U (hM.acyclicOn hu)
  exact := (f.homRegOn U).exact_sec_of_injective (g.homRegOn U)
    (fun x _ ↦ s.inj x) (fun x _ ↦ s.exact x)

private lemma sec_middle (hM : M.QC) (hP : P.QC) (hu : IsAffineOpen U) :
    N.SecModels U := by
  rw [secModels_iff]
  intro x hx
  have m := secModels_iff.mp (hM.secModels hu) x hx
  have p := secModels_iff.mp (hP.secModels hu) x hx
  have a := s.affine hM hu
  exact IsBC.five 0 (f.sec U) (g.sec U) 0 0 (f x) (g x) 0
    (M.germ U x hx) (M.germ U x hx) _ (P.germ U x hx) (P.germ U x hx)
    (hu.affineData.germ_flat _ _)
    (by simp) (fun _ ↦ rfl) (fun _ ↦ rfl) (by simp)
    ((LinearMap.exact_zero_iff_injective ..).mpr a.inj)
    a.exact
    ((LinearMap.exact_zero_iff_surjective ..).mpr a.surj)
    ((LinearMap.exact_zero_iff_injective ..).mpr (s.inj x))
    (s.exact x)
    ((LinearMap.exact_zero_iff_surjective ..).mpr (s.surj x))
    m m p p

/-- Quasi-coherent modules are closed under extensions. -/
public lemma qc_middle (hM : M.QC) (hP : P.QC) : N.QC := by
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_affine (x := x) Filter.univ_mem
  exact (secModels_iff_qcAt hU).mp (s.sec_middle hM hP hU) x hx

/-- Modules of finite presentation are closed under extensions. -/
public lemma fp_middle (hM : M.FP) (hP : P.FP) : N.FP := by
  refine fp_of_sec (s.qc_middle hM.qc hP.qc) fun U hu ↦ ?_
  have := hM.finitePresentation_sec hu
  have := hP.finitePresentation_sec hu
  exact (s.affine hM.qc hu).finitePresentation

end OAI.NumberTheory.Transcendence.ModSh.ShortExact
