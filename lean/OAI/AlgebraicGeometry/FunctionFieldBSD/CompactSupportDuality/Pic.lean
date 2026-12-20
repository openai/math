module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.AffineVB
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Vanishing of Pic for PID -/

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Module

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

variable {X : Scheme.{0}} [IsAffine X]


private lemma unit {ι R : Type*} [CommRing R] (b : Basis ι R R) (i : ι) : IsUnit (b i) := by
  classical
  rw [isUnit_iff_exists_inv]
  exact ⟨b.coord i 1, by rw [← smul_eq_mul,← map_smul]; simp⟩

private lemma pic_zero [IsDomain (X.𝒪.Sec ⊤)] [IsPrincipalIdealRing (X.𝒪.Sec ⊤)]
    (L : X.Line) (x : X) : X.pic L = 0 := by
  have h := isAffineOpen_top X
  have := L.fp.finitePresentation_sec h
  have := L.vb.flat_sec h
  have : Free (X.𝒪.Sec ⊤) (L.toMod.Sec ⊤) := free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis (X.𝒪.Sec ⊤) (L.toMod.Sec ⊤)
  have bc (y : X) := L.qc.isBC_germ h y (by exact ⟨trivial⟩)
  have : Nontrivial (L.toMod x) := inferInstanceAs (Nontrivial (X.Os x))
  obtain ⟨i⟩ := ((bc x).basis b).index_nonempty
  let s : X.Raw := fun y => L.toMod.germ ⊤ y ⟨trivial⟩ (b i)
  have us : IsUnit s := Pi.isUnit_iff.mpr fun y => by
    have := unit ((bc y).basis b) i
    rw [IsBC.basis_apply] at this
    exact this
  rw [LineBundle.Reg.eq_principalLine (L := L) (u := us.unit), Scheme.pic_principalLine]

  intro y
  change L.toMod.RegAt y s
  exact ⟨⊤, trivial, (b i).good⟩

public theorem pic_sp_pid (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    Subsingleton (Spec (CommRingCat.of R)).Pic := by
  let X := Spec (CommRingCat.of R)
  let e : X.𝒪.Sec ⊤ ≃+* R :=
    (X.secEquiv ⊤).symm.trans (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  have : IsDomain (X.𝒪.Sec ⊤) := Function.Injective.isDomain e e.injective
  have := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  obtain ⟨x⟩ : Nonempty X := inferInstance
  apply subsingleton_of_forall_eq 0
  intro c
  obtain ⟨L,rfl⟩ := X.pic_surjective c
  exact pic_zero L x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
