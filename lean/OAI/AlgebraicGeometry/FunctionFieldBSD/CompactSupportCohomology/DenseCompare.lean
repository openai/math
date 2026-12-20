module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Dense

import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.SUL

/-!
# Étale comparison for the passage to a field completion
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Dense

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

open EtSite (map)

universe u

lemma bc_detect
    {K L F Ω : Type} [Field K] [Field L] [Field F] [Field Ω]
    [IsSepClosed F] [IsSepClosed Ω]
    {j : Sp Ω ⟶ Sp L} {g : Sp Ω ⟶ Sp F} {f : Sp L ⟶ Sp K} {i : Sp F ⟶ Sp K}
    [StrictUniqueLift i] [EtLocalBC.{u}]
    (sq : IsPullback j g f i)
    (A : CxSh.{_,u} (EtSite (Sp L))) :
    ((map f).counitCx A).Qiso := by
  let B := (map j).pullCx A
  let u := (map j).pullCxArrow A
  have ubc := EtLocalBC.push_bc sq A

  have qg : ((map g).counitCx B).Qiso := by
    intro x
    apply ((map g).pushToStalk_qiso B (p := map g x)
      (isStrictCenter_field _).etCenter).cancel_right
    rw [Geom.counit_pushToStalk]
    exact B.globalEval_qiso (isStrictCenter_field _).etCenter
  have qc : (u.comp ((map f).counitCx A)).Qiso := by
    rw [← u.counit_push (EtSite.cart sq)]
    exact qg.comp (CxSh.Arrow.IsPull.qiso ubc)
  let y : (Sp Ω).GeomPt := .ofPoint default
  refine CxSh.Arrow.qiso_of_center _ (fun x => ⟨map j y, Subsingleton.elim .., ?_⟩)
  exact ((map j).qiso_pullCxArrow A y).cancel_left (qc y)

variable {K L : Type} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] [Algebra K L]

lemma counit [EtLocalBC.{u}] (h : DenseRange (algebraMap K L))
    (hsep : ∀ y : L, IsSeparable K y → ∃ z : K, algebraMap K L z = y)
    (A : CxSh.{_,u} (EtSite (Sp L))) :
    ((map (Sp.map (algebraMap K L))).counitCx A).Qiso := by
  let Ω := SeparableClosure L
  let F := separableClosure K Ω
  have : IsSepClosure K F := by infer_instance
  have : Algebra.IsPushout K F L Ω := pushout h hsep
  have : IsSepClosed F := IsSepClosure.sep_closed K
  have := StrictUniqueLift.of_separable K F
  have sq : IsPullback (Sp.map (algebraMap L Ω)) (Sp.map (algebraMap F Ω))
      (Sp.map (algebraMap K L)) (Sp.map (algebraMap K F)) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout ..)).flip
  exact bc_detect sq A

public theorem compare [EtLocalBC.{max u 1}] (h : DenseRange (algebraMap K L))
    (hsep : ∀ y : L, IsSeparable K y → ∃ z : K, algebraMap K L z = y)
    {A : CxSh.{_,u} (EtSite (Sp K))} (hA : A.BoundedBelow) :
    (map (Sp.map (algebraMap K L))).Compare A := by
  let f := Sp.map (algebraMap K L)
  let F := map f
  let B := F.pullCx A
  have hB : B.BoundedBelow := hA.pullCx F
  let u := F.pullCxArrow A
  let v := F.Radjoint u rfl
  apply (F.qiso_rg_Radjoint_iff u rfl hB).mp
  suffices v.Qiso from this.rg
  have sq : ((F.Rcounit B).comp v.arrow).Qiso := by
    unfold v
    rw [Geom.Rcounit_Radjoint]
    exact (B.augment_qiso hB).arrow.comp (F.qiso_pullCxArrow A)
  let y : (Sp L).GeomPt := .ofPoint default
  refine v.qiso_of_center (fun x => ⟨F y, Subsingleton.elim .., ?_⟩)
  exact (counit h hsep B.god y).cancel_left (sq y)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Dense
