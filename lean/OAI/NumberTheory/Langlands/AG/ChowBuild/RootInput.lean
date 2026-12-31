module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Window
public import OAI.NumberTheory.Langlands.AG.ChowBuild.CapRoot
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.Projective
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.Push
import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.AG.PerfectionStage
import OAI.NumberTheory.Langlands.AG.QC.LocalFree
import OAI.NumberTheory.Langlands.AG.PushAffine
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Local Frobenius and root transport inputs
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

private lemma onto (σ : k →+* k) (h : Function.Surjective σ) (A : CommAlgCat.{0} k) :
    IsIso (Spec.toBaseChange σ A) := by
  rw [Space.isIso_iff_bijective]
  intro B
  constructor
  · intro f g e
    change @Eq (A ⟶ B) f g
    ext x
    exact congrArg (fun t : restrictAlg σ A ⟶ restrictAlg σ B => t x) e
  · intro f
    let g : A →ₐ[k] B := {
      f.hom.toRingHom with
      commutes' := fun r => by
        obtain ⟨r,rfl⟩ := h r
        exact f.hom.commutes r
    }
    exact ⟨CommAlgCat.ofHom g,rfl⟩

lemma flatRoot : FlatRoot k where
  ofPoint_flat p _ _ _ X A x h := by
    let σ : k →+* k := rootTwist p
    let t := Spec.toBaseChange σ A
    let f := ofPoint (X := X) (A := restrictAlg σ A) x
    have : IsIso t := onto σ (pfrobEquiv k p).symm.surjective A
    have h' : Flat (t ≫ f.baseChange σ) := h
    have b := (BaseStable.of_iso Flat (inv t)).comp h'
    rw [IsIso.inv_hom_id_assoc] at b
    have c : Flat (f.baseChange ((pfrobEquiv k p).toRingHom.comp σ)) := b.baseChange (pfrobEquiv k p).toRingHom
    have e : (pfrobEquiv k p).toRingHom.comp σ = RingHom.id _ := by
      ext a; exact (pfrobEquiv k p).apply_symm_apply a
    rw [e] at c
    exact c

lemma openQP [AmpleAPI] : OpenQP k where
  qp {X Y} _ {j} h := by
    have := ((QP.finiteType Y).comp (FiniteType.of_isIso (ptIso k).hom)).noetherian
    have := h.noetherian
    exact (h.immersion.quasiProjMap (quasiCompact_of_noetherian j)).qp_of_target

variable [ChowField k]
local notation "p" => ringChar k

open QC

lemma localFr : LocalFr k where
  local_free {Y} _ hy y := by
    obtain ⟨c,q,rfl⟩ := Chart.cover y
    obtain ⟨s,hs,n,⟨e⟩⟩ :=
      ((frobPush_unit_isBundle p hy).local_free c.x q).exists_away
    obtain ⟨r,rfl⟩ := exists_primeMap_toAway hs
    let f := ofPoint (Y.map (toAway s) c.x)
    have hf : OpenImm f := by
      rw [show f = _ from ofPoint_map ..]
      exact (openImm_toAway _).comp c.isChart
    refine ⟨_,f,hf,?_,n,?_⟩
    · unfold f
      rw [range_ptMap_ofPoint]
      exact ⟨r, point_map ..⟩
    · have t := hf.etale.rootProj p
      have a := affine_rootProjHom p Y
      have := a.hasPush
      have := (a.base t).hasPush
      have := a.isIso_pullPushMap t (unit _)
      exact ⟨(asIso (pullPushMap t.toCommSq (unit _))).symm ≪≫ e⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
