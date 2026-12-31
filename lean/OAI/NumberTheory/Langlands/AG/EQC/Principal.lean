module

public import OAI.NumberTheory.Langlands.AG.EQC.Basic
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.Bund
public import OAI.NumberTheory.Langlands.AG.SpaceRed

import OAI.NumberTheory.Langlands.AG.QC.TensorHom
import OAI.NumberTheory.Langlands.AG.QC.TensorIso
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.AG.QC.DenseTest

/-! # Testing identities at a principal point -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC
open Space QC
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {M N : EQC G}

lemma edge_iff (f g : M ⟶ N) {A} {a} {x y : X A} (e : G.Edge a x y) :
    (∀ v, f.hom.app x v = g.hom.app x v) ↔
    (∀ v, f.hom.app y v = g.hom.app y v) := by
  constructor
  · intro h w
    obtain ⟨v,rfl⟩ := (M.act_bij e).2 w
    rw [f.app_act,g.app_act,h]
  · intro h v
    exact (N.act_bij e).1 ((f.app_act e v).symm.trans
      ((h _).trans (g.app_act e v)))

public lemma ext_at_principal (hr : Reduced X) (hm : M.val.IsBundle) (hn : N.val.IsBundle)
    {f g : M ⟶ N}
    {K : Type} [Field K] [Algebra k K] {x : X (CommAlgCat.of k K)}
    (hx : G.PrincipalPoint (point x ⊥)) (e : ∀ v, f.hom.app x v = g.hom.app x v) :
    f = g := by
  let E : Bund X := ⟨_,hm⟩
  let s := Sec.ofHom (curry E ((tensorLid _).hom ≫ (f.hom - g.hom)))
  have aux {A} (y : X A) (v) :
      happ (s.eval y) v = f.hom.app y v - g.hom.app y v := by
    change f.hom.app y ((1 : A) • v) - g.hom.app y ((1 : A) • v) = _
    rw [one_smul]
  have iff {L : Type} [Field L] [Algebra k L] (y : X (CommAlgCat.of k L)) :
      point y ⊥ ∈ s.zeroSet ↔ ∀ v, f.hom.app y v = g.hom.app y v := by
    rw [Sec.zeroSet_field]
    refine ⟨fun h v => ?_, fun h => happ_ext fun v => ?_⟩
    · rw [← sub_eq_zero,← aux,h,zero_happ]
    · rw [aux,zero_happ,h,sub_self]
  have all : s.zeroSet = Set.univ := by
    refine hx (s.isClosed_zeroSet (hn.homObj E)) ?_ ((iff x).mpr e)
    intro a
    induction a using Pt.inductionField with
    | point K a =>
      rw [ptMap_point,ptMap_point,iff,iff]
      exact edge_iff f g (a := a) ⟨rfl,rfl⟩
  apply hom_ext
  apply hom_ext_dense hr hn
  refine dense_univ.mono ?_
  intro y _
  induction y using Pt.inductionField with
  | point K y => exact ⟨_,y,⊥,rfl,(iff y).mp (by simp [all])⟩

end OAI.NumberTheory.Langlands.AG.EQC
