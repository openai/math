module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.RawSpace.HaveComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ULApart
import OAI.NumberTheory.Langlands.ArrayBasic
import OAI.NumberTheory.Langlands.RankUL.ArrayUL
import OAI.NumberTheory.Langlands.RawPP.Height.TensorBound
import OAI.NumberTheory.Langlands.RankUL.HeightULExists
import OAI.NumberTheory.Langlands.HeightULBasic
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.RankUL.ULComplete
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.ULArr

/-!
# Closure under ultraproducts

Take the rank metric ultraproduct. The action is diagonal; local support
follows because a union of the supports over the index set is still local.
An apart pair in the UL can be represented by componentwise apart
families: given representatives, relocate by permutations fixing
the classes and making their supports disjoint. This works also for
recovery families of the variational height. Thus the rectangle axioms
pass to the UL.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

open Cardinal Filter Topology

section Raw

variable {I : Type}

private theorem mobileUL (U : UFrame I) (S : I → RawSpace ℝ) :
    ∃ (T : MobilePP ℝ) (Q : RankPP.UL U (fun i => (S i).toRankPP) T.toRankPP),
      ∀ (g : Sym) {a} (p : ∀ i, (S i).pred a), Q.cls (fun i => g • p i) = g • Q.cls p := by
  have b : RankPP.Bdd U (fun i => (S i).toRankPP) := fun a =>
    ⟨_, .of_forall fun i => ((S i).len_top a).le⟩
  obtain ⟨A,⟨Q⟩⟩ := b.exists_ul

  let F (g : Sym) : A.Emb A :=
    Q.mapEmb Q fun i => ⟨(S i).rename g, (S i).len_rename g⟩
  have c (g : Sym) {a} (p : ∀ i, (S i).pred a) :
      F g (Q.cls p) = Q.cls (fun i => g • p i) :=
    Q.mapEmb_cls ..
  refine ⟨{ toRankPP := A
            len_one := ?_
            rename := fun g => (F g).toHom
            rename_one := ?_
            rename_mul := ?_
            len_rename := fun g => (F g).len_app },
          Q, fun g _ p => (c g p).symm⟩
  · rw [← Q.cls_top]
    refine tendsto_nhds_unique (Q.tendsto_len _) ?_
    exact tendsto_const_nhds.congr (fun i => (S i).len_one.symm)
  · intro a x
    obtain ⟨p,rfl⟩ := Q.surj x
    simp [c]
  · intro g h a x
    obtain ⟨p,rfl⟩ := Q.surj x
    simp [c, mul_smul]

private theorem ambientUL (U : UFrame I) [U.CI] (S : I → RawSpace ℝ) (small : #I ≤ 𝔠) :
    ∃ (T : Space) (Q : RankPP.UL U (fun i => (S i).toRankPP) T.toRankPP),
      ∀ (g : Sym) {a} (p : ∀ i, (S i).pred a), Q.cls (fun i => g • p i) = g • Q.cls p := by
  obtain ⟨A,Q,c⟩ := mobileUL U S
  refine ⟨{ toMobilePP := A
            exists_local := ?_
            len_rect := ?_
            complete := Q.complete }, Q, c⟩

  · intro a x
    obtain ⟨p,rfl⟩ := Q.surj x
    obtain ⟨s,hs,hp⟩ := RawSpace.exists_joint_support small p
    refine ⟨s,hs,fun g hg => ?_⟩
    rw [← c]
    exact Q.cls_congr (.of_forall fun i => hp i g hg)
  · intro a b x y h
    obtain ⟨p,rfl⟩ := Q.surj x
    obtain ⟨q,rfl⟩ := Q.surj y
    obtain ⟨g,k,hg,hk,d⟩ := h.rename_family small p q
    rw [← hg, ← hk, ← c, ← c, ← Q.cls_rect]
    refine tendsto_nhds_unique (Q.tendsto_len _) ?_
    exact ((Q.tendsto_len _).mul (Q.tendsto_len _)).congr
      (fun i => ((S i).len_rect _ _ (d i)).symm)

end Raw

public instance haveComplete : RawSpace.HaveComplete where
  exists_complete S := by
    obtain ⟨T,Q,c⟩ := ambientUL UFrame.omega (fun _ => S) (by simpa using aleph0_lt_continuum.le)
    exact ⟨T, ⟨{ toHom := Q.diag
                 len_app := Q.len_diag
                 app_smul := fun g _ p => c g (fun _ => p) }⟩⟩


private theorem gaugeUL {I : Type} {U : UFrame I} [U.CI] {S : I → Space} {T : Space}
    (Q : RankPP.UL U (fun i => (S i).toRankPP) T.toRankPP)
    (small : #I ≤ 𝔠)
    (c : ∀ (g : Sym) {a} (p : ∀ i, (S i).pred a), Q.cls (fun i => g • p i) = g • Q.cls p)
    (h : ∀ i, (S i).Gauge) :
    ∃ k : T.Gauge, Q.IsHeightUL (fun i => (h i).toHeight) k.toHeight := by
  obtain ⟨k,hk⟩ := Q.exists_height (fun i => (h i).toHeight)
  have smul_le (g : Sym) {a} (x : T.pred a) : k (g • x) ≤ k x := by
    obtain ⟨p,rfl,t⟩ := hk.recover x
    rw [← c]
    exact hk.le _ (by simpa)
  have bound {a b} (x : T.pred a) (y : T.pred b) (d : Apart x y) :
      k.TensorBound x y (k x) (k y) := by
    obtain ⟨p,rfl,t⟩ := hk.recover x
    obtain ⟨q,rfl,u⟩ := hk.recover y
    obtain ⟨f,g,hf,hg,d'⟩ := d.rename_family small p q
    have cp := (c f p).trans hf
    have cq := (c g q).trans hg

    rw [← cp, ← cq]
    refine .of_limit (k := fun i => (h i).toHeight)
      (X := fun i => h i (f • p i)) (Y := fun i => h i (g • q i))
      (by simpa [cp]) (by simpa [cq])
      (Q.tendsto_len _) (Q.tendsto_len _) ?_ ?_ ?_ ?_
    · intro w; rw [← Q.cls_top]; exact Q.tendsto_len _
    · exact .of_forall fun i => ⟨(h i).rect_le _ _ (d' i), (h i).corect_le _ _ (d' i)⟩
    · rw [← Q.cls_rect]
      exact fun t => hk.le_of_le _ t
    · rw [← Q.cls_corect]
      exact fun t => hk.le_of_le _ t
  refine ⟨{ toHeight := k
            lsc := hk.lsc
            val_smul := ?_
            rect_le := fun x y d => (bound x y d).rect
            corect_le := fun x y d => (bound x y d).corect }, hk⟩
  intro g a x
  exact le_antisymm (smul_le ..) (by simpa using smul_le g⁻¹ (g • x))

public instance ulExists : ULExists where
  exists_ul U _ S small := by
    obtain ⟨T,Q,c⟩ := ambientUL U (fun i => (S i).toRawSpace) small
    choose g hg using gaugeUL (S := S) Q small c
    exact ⟨T, ⟨⟨Q, small, c, g, hg⟩⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
