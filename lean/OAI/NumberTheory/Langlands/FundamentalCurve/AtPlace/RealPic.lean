module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Generation
public import OAI.NumberTheory.Langlands.MotionWeil
import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.Signs
import OAI.NumberTheory.Langlands.LocalWeil.ClassPolar
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# Identifying Picard at real stabilizers
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open GroupTheory.Langlands Langlands

open _root_.NumberField _root_.MeasureTheory Langlands.GlobalLanglandsGroup Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [StabProjection K] [HasPicard K]
  [GlobalWeilLaws] [WeilLocalization]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} (P : Prolong K ι v)

open Langlands.LocalWeil

omit [StabProjection K] [HasPicard K] in
private lemma art_class (x : LocalWeil v.Comp) :
    artGlobal F (IdeleClass.single v (classArith _ x)) =
      TopAb.mk _ (P.loc.galMap (toGalois _ x)) := by
  obtain ⟨l,hl⟩ := WeilLocalization.exists_loc ι v P.loc P.loc_base
  rw [← hl.classArith_apply, GlobalWeilLaws.artGlobal_classArith, hl.gal]

variable [HasWeilMap K]

omit [WeilLocalization] in
private lemma art_pic (d : P.D) :
    artGlobal F (pic P d) = TopAb.mk _ (P.loc.galMap (P.toGal d)) := by
  obtain ⟨g,hg⟩ := HasWeilMap.exists_map (K := K)
  rw [pic_apply,← hg.pullWeil, g.artGlobal_pullWeil,P.galMap_toGal]

variable [SmallSingles K]

lemma real_single (h : absDegree v.Comp = 1) (d : P.D) :
    pic P d ∈ range (IdeleClass.single v) := by
  refine single_of_tiny P (fun y ht hy => ?_) d
  obtain ⟨w,a,he⟩ := SmallSingles.hits P y ht
  obtain ⟨x,rfl⟩ := arch_classArith_surjective a
  let Q := Prolong.std K ι w
  have hvw : v = w := ab_separates P.loc_base Q.loc_base
    (AbsGal.archConj_ne_one h) (by rw [← art_class Q x,he,art_pic P,hy])
  subst w
  exact ⟨_,he⟩

/-- Picard compatibility for **any** matching real local Weil element. -/
theorem real_pic [Picard K] (h : absDegree v.Comp = 1)
    (d : P.D) (x : LocalWeil v.Comp)
    (hg : P.toGal d = toGalois _ x) (ht : P.time d = ntime _ x) :
    pic P d = IdeleClass.single v (classArith _ x) := by
  obtain ⟨a,ha⟩ := real_single P h d
  let b := a / classArith _ x
  have he : IdeleClass.single v.toPlace b = pic P d / IdeleClass.single v (classArith _ x) := by
    unfold b; rw [map_div,ha]
  have tt : localTime _ b = 1 := by
    rw [← IdeleClass.time_single,he,map_div,time_pic,ht,IdeleClass.time_single,
      localTime_classArith_arch,div_self']
  have gg : artGlobal F (IdeleClass.single v.toPlace b) = 1 := by
    rw [he,map_div,art_pic,art_class P,hg,div_self']
  have hb := eq_localScale_or_neg h b
  rw [tt,map_one] at hb
  rcases hb with hb|hb
  · exact div_eq_one.mp (by rw [← he,hb,map_one])
  rw [hb,← classArith_j h, art_class P, toGalois_j] at gg
  exact (ab_nontrivial P.loc_base (AbsGal.archConj_ne_one h) gg).elim

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
