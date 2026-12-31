module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermCylinderAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# Verifying rank and projections at a return germ

Local evaluated lengths are subranks. Their rank/metric ultralimit is
realized by `cutOf`. Window maps are carried through by representatives.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology Ac

variable {R : Arith} {P : PrimePlaces R}

private noncomputable def fiberRank (q : PPoint P) {X : R.C}
    (h : (P.place q.1).IsLocal X) : Subrank (Sb X) where
  toFun U := q.evaluation.subrank h U / deltaPrime q.1
  mono := fun _ _ hle => div_le_div_of_nonneg_right ((q.evaluation.subrank h).mono hle)
    (deltaPrime_positive _).le
  mod U V := by
    rw [← add_div, ← add_div, (q.evaluation.subrank h).mod]

private lemma fiberRank_top (q : PPoint P) {X : R.C} (h : (P.place q.1).IsLocal X) :
    fiberRank q h ⊤ = q.scaledLen X := by
  change q.evaluation.subrank h ⊤ / _ = _
  rw [q.evaluation.subrank_top h]
  rfl

private lemma fiberRank_bot (q : PPoint P) {X : R.C} (h : (P.place q.1).IsLocal X) :
    fiberRank q h ⊥ = 0 := by
  change q.evaluation.subrank h ⊥ / _ = _
  rw [q.evaluation.subrank_bot, zero_div]

namespace ReturnGerm.Valid

variable {γ : ReturnGerm P} {X : PIndex P → R.C} (h : γ.Valid X)
include h

private lemma tendsto_rk_aux (U : ∀ i, Sb (X i)) :
    Tendsto (fun i => i.2.scaledLen (U i).obj) γ.filter (𝓝 (rk (γ.cutOf U))) := by
  have t (A : ∀ i, Sb (X i)) : Tendsto (fun i => i.2.scaledLen (A i).obj) γ.filter
      (𝓝 (γ.lim fun i => i.2.scaledLen (A i).obj)) := by
    obtain ⟨C, hC⟩ := h.bounded
    refine γ.tendsto_lim_of_compact (K := Set.Icc 0 C) isCompact_Icc ?_
    filter_upwards [h.isLocal, hC] with i hi hci
    exact ⟨(fiberRank_bot _ hi).ge.trans ((fiberRank _ hi).mono bot_le),
      le_trans ((fiberRank _ hi).mono le_top) ((fiberRank_top _ hi).le.trans hci)⟩
  rw [cutOf, Subrank.rk_proj, uRank, Subrank.coe_ofFun]
  · exact t U
  · intro A B hab
    exact le_of_tendsto_of_tendsto (t A) (t B)
      (h.isLocal.mono fun i hi => (fiberRank _ hi).mono (hab i))
  · intro A B
    refine tendsto_nhds_unique ((t (A ⊔ B)).add (t (A ⊓ B)))
      (((t A).add (t B)).congr' (h.isLocal.mono fun i hi => ?_))
    exact ((fiberRank _ hi).mod (A i) (B i)).symm

private lemma tendsto_gap_aux (U V : ∀ i, Sb (X i)) :
    Tendsto (fun i => i.2.scaledGap (U i) (V i)) γ.filter
      (𝓝 (gap (γ.cutOf U) (γ.cutOf V))) := by
  simp only [PPoint.scaledGap, Arith.Place.Eval.gap, sub_div]
  exact (h.tendsto_rk_aux U).sub (h.tendsto_rk_aux (fun i => U i ⊓ V i))

end ReturnGerm.Valid

private theorem rankAPI : GermRankAPI where
  tendsto_rk := ReturnGerm.Valid.tendsto_rk_aux
  tendsto_rk_top h := (h.tendsto_rk_aux fun _ => ⊤).congr'
    (h.isLocal.mono fun _ hi => fiberRank_top _ hi)
  rk_bot h := tendsto_nhds_unique (h.tendsto_rk_aux fun _ => ⊥)
    (tendsto_const_nhds.congr' (h.isLocal.mono fun _ hi => (fiberRank_bot _ hi).symm))
  gap_push_pull hx hy f U V := by
    refine tendsto_nhds_unique (hy.tendsto_gap_aux ..) ((hx.tendsto_gap_aux ..).congr' ?_)
    filter_upwards [hx.isLocal, hy.isLocal] with i hi hi'
    rw [PPoint.scaledGap, PPoint.scaledGap, i.2.evaluation.gap_gc hi hi']

attribute [local instance] rankAPI

public theorem GermWindowAPI.proved : GermWindowAPI where
  toGermRankAPI := rankAPI
  project_top γ A _ _ h :=
    (γ.depthValid A _).push_top (γ.depthValid A _) _
      (.of_forall fun _ => Arith.Place.slide_suffix_epic _ (depthLo_anti _ h) _ _)
  project_self γ A b X := by
    obtain ⟨U, rfl⟩ := γ.surjective_cutOf X
    rw [γ.project_cutOf]
    simp only [PrimePlaces.projDepth, Arith.Place.slide_self, Mor.aid_push]
  project_project γ A _ _ _ hd hc X := by
    obtain ⟨U, rfl⟩ := γ.surjective_cutOf X
    rw [γ.project_cutOf, γ.project_cutOf, γ.project_cutOf]
    simp only [PrimePlaces.projDepth, ← Mor.seq_push,
      Arith.Place.slide_seq_slide _ (depthLo_anti _ hc) le_rfl (depthLo_anti _ hd) le_rfl]

attribute [local instance] GermWindowAPI.proved

private lemma cylinder (γ : ReturnGerm P) (A B : R.Bundle) (s : ℝ)
    (f : ∀ b i, Sb (P.depthFam b A.obj i) → Sb (P.depthFam b B.obj i))
    (bot : ∀ b i, f b i ⊥ = ⊥) (top : ∀ b i, f b i ⊤ = ⊤)
    (sup : ∀ b i X Y, f b i (X ⊔ Y) = f b i X ⊔ f b i Y)
    (inf : ∀ b i X Y, f b i (X ⊓ Y) = f b i X ⊓ f b i Y)
    (len : ∀ b (i : PIndex P) X, i.2.evaluation.len (f b i X).obj = s * i.2.evaluation.len X.obj)
    (proj : ∀ b c (i : PIndex P) X, (P.projDepth i.2.1 b c B.obj).push (f b i X) =
      f c i ((P.projDepth i.2.1 b c A.obj).push X)) :
    γ.IsCylinder A B s (fun b => γ.mapCut (f b)) ∧
      ∀ b U, γ.mapCut (f b) (γ.cutOf U) = γ.cutOf (fun i => f b i (U i)) := by
  have rank b (U : ∀ i, Sb (P.depthFam b A.obj i)) : rk (γ.cutOf (fun i => f b i (U i))) = rk (γ.cutOf U) * s := by
    refine tendsto_nhds_unique ((γ.depthValid B b).tendsto_rk _)
      ((((γ.depthValid A b).tendsto_rk _).mul_const _).congr ?_)
    intro i
    rw [PPoint.scaledLen, PPoint.scaledLen, len, mul_div_assoc, mul_comm]
  have gap b (U V : ∀ i, Sb (P.depthFam b A.obj i)) :
      Langlands.gap (γ.cutOf (fun i => f b i (U i))) (γ.cutOf (fun i => f b i (V i))) =
      Langlands.gap (γ.cutOf U) (γ.cutOf V) * s := by
    rw [Langlands.gap, rank, ← γ.cutOf_inf]
    simp_rw [← inf]
    rw [rank b (fun i => U i ⊓ V i), γ.cutOf_inf, Langlands.gap, sub_mul]
  have eq b U : γ.mapCut (f b) (γ.cutOf U) = γ.cutOf (fun i => f b i (U i)) := by
    apply dist_eq_zero.mp
    rw [dist_eq_rdist, rdist, ReturnGerm.mapCut, gap, gap, γ.cutOf_out, gap_self, zero_mul, add_zero]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,eq⟩
  · intro b
    rw [← γ.cutOf_bot, eq]
    simp only [bot, γ.cutOf_bot]
  · intro b
    rw [← γ.cutOf_top, eq]
    simp only [top, γ.cutOf_top]
  · intro b X Y
    obtain ⟨U,rfl⟩ := γ.surjective_cutOf X
    obtain ⟨V,rfl⟩ := γ.surjective_cutOf Y
    rw [← γ.cutOf_sup, eq, eq, eq, ← γ.cutOf_sup]
    simp only [sup]
  · intro b X Y
    obtain ⟨U,rfl⟩ := γ.surjective_cutOf X
    obtain ⟨V,rfl⟩ := γ.surjective_cutOf Y
    rw [← γ.cutOf_inf, eq, eq, eq, ← γ.cutOf_inf]
    simp only [inf]
  · intro b X
    obtain ⟨U,rfl⟩ := γ.surjective_cutOf X
    rw [eq, rank]
  · intro b c _ X
    obtain ⟨U,rfl⟩ := γ.surjective_cutOf X
    rw [eq, γ.project_cutOf, γ.project_cutOf, eq]
    simp only [proj]

variable (γ : ReturnGerm P) (A B : R.Bundle)

private lemma left_laws :
    γ.IsCylinder A (A.tensor B) B.rank (γ.left A B) ∧
      ∀ b U, γ.left A B b (γ.cutOf U) = γ.cutOf (fun i => P.leftDepth A B b i.2.1 (U i)) :=
  cylinder γ A (A.tensor B) B.rank (fun b i => P.leftDepth A B b i.2.1)
    (fun _ i => (P.place i.2.1).lft_bot _ _ A B)
    (fun _ i => (P.place i.2.1).lft_top _ _ A B)
    (fun _ i => (P.place i.2.1).lft_sup _ _ A B)
    (fun _ i => (P.place i.2.1).lft_inf _ _ A B)
    (fun _ i => i.2.evaluation.len_lft _ _ A B)
    (fun _ _ i => (P.place i.2.1).slide_lft _ _ A B _ _)

private lemma right_laws :
    γ.IsCylinder B (A.tensor B) A.rank (γ.right A B) ∧
      ∀ b U, γ.right A B b (γ.cutOf U) = γ.cutOf (fun i => P.rightDepth A B b i.2.1 (U i)) :=
  cylinder γ B (A.tensor B) A.rank (fun b i => P.rightDepth A B b i.2.1)
    (fun _ i => (P.place i.2.1).rgt_bot _ _ A B)
    (fun _ i => (P.place i.2.1).rgt_top _ _ A B)
    (fun _ i => (P.place i.2.1).rgt_sup _ _ A B)
    (fun _ i => (P.place i.2.1).rgt_inf _ _ A B)
    (fun _ i => i.2.evaluation.len_rgt _ _ A B)
    (fun _ _ i => (P.place i.2.1).slide_rgt _ _ A B _ _)

public theorem GermCylinderAPI.proved : GermCylinderAPI where
  cyl_left γ A B := (left_laws γ A B).1
  left_cutOf γ A B := (left_laws γ A B).2
  cyl_right γ A B := (right_laws γ A B).1
  right_cutOf γ A B := (right_laws γ A B).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections
