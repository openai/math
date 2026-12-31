module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.RelA.RelABasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! Carrying integral arrows -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {I : Type} {R : I → Arith} {A B : ∀ i, (R i).Bundle}

noncomputable def carryRel (A B : ∀ i, (R i).Bundle)
    (f : ∀ i, Mor (A i).obj (B i).obj) : RelSeq A B :=
  fun i => ((A i).map (B i) (f i)).asRel

theorem carryLift (U : UFrame I) (A B : ∀ i, (R i).Bundle) (f) :
    Liftable U A B (carryRel A B f) where
  domain := by
    refine tendsto_const_nhds.congr fun i => ?_
    unfold carryRel
    rw [RelA.dom_asRel]
    refine Eq.symm ?_
    have h := (len _).sb_add_quot (⊤ : Sb (A i).gen)
    rwa [Length.sb_top, add_eq_left] at h
  unique := by
    refine tendsto_const_nhds.congr fun i => ?_
    unfold carryRel
    rw [RelA.mulVal_asRel]
    exact ((len _).sb_bot (B i).gen).symm

  degree := by
    refine tendsto_const_nhds.congr fun i => ?_
    unfold carryRel
    rw [RelA.sb_asRel, ((A i).rat_map (B i) (f i)).d_graph,
        ((A i).integral_map (B i) (f i)).domain_eq_top, (R i).deg_top]
    change 0 = ((A i).deg : EReal) - ↑(A i).deg
    rw [← EReal.coe_sub, sub_self, EReal.coe_zero]

theorem carryPost {S : I → Arith} (F : ∀ i, AddMap (R i) (S i))
    (A B : ∀ i, (R i).Bundle) (f) :
    Post.rel F (carryRel A B f) =
      carryRel (Post.bundles F A) (Post.bundles F B)
        (fun i => (F i).c.map (f i)) := by
  funext i
  unfold Post.rel carryRel
  rw [AF.relMap_asRel, ← (F i).bundle_map]

theorem Bridge.Lifts.mor {S : Arith} {U : UFrame I}
    {p : Passage U R S} {X Y : S.Bundle} {a : Bridge p A X} {b : Bridge p B Y}
    {f g} (h : a.Lifts b (carryRel A B f) g) :
    a.mor b f = g := by
  apply X.map_injective Y
  apply (a.GenMor_mor b f).unique
  have hc := h.recover.cut
  simp only [carryRel, RelA.sb_asRel] at hc
  exact hc
