import OAI.CategoryTheory.BigradedDG.Morita.ProductDecomposition
import OAI.CategoryTheory.DG.ContextEvaluation
import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence

/-!
Fully faithful splits surjective on objects realize arbitrary singleton values and detect relations
among objects slot by slot.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.Geometry.ExoticSphere.SlotAction
open OAI.Geometry.ExoticSphere.SlotAction.ContextPresentation MonoidalCategory
attribute [local instance] asGrammar

namespace CategoryTheory.DG.SplitDiagram

def FullyFaithfulSurjSplits {J : Type*} [Category* J] [HasProjections J]
    (F : SplitDiagram J DG.DGCat) :
    Prop :=
  ∀ ⦃x y z : J⦄ {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q),
    DGCat.QuasiFullyFaithful (F.split c) ∧ Function.Surjective (F.split c).obj

theorem FullyFaithfulSurjSplits.fork {J : Type*} [Category* J] [HasProjections J]
    {F : SplitDiagram J DG.DGCat} (r : F.FullyFaithfulSurjSplits)
    {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (h : Complementary p q)
    (hp : ProjectionUpToIso p) (hq : ProjectionUpToIso q) :
    DGCat.QuasiFullyFaithful (F.fork h) ∧ Function.Surjective (F.fork h).obj := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have := F.map_iso a.active
  have := F.map_iso b.active
  rw [F.fork_eq h a b]
  exact ⟨(r _).1.comp (DGCat.dk_iso _).1,
    ((isIso_iff_bijective (DGCat.objs.map
      (F.map a.active ⊗ₘ F.map b.active))).mp inferInstance).2.comp (r (a.cuts b h)).2⟩

theorem FullyFaithfulSurjSplits.pull
    {J : Type*} [Category* J] [HasProjections J]
    {K : Type*} [Category* K] [HasProjections K]

    {m : K ⥤ J} {F : SplitDiagram J DG.DGCat} (r : F.FullyFaithfulSurjSplits) (s : PreservesCuts m) :
    (s.pullObj F).FullyFaithfulSurjSplits :=
  fun _ _ _ _ _ c => r (s.cuts c)

end CategoryTheory.DG.SplitDiagram

variable {C : Type} [LinearGrammar C]
namespace Geometry.ExoticSphere.SlotAction.ContextPresentation

variable (x : ContextPresentation C) (i : x.ι)

omit [LinearGrammar C] in
private theorem locFinite (x : ContextPresentation C) : Finite x.ι :=
  Finite.of_equiv _ x.key.symm

private abbrev residual : ContextPresentation C :=
  letI := locFinite x
  any (fun j : {j // j ≠ i} => x.color j)

private def rest : x.toInputs ⟶ (residual x i).toInputs :=
  Inputs.pick _ _ Subtype.val Subtype.val_injective (fun _ => rfl)

private theorem projectionsProjection :
    ProjectionUpToIso (x.contextMap (atom _) (x.projection i)) := by
  rw [projection, contextMap_pick]
  exact TermContext.projectionUpToIso_select ..

private theorem projectionsRest :
    ProjectionUpToIso (x.contextMap (residual x i) (rest x i)) := by
  rw [rest, contextMap_pick]
  exact TermContext.projectionUpToIso_select ..

private theorem splaysRest :
    Complementary (x.contextMap (atom _) (x.projection i)) (x.contextMap (residual x i)
        (rest x i)) := by
  unfold Complementary; ext j
  obtain ⟨j, rfl⟩ := x.key.surjective j
  rw [Set.mem_compl_iff, live_contextMap, live_contextMap, rest, projection, Inputs.usedInputs_pick,
      Inputs.usedInputs_pick]
  exact ⟨fun ⟨⟨_, h⟩, e⟩ ⟨_, k⟩ => h (e.trans k.symm),
    fun h => ⟨⟨j, fun e => h ⟨(), e.symm⟩⟩, rfl⟩⟩

end Geometry.ExoticSphere.SlotAction.ContextPresentation

namespace CategoryTheory.DG.SplitDiagram

variable {F : SplitDiagram (TermContext C) DG.DGCat}

private theorem axes_cons {ι : Type} {S : ι → DG.DGCat} {U : DG.DGCat}
    {ear : ∀ i, U.Obj → (S i).Obj} (i : ι) {W : DG.DGCat}
    {rest : ∀ j : {j // j ≠ i}, W.Obj → (S j).Obj}
    (k : BigradedDG.Morita.BundledCategory.ProductDecomposition (S := fun j :
          {j // j ≠ i} => (S j.val).bundled) (U := W.bundled) rest)
    (f : U ⟶ S i ⊗ W) (r : DGCat.QuasiFullyFaithful f ∧ Function.Surjective f.obj)
    (hd : ∀ a, ear i a = (f.obj a).1)
    (tl : ∀ a (j : {j // j ≠ i}), ear j.val a = rest j (f.obj a).2) :
    BigradedDG.Morita.BundledCategory.ProductDecomposition (S := fun i => (S i).bundled)
      (U := U.bundled) ear :=
  BigradedDG.Morita.BundledCategory.ProductDecomposition.head i k (DGCat.quasiFunctor f)
    ((DGCat.qff_iff_quasiFunctor f).mp r.1) r.2 hd tl

theorem FullyFaithfulSurjSplits.axes (r : F.FullyFaithfulSurjSplits) (x : ContextPresentation C) :
    BigradedDG.Morita.BundledCategory.ProductDecomposition
      (S := fun i => (F.obj ctx⟦x.color i⟧).bundled)
      (U := (F.obj x.ctx).bundled) (F.componentAt x) := by
  induction h : Nat.card x.ι using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    let := locFinite x
    cases isEmpty_or_nonempty x.ι
    · have b : IsEmpty (Slot x.ctx) := ⟨fun j => isEmptyElim (x.key.symm j)⟩
      have : Unique (F.obj x.ctx).Obj := (HasObjectLabels.unique_obj F b).some
      exact .empty default inferInstance
    · let i : x.ι := Classical.ofNonempty
      have lt : Nat.card (residual x i).ι < n := by
        rw [← h]
        change Nat.card {j // j ≠ i} < _
        classical
        let := Fintype.ofFinite x.ι
        simp only [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (by simp)
      have hf := r.fork (splaysRest x i) (projectionsProjection ..) (projectionsRest ..)
      apply axes_cons (S := fun i => F.obj ctx⟦x.color i⟧) (ear := F.componentAt x)
        i (W := F.obj (residual x i).ctx) (ih _ lt (residual x i) rfl)
        (F.fork (splaysRest x i)) hf
      · intro a
        rw [fork_mapObj]
        rfl

      · intro a j
        rw [fork_mapObj]
        change _ = F.componentAt (residual x i) j (F.familyMap x (residual x i) (rest x i) a)
        rw [componentAt_derivedEval, rest, projection, Inputs.pick_comp]
        rfl

end CategoryTheory.DG.SplitDiagram

end

end OAI
