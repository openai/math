module

public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.QC.Spec

/-!
# Literal pullback of a split bundle
-/

/-!
## Strictification on a subspace

To specialize a strictly natural operation (e.g. the nilradical Euler
integral), it is convenient to have a bundle restrict *literally* to
the desired bundle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

namespace QC

variable {k : Type} [CommRing k] {X Y : Space k} {M N : QC X}

private structure Fiber {A : CommAlgCat.{0} k} (L : ModuleCat.{0} A) where
  obj : ModuleCat.{0} A
  e : L ≃ₗ[A] obj

private def relabel (g : ∀ {A}, ∀ x : X A, Fiber (M.obj x)) : QC X :=
  mk' (fun x => (g x).obj)
    (fun {_ _ x y} φ h => (g y).e.toLinearMap.comp
      ((M.mapL φ h).comp (g x).e.symm.toLinearMap))
    (by
      intro A x v
      change (g x).e (M.map (𝟙 _) _ ((g x).e.symm v)) = _
      simp) (by intros; simp; rfl)
    (fun {_ _ _ _} φ h => (IsBC.equiv _).comp ((M.isBC φ h).comp (IsBC.equiv _)))

private def isoFiber (i : M ≅ N) {A} (x : X A) : Fiber (M.obj x) :=
  ⟨_,appEquiv i x⟩

private lemma map_iso (i : M ≅ N) {A B} {x : X A} {y : X B} (φ : A ⟶ B)
    (h : X.map φ x = y) (v : N.obj x) :
    (relabel (isoFiber i)).map φ h v = N.map φ h v := by
  change i.hom.app y (M.map φ h (i.inv.app x v)) = _
  simp

private lemma relabel_iso (i : M ≅ N) : relabel (isoFiber i) = N := by
  have e {P Q : QC X} (a : @QC.obj _ _ _ P = @QC.obj _ _ _ Q)
      (b : HEq (@QC.map _ _ _ P) (@QC.map _ _ _ Q)) : P = Q := by
    cases P; cases Q; cases a; cases b; rfl
  refine e rfl (heq_of_eq ?_)
  funext A B x y φ h v
  exact map_iso i φ h v

private lemma extension {X Y : Type} {f : Y → X} (h : Function.Injective f)
    {B : X → Sort*} (b : ∀ x, B x) (g : ∀ y, B (f y)) :
    ∃ g' : ∀ x, B x, ∀ y, g' (f y) = g y := by
  classical
  have H (x : X) : ∃ a : B x, ∀ y (e : f y = x), a = e ▸ g y := by
    by_cases s : ∃ y, f y = x
    · obtain ⟨y,rfl⟩ := s
      exact ⟨g y,fun z e => by cases h e; rfl⟩
    · exact ⟨b x,fun y e => (s ⟨y,e⟩).elim⟩
  choose a ha using H
  exact ⟨a,fun y => ha _ y rfl⟩

/-- By changing a bundle up to iso we can make it restrict literally
to a prescribed isomorphic bundle on a subspace. -/
theorem exists_literal_pull (f : Y ⟶ X)
    (h : ∀ A, Function.Injective (f.app (A := A))) {P : QC Y}
    (i : (pull f).obj M ≅ P) :
    ∃ M' : QC X, Nonempty (M ≅ M') ∧ (pull f).obj M' = P := by
  choose g hg using fun A => extension (B := fun x => Fiber (M.obj x))
    (h A) (fun _ => ⟨_,.refl _ _⟩) (isoFiber i)
  refine ⟨relabel (fun {A} => g A), ⟨isoOfEquiv (fun x => (g _ x).e) ?_⟩, ?_⟩
  · intro A B x y φ p v
    exact congrArg (fun w => (g _ y).e (M.map φ p w)) ((g _ x).e.symm_apply_apply v).symm
  · exact (congrArg (relabel (M := (pull f).obj M))
      (show (fun {A} x => g A (f.app x)) = @isoFiber _ _ _ _ _ i from
        funext fun A => funext fun x => hg A x)).trans (relabel_iso _)

end QC

end OAI.NumberTheory.Langlands.AG

end
end

/-!
## Literal pull at a point for a split bundle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X : Space k} {M : QC X} {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {K : Type 1} [Field K] {φ : A X →+* K}

open Space

omit [ChowBM k] [Biv (Space k)] [Orientation k] in
private lemma sameField {V W : ModuleCat.{0} k} (hV : HasRank k V r) (hW : HasRank k W r) :
    Nonempty (V ≅ W) := by
  let := hV.finite
  let := hW.finite
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (hV.finrank.trans hW.finrank.symm)
  exact ⟨e.toModuleIso⟩

omit [ChowBM k] [Biv (Space k)] [Orientation k] in
lemma qcIsoPt {M N : QC (pt k)} (hM : M.HasRank r) (hN : N.HasRank r) :
    Nonempty (M ≅ N) := by
  let M' := (QC.pull (ptIso k).inv).obj M
  let N' := (QC.pull (ptIso k).inv).obj N
  suffices h : Nonempty (M' ≅ N') from
    h.map (fun (i : M' ≅ N') => (QC.pull (ptIso k).hom).mapIso i)
  let x : pt k (baseAlg k) := ()
  let F := QC.specEv (baseAlg k)
  have : Nonempty (F.obj M' ≅ F.obj N') :=
    sameField (k := k) (V := M.obj x) (W := N.obj x) (hM x) (hN x)
  exact this.map (QC.specEv _).preimageIso

omit [DecidableEq ι] in
lemma Slices.Weight.literal {s : Slices M ι} {z : ι → K} (h : s.Weight φ z)
    (x : Space.pt k ⟶ X) {N : QC (Space.pt k)} (hn : N.HasRank (Fintype.card ι)) :
    ∃ (M' : QC X) (s' : Slices M' ι), s'.Weight φ z ∧ (QC.pull x).obj M' = N := by
  obtain ⟨i⟩ := qcIsoPt (s.hasRank.pull x) hn
  obtain ⟨M',⟨e⟩,hM'⟩ := QC.exists_literal_pull x (fun _ _ _ _ => rfl) i
  let s' : Slices M' ι :=
    { line := s.line
      rank := s.rank
      proj := fun i => e.inv ≫ s.proj i
      bijective := fun x => (s.bijective x).comp (QC.appEquiv e.symm x).bijective }
  exact ⟨M',s',h,hM'⟩

end OAI.NumberTheory.Langlands.AG

end
end
