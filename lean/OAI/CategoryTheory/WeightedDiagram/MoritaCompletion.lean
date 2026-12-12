import OAI.CategoryTheory.WeightedDiagram.CompletionMaps
import OAI.Geometry.Skein.SpatialAlgebra.ReflectedLift

/-!
Marked and paired completions exist with the Segal property and pointwise Morita comparison.
-/

namespace OAI.CategoryTheory.WeightedDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Limits DG DG.DGCat DG.SplitDiagram
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.EnhancedSewing

namespace Completion
attribute [local instance] sifted_tensor EquivariantLift.colimits_globalDiagram

lemma stable : opInvolution.toInvolutionData.Preserves (trivialFib DG.DGCat) :=
  fun _ _ _ => (trivialFib_opp _).mpr

def completionFunctor (h : PhaseMode) : PointedEndofunctor (reflect h).EquivariantObj :=
  (smallSignaturesRemake h).equivariantResolution etaPerf opInvolution (reversal h)

variable {h : PhaseMode} {X : (reflect h).EquivariantObj}

lemma preservesSegal (seg : X.obj.Segal) : WeakEq ((completionFunctor h).point.app X).hom :=
  (smallSignaturesRemake h).weakEq_equivariantResolution etaPerf opInvolution _ Completion.stable
    homotopicalOppMorita weakEq_etaPerf seg

lemma pointwiseMorita (X : (reflect h).EquivariantObj) :
    projectiveCof _ _ ((completionFunctor h).point.app X).hom :=
  (smallSignaturesRemake h).projectiveCof_equivariantResolution etaPerf opInvolution _
    Completion.stable X

section
attribute [local instance] relativeDK

lemma completeSegal_sharp {Z : GlobalDiagram h} (s : Z.AcyclicMatching)
    (d : ∀ i, arity i = 1 → (Z.obj i).bundled.IsComplete) : CompleteSegal Z where
  segal := s.segal
  split_surj c := ((trivialFib_iff _).mp (s.split c)).1
  completeAtUnary := d _

end

lemma completedSegal (seg : X.obj.Segal) :
    CompleteSegal ((completionFunctor h).functor.obj X).obj :=
  completeSegal_sharp ((smallSignaturesRemake h).acyclicMatching_equivariantResolution etaPerf
      opInvolution _ X)
    (fun _ => (smallSignaturesRemake h).single_equivariantResolution etaPerf opInvolution _
        Completion.stable homotopicalOppMorita
      weakEq_etaPerf seg (fun a => a.bundled.IsComplete) moritaComplete_perf
      (fun _ _ _ t => (dk_trivialFib t).moritaComplete)
      (fun _ _ _ w => MoritaEquivalence.moritaComplete w))

universe v u v' u' v'' u''

private lemma expand_aux {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] [HasPushouts D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {B B' : C} (e : B ⟶ B') {X : D} (f : B ⟶ R.obj X)
    {P : Type u''} [Category.{v''} P] (U : D ⥤ P) [PreservesColimitsOfShape WalkingSpan U]
    (m : MorphismProperty P) [m.IsStableUnderCobaseChange]
    (h : m (U.map (L.map e))) :
    ∃ (Y : D) (g : X ⟶ Y) (k : B' ⟶ R.obj Y),
      m (U.map g) ∧ e ≫ k = f ≫ R.map g := by
  let t := (a.homEquiv _ _).symm f
  refine ⟨_, pushout.inr (L.map e) t, a.homEquiv _ _ (pushout.inl _ _), ?_, ?_⟩
  · exact m.of_isPushout ((IsPushout.of_hasPushout _ _).map U).flip h
  · rw [← a.homEquiv_naturality_left, pushout.condition, a.homEquiv_naturality_right]
    unfold t; rw [Equiv.apply_symm_apply]

private lemma expand {B B' : (reflect .lifted).EquivariantObj} (e : B ⟶ B')
    (p : projectiveCof _ _ e.hom) (w : WeakEq e.hom) {A : ReflectedDiagrams}
    (f : B ⟶ (dimBetween .lifted).equivariantFunctor.obj A) :
    ∃ (Y : ReflectedDiagrams) (g : A ⟶ Y) (k : ForgetPhase B'.obj Y.obj),
      WeakEq g.hom ∧ e.hom ≫ k = f.hom ≫ (dimPull .lifted).map g.hom := by
  have := ((smallSignaturesRemake .bare).cellular_trivial_projectiveCof (C := DG.DGCat)).push
  let x := smallSignaturesCrosswalk .lifted
  obtain ⟨Y, g, k, m, d⟩ := expand_aux
    ((dimBetween .lifted).equivariantFunctorAdjunction x.adj) e f (reflect .bare).forget
    (projectiveCof _ _ ⊓ equivs _) ⟨x.projectiveCof_splitExtension p, x.trivial_splitExtension p w⟩
  exact ⟨Y, g, k.hom, m.2, congrArg (fun f => f.hom) d⟩

variable {S : PhasePair} (r : S.Reflection)

abbrev diagram (h : PhaseMode) : (reflect h).EquivariantObj := ⟨S.globalDiagram h, r.mirror h⟩

lemma seg (h : PhaseMode) : (diagram r h).obj.Segal :=
  fun _ _ _ _ _ c => DKEquivalence.morita ((S.isLocal h).segal c)

lemma exists_marked_comparison {h : PhaseMode} {A : GlobalDiagram h} (g : CompleteSegal A)
    {f : S.globalDiagram h ⟶ A} (w : WeakEq f) :
    PrismLocal A :=
  ((moritaSteps_iff w).mp (moritaSteps_of_steps (S.isLocal _).prismLocal)).steps
    g.segal (fun _ e => g.completeAtUnary e)

lemma exists_marked_completion :
    ∃ (Y : ReflectedDiagrams) (g : diagram r .bare ⟶ Y), WeakEq g.hom ∧
      Nonempty (MarkedCompletion g.hom) := by
  let V := diagram r .lifted
  let e := (completionFunctor .lifted).point.app V
  let f : V ⟶ (dimBetween .lifted).equivariantFunctor.obj (diagram r .bare) :=
    ⟨S.forgetPhase, r.symmetry⟩
  have h := preservesSegal (X := V) (seg r .lifted)
  have z := completedSegal (X := V) (seg r .lifted)
  obtain ⟨Y, g, k, w, d⟩ := expand e (pointwiseMorita V) h (A := diagram r .bare) f
  exact ⟨Y, g, w, ⟨⟨_, e.hom, k, d, h, z, exists_marked_comparison z h⟩⟩⟩

lemma exists_paired_completion : Nonempty (PairedCompletion r) := by
  obtain ⟨Y, g, w, ⟨k⟩⟩ := exists_marked_completion r
  have s : Y.obj.Segal :=
    ((segalBelow_iff_weakEq w _).mp ((seg r _).below _)).segal
  have e := w.comp (preservesSegal s)
  exact ⟨⟨_, g ≫ (completionFunctor .bare).point.app Y, e, completedSegal s,
        exists_marked_comparison (completedSegal s) e, k.map _⟩⟩

end Completion

open Completion

def completionFunctors : CompletionFunctors where
  functor := (completionFunctor .bare).functor
  unit := (completionFunctor .bare).point
  morita s := preservesSegal s
  completeSegal s := completedSegal s

def pairedCompletion {S : PhasePair} (r : S.Reflection) : PairedCompletion r :=
  (exists_paired_completion r).some

end

end OAI.CategoryTheory.WeightedDiagram
