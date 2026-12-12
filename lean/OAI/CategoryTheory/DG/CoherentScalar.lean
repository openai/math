import OAI.CategoryTheory.DG.ScalarEnd
import OAI.CategoryTheory.DeterminationOnCohomology

/-!
Restriction to a generating full subcategory preserves scalar derived endomorphisms of a marked
arrow.
-/

/-! Change of source along an enhanced `FullyFaithful` with generating image, or change of
target along any enhanced `FullyFaithful`, is bijective on derived kernels End, preserving
scalars. -/

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory Category
open DG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {P P' : Morita.Bimodule A B} {Q : Morita.Bimodule B C}

theorem BigradedDG.Morita.QuasiFunctor.Transformation.scale_app {f} (F : Morita.QuasiFunctor A B f)
    (c : ℂ) (i) :
    Morita.QuasiFunctor.Transformation.app (show F.Transformation F from ho
        (Morita.Bimodule.scale F.bimodule c)) i = c • B.one (f i) := by
  apply (F.universal ..).injective
  dsimp only
  rw [← Morita.QuasiFunctor.Transformation.act, DerivedHom.scalarEnd_fiberH, map_smul,
      Morita.rightAction_one]

theorem BigradedDG.Morita.QuasiFunctor.DeterminedOn.coherentScalarEnd_iff {f}
    {F : Morita.QuasiFunctor A B f} {s : K → I}
    (m : DeterminedOn F F s) :
    MarkedDG.CoherentScalar F.markedMap ↔ MarkedDG.CoherentScalar.Simple F.markedMap s := by
  rw [MarkedDG.coherentScalar_marked]
  constructor
  · intro h u g n
    obtain ⟨v, hv⟩ := m.lift u g fun i j x => (n i j x).symm
    obtain ⟨c, rfl⟩ := h.scalar v
    exact ⟨c, fun i => (hv i).symm.trans (Morita.QuasiFunctor.Transformation.scale_app ..)⟩
  · intro h
    refine ⟨m.liftsCones, ?_⟩
    intro (u : F.Transformation F)
    obtain ⟨c, hc⟩ := h _ (fun i => u.gr (s i)) fun i j x => (u.natural x).symm
    exact ⟨c, m.ext _ _ fun i => (hc i).trans
        (Morita.QuasiFunctor.Transformation.scale_app ..).symm⟩

namespace DG.MarkedDG.CoherentScalar

theorem PureDegreeZero.line {X : Cochain} (b : PureDegreeZero X) :
    Height.cohomological.Concentrated X :=
  fun d x h t => Classical.byContradiction fun n => t (b d x h n)

private theorem both {R : Morita.Bimodule A B} :
    CoherentScalarEnd R ↔ LiftsCones R R ∧ ScalarEnd R :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem rules : Rules where
  pre_iff {_ _ _ f} ff gen b := by
    induction f using induction with | named _ F =>
    induction b using induction with | named _ G =>
    have full : F.FullyFaithful := ff
    rw [← marked_comp, coherentScalar_marked, coherentScalar_marked, both, both]
    exact and_congr (full.liftsCones_prepend gen ..)
      (ScalarEnd.transfer _ (DerivedHom.scalarEnd_prepend _ _)
        (full.prepend_bijective gen ..)).symm
  post_iff {_ _ _} a {f} ff := by
    induction a using induction with | named _ F =>
    induction f using induction with | named _ G =>
    have full : G.FullyFaithful := ff
    rw [← marked_comp, coherentScalar_marked, coherentScalar_marked, both, both]
    exact and_congr (full.liftsCones_append ..)
      (ScalarEnd.transfer _ (fun c => DerivedHom.scalarEnd_append _ _ c)
        (full.append_bijective ..)).symm
  of_simple {_ _ a _ _} gen src dst scalar := by
    induction a using induction with | named _ F =>
    have m := F.determinedOn .cohomological F gen
      (fun i j => (src i j).line.below)
      (fun i j => (dst i j).line.above)
    exact m.coherentScalarEnd_iff.mpr scalar

end DG.MarkedDG.CoherentScalar

end

end OAI.CategoryTheory
