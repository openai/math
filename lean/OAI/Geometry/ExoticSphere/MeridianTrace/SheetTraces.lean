import OAI.Geometry.ExoticSphere.MeridianTrace.MeridianModel

/-!
The cyclic presentation identifies evaluations of product sheets with Hochschild traces, compatibly
with fully faithful generating maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MeridianTrace
open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat

section
variable {S T : Morita.BundledCategory} {a : S → T}
  (F : Morita.QuasiFunctor S.underlying T.underlying a)

lemma gen_stand {I : Type*} {a b : I → T} (gen : T.Generates a)
    (e : ∀ i, T.Isomorphic (b i) (a i)) :
    T.Generates b :=
  Morita.BundledCategory.generates_iff.mpr fun y =>
    (gen.builtFrom y).bind (by
      rintro _ ⟨i, rfl⟩
      exact (Morita.BundledCategory.BuiltFrom.of ⟨i, rfl⟩).isomorphic (e i))

lemma exists_dense_realization :
    ∃ r : F.bimodule.Realization, ∀ x : r.target, ∃ j : T, r.target.Isomorphic
      (r.targetInclusion.obj j) x := by
  let r := F.bimodule.realize
  refine ⟨r, ?_⟩
  change ∀ x : S ⊕ T, ∃ j : T, r.target.Isomorphic (r.targetInclusion.obj j) x
  rintro (i|j)
  · exact ⟨a i, ⟨r.iso i⟩⟩
  · exact ⟨j, Morita.BundledCategory.Isomorphic.refl _ _⟩

theorem ArrowIdentifiesClasses (ff : F.FullyFaithful) (gen : T.Generates a) :
    IdentifiesClasses (HochschildChains.unitClass S.underlying.toCategory)
      (fun i => HochschildChains.unitClass T.underlying.toCategory (a i)) := by
  obtain ⟨r, ess⟩ := exists_dense_realization F
  let v : T.underlying.toCategory ⟶ r.target.underlying.toCategory := r.targetInclusion
  let u : S.underlying.toCategory ⟶ r.target.underlying.toCategory := r.sourceInclusion
  have wv : MoritaEquivalence v :=
    ⟨(qff_iff_quasiFunctor _).mpr r.fullyFaithful, EssSurjH₀.splitGenerates ess⟩
  have gu := gen.transOp (DGCat.quasiFunctor v) wv.2
  have wu : MoritaEquivalence u :=
    ⟨(qff_iff_quasiFunctor _).mpr (r.u_ff ff),
      gen_stand gu (fun i => ⟨(r.iso i).symm⟩)⟩
  exact (HochschildChains.unitClass_natural u wu).trans (HochschildChains.ally_marks v wv a u.obj
      r.iso).symm

end

section
open OAI.CategoryTheory.DG.BarGluing OAI.CategoryTheory.DG.Seam

variable {s : Seam.{0}} {F : SplitDiagram (TermContext s.Color) DGCat} {p q : s.Node} {Z : DGCat}
    {k : GluedHom F p q} {t : F.barDiagram ⟶ (Functor.const _).obj Z}

lemma RepresentsClass.formula (f : k.TraceIso t)
    {a hit sheet}
    (e : RepresentsClass t k a hit sheet) :
    f.homMap sheet = derivedCoend.leg k.coefficients a hit := by
  obtain ⟨u, v, g, rfl, h, rfl⟩ := e
  rw [← eq_of_heq h]
  exact congrArg (Grassmann.coeff ∅) (f.fromGenerator u v g)

end

open Skein Skein.TangleCategory Skein.SignedDisk Skein.EnhancedSewing

variable {K : BallOperations} {R : PhasedCategories} {T : TangleOperations} {P : TangleCategories}
    {r : FilmEvaluation K R} (o : MeridianModel T P r)

namespace MeridianModel

theorem agrees_after_embedding [BarGluing.HasTraceFormula] (p q : OrderedConfig) :
    IdentifiesClasses (fun a : DiskTangle p q => sheetValue r a)
      (fun a => HochschildChains.unitClass (o.cyclicPresentation.action p q)
          (o.cyclicPresentation.pin p q a)) := by
  obtain ⟨f⟩ :=
    BarGluing.HasTraceFormula.exists_traceIso o.cyclicPresentation.segal o.cyclicPresentation.rigid
      o.cyclicPresentation.colim
    (o.cyclicPresentation.gluedHom p q)
  refine IdentifiesClasses.trans ?_ (o.realizesSheets.equivalentToTrivial p q).identifiesClasses
  exact ⟨f.homMap.comp (o.bound.link.mapCohomology (i := p) (i' := q)),
    f.bijective.comp (o.bound.ff p q),
    fun a => (o.realizesSheets.representsClass a).formula f⟩

include o in

theorem agrees_with_unitClass [BarGluing.HasTraceFormula] (p q : OrderedConfig) :
    IdentifiesClasses (fun a : DiskTangle p q => sheetValue r a)
      (HochschildChains.unitClass (P.cell p.config q.config).toCategory) :=
  (o.agrees_after_embedding p q).trans (ArrowIdentifiesClasses
    (S := (P.cell p.config q.config).bundled) (T := (o.cyclicPresentation.action p q).bundled)
    (o.realizesActions.place p q)
    (o.realizesActions.ff p q) (o.realizesActions.gen p q)).symm

end MeridianModel
end MeridianTrace

end

end OAI.Geometry.ExoticSphere
