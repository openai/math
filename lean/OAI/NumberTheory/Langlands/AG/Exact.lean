module

public import OAI.NumberTheory.Langlands.AG.GAPI
public import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.ExactAPI

/-!
# Exact functors on K₀ and basic properties of G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace K0

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  {P : C → Prop} {Q : D → Prop}

lemma isAdditive_functor (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (h : ∀ ⦃X⦄, P X → Q (F.obj X)) :
    IsAdditive P (fun X => cl Q (F.obj X)) where
  iso hx hy e := iso (h hx) (h hy) (F.mapIso e)
  rel hs hx hy hz := rel' ((SEPair.of hs).map F) (h hx) (h hy) (h hz)

/-- Lifting an exact functor. -/
lemma lift_functor (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (h : ∀ ⦃X⦄, P X → Q (F.obj X))
    {X : C} (hx : P X) :
    lift P (fun X => cl Q (F.obj X)) (cl P X) = cl Q (F.obj X) :=
  lift_cl (isAdditive_functor F h) hx

end K0

namespace QC

open Space
variable {k : Type} [CommRing k] {X Y : Space k} {s : Set X.Pt} {t : Set Y.Pt}

lemma serre_concrete [IsScheme X] (h : NoethCharts X)
    (s : Set X.Pt) : K0.Serre (QC.CohOn s) where
  mono f _ hn :=
    let hm := hn.finite.subobject h f
    ⟨hm, (smallSupport_subobject f hm hn.finite).trans hn.support⟩
  epi f _ hm :=
    ⟨hm.finite.quotient f, (smallSupport_quotient f).trans hm.support⟩
  zero h :=
    let hm := IsFinite.zero h
    ⟨hm, by rw [hm.eq_empty.mpr h]; exact Set.empty_subset _⟩
  ses hs hm hp :=
    ⟨IsFinite.extension hs hm.finite hp.finite, by
      rw [smallSupport_extension hs hm.finite hp.finite]
      exact Set.union_subset hm.support hp.support⟩

lemma noethCharts_of_ftSep [IsNoetherianRing k] (X : Space k) [FTSep X] : NoethCharts X :=
  noethCharts_of_finiteType (FTSep.finiteType X).locallyFiniteType

lemma pull_cl_concrete [IsScheme Y] {f : X ⟶ Y} (hf : Flat f)
    (h : ptMap f ⁻¹' t ⊆ s) {N : QC Y} (hn : N.CohOn t) :
    G.pull f s t (G.cl t N) = G.cl s ((QC.pull f).obj N) := by
  have := hf.leftExact
  have := hf.representable.scheme
  exact K0.lift_functor (QC.pull f) (Q := CohOn s) (P := CohOn t)
    (fun _ hp => hp.pull f h) hn

end QC

lemma gBasic (k : Type) [Field k] : GBasic k where
  serre {X} _ := QC.serre_concrete (QC.noethCharts_of_ftSep X)
  zero hm := hm.finite.eq_empty.mp (Set.Subset.antisymm hm.support (Set.empty_subset _))
  pull_cl h s hn := QC.pull_cl_concrete h s hn

end OAI.NumberTheory.Langlands.AG
