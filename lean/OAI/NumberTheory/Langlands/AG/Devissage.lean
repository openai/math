module

import Mathlib.Data.Int.LeastGreatest
public import OAI.NumberTheory.Langlands.AG.Length
import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
import OAI.NumberTheory.Langlands.AG.QC.Abelian
import OAI.NumberTheory.Langlands.AG.ExactAPI
import OAI.NumberTheory.Langlands.AG.ExactPair.Image
import OAI.NumberTheory.Langlands.AG.Noetherian

/-!
# Dévissage with generic points
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Devissage

open Space QC

variable {k : Type} [Field k] {X : Space k} {s : Set X.Pt}
    {M N : QC X}

/-- A class closed under extensions, among coherent modules with given support bound. -/
structure Extensions (s : Set X.Pt) (P : QC X → Prop) : Prop where
  zero ⦃M : QC X⦄ : IsZero M → P M
  middle ⦃A B C : QC X⦄ ⦃u : A ⟶ B⦄ ⦃v : B ⟶ C⦄ :
    SEPair u v → B.CohOn s → P A → P C → P B

/-- Also closed under kernels of epimorphisms. -/
structure Stable (s : Set X.Pt) (P : QC X → Prop) : Prop extends Extensions s P where
  left ⦃A B C : QC X⦄ ⦃u : A ⟶ B⦄ ⦃v : B ⟶ C⦄ :
    SEPair u v → B.CohOn s → P B → P C → P A

variable [FTSep X] [GLengthAPI k]

private lemma minimal_point (h : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ y < x := by
  have hX := GLengthAPI.dim_finite X
  obtain ⟨n,hn⟩ := exists_dim_le_nat hX
  obtain ⟨i,⟨x,hx,rfl⟩,hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun i => ∃ x ∈ s, iDim x = i)
      ⟨n,by rintro _ ⟨y,_,rfl⟩; exact (dim_le_nat hX n).mp hn (Set.mem_univ y)⟩
      (let ⟨y,h⟩ := h; ⟨_, y, h, rfl⟩)
  exact ⟨x,hx,fun y hy hlt => (iDim_lt hX hlt).not_ge (hm _ ⟨y,hy,rfl⟩)⟩

open TopologicalSpace

variable [GBasic k] {P : QC X → Prop}

lemma Extensions.of_quotients (hp : Extensions s P)
    (step : ∀ M : QC X, M.CohOn s →
      (∀ N : QC X, N.CohOn s → N.smallSupport ⊂ M.smallSupport → P N) →
      ∀ x ∈ M.smallSupport,
      ∃ N : QC X, ∃ a : M ⟶ N, Epi a ∧ x ∈ N.smallSupport ∧ P N)
    (hm : M.CohOn s) : P M := by
  have : NoetherianScheme X := {
    isNoetherianRing x := noethCharts_of_finiteType (FTSep.finiteType X).locallyFiniteType x
    compact := inferInstance }
  suffices h : ∀ t : Closeds X.Pt, ∀ M : QC X, M.CohOn s → M.smallSupport ⊆ t → P M from
    h ⊤ M hm (Set.subset_univ _)
  intro t
  apply wellFounded_lt.induction t
  clear t
  intro t ih
  rcases (t : Set X.Pt).eq_empty_or_nonempty with hem|hne
  · exact fun M h hs => hp.zero ((h.finite.eq_empty).mp (Set.eq_empty_of_subset_empty
      (hs.trans hem.subset)))
  have smaller (N : QC X) (hn : N.CohOn s) (h : N.smallSupport ⊂ t) : P N :=
    ih ⟨N.smallSupport, hn.finite.isClosed_smallSupport⟩ h N hn Set.Subset.rfl
  obtain ⟨x,hx,hmin⟩ := minimal_point hne
  intro M hm hs
  generalize d : M.stalkLength x = i
  revert M
  apply wellFounded_lt.induction i
  clear i
  intro i ih M hm hs d
  by_cases hx' : x ∈ M.smallSupport
  · obtain ⟨N,a,ha,hxN,hpN⟩ := step M hm
      (fun N hn h => smaller N hn (h.trans_subset hs)) x hx'
    have ses := SEPair.kernel a
    have hk := (G.sq s).mono _ ses.mono_f hm
    have hn := (G.sq s).epi a ha hm
    refine hp.middle ses hm (ih _ ?_ _ hk ?_ rfl) hpN
    · have hne := GLengthAPI.length_finite hm.finite (fun y hy => hmin y (hs hy))
      have hpos := mt (GLengthAPI.length_zero hn.finite x).mp (not_not.mpr hxN)
      have e := GLengthAPI.length_ses ses x
      rw [← d,e]
      rw [e] at hne
      have hf : (kernel a).stalkLength x ≠ ⊤ := fun e => hne (by rw [e]; simp)
      simpa using (ENat.add_lt_add_iff_left hf).mpr (pos_iff_ne_zero.mpr hpos)
    · exact (smallSupport_subobject (kernel.ι a) hk.finite hm.finite).trans hs
  · exact smaller M hm ⟨hs, fun h => hx' (h hx)⟩

/-- Isomorphism on a representative fiber. -/
def AtPoint (x : X.Pt) (a : M ⟶ N) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (y : X (CommAlgCat.of k K)),
    point y ⊥ = x ∧ Function.Bijective (a.app y)

lemma Stable.of_fiberwise (hp : Stable s P)
    (step : ∀ M : QC X, M.CohOn s → ∀ x ∈ M.smallSupport,
      ∃ N : QC X, ∃ a : M ⟶ N,
        N.CohOn M.smallSupport ∧ P N ∧ AtPoint x a)
    (hm : M.CohOn s) : P M := by
  refine hp.toExtensions.of_quotients ?_ hm
  intro M hm ih x hx
  obtain ⟨N,a,hn,hpN,K,_,_,y,rfl,b⟩ := step M hm x hx
  have hxN : point y ⊥ ∈ N.smallSupport :=
    (smallSupport_field ..).mpr
      (letI := (smallSupport_field ..).mp hx; b.1.nontrivial)
  let t := M.smallSupport
  have ses := (ExactPair.cokernel a).image_left
  have hc := (G.sq t).epi (cokernel.π a) ses.epi_g hn
  have hi := (G.sq t).mono _ ses.mono_f hn
  have hnc : point y ⊥ ∉ (cokernel a).smallSupport := by
    rw [smallSupport_field, not_nontrivial_iff_subsingleton]
    suffices h : ∀ m : (cokernel a).obj y, m = 0 from
      ⟨fun m n => (h m).trans (h n).symm⟩
    intro m
    obtain ⟨z,rfl⟩ := (epi_iff _).mp ses.epi_g y m
    obtain ⟨w,rfl⟩ := b.2 z
    change (a ≫ cokernel.π a).app y w = _
    rw [cokernel.condition]; rfl
  have hpC := ih _ (hc.mono hm.support) ⟨hc.support, fun h => hnc (h hx)⟩
  rw [smallSupport_extension ses hi.finite hc.finite] at hxN
  exact ⟨_, factorThruImage a, inferInstance, Or.resolve_right hxN hnc,
    hp.left ses (hn.mono hm.support) hpN hpC⟩

end Devissage
end OAI.NumberTheory.Langlands.AG
