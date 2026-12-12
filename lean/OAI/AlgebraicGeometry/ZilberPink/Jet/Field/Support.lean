module

public import OAI.NumberTheory.Transcendence.Fields.Kaehler
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite constant support

Uses the dSpan API. Compare also implicit-fiber finite support steps like
OAI.NumberTheory.Transcendence.IteratedPeriods.Implicit.Fiber, and the finite-derivation rank
calculation in OAI.NumberTheory.Transcendence.Schanuel.Ax.Reduction;
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

namespace FieldMotion
open OAI.NumberTheory.Transcendence Fields KaehlerDifferential IntermediateField

variable {E : Type} [Field E] [CharZero E] (k : Type) [Field k] [Algebra k E] {S : Set E}

lemma finite_der (fin : S.Finite) :
    FiniteDimensional (adjoin k S) (Derivation k (adjoin k S) (adjoin k S)) := by
  have : Module.Finite (adjoin k S) Ω[(adjoin k S)⁄k] := by
    rw [← Module.rank_lt_aleph0_iff,rank_kaehler,← rank_dSpan,
      Module.rank_lt_aleph0_iff,Module.Finite.iff_fg]
    exact Submodule.fg_span (fin.image _)
  exact Module.Finite.equiv (linearMapEquivDerivation k (adjoin k S))

omit [CharZero E] in
lemma select_aux (fin : S.Finite) (T : Set E) :
    ∃ C ⊆ T, C.Finite ∧
      dSpan k S ⊓ dSpan k T ≤ dSpan k C := by
  have f : (dSpan k S).FG := Submodule.fg_span (fin.image _)
  have ff : (dSpan k S ⊓ dSpan k T).FG := f.of_le inf_le_left
  let g (j : T) := dSpan k {(j : E)}
  have h : dSpan k T ≤ ⨆ j, g j := by
    refine dSpan_le.mpr fun x hx => le_iSup g ⟨x,hx⟩ ?_
    exact D_mem_dSpan rfl
  obtain ⟨s,r⟩ := IsCompactElement.exists_finset_of_le_iSup
    ((Submodule.fg_iff_compact _).mp ff) g (le_trans inf_le_right h)
  refine ⟨Subtype.val '' (s : Set T), Set.image_subset_iff.mpr (fun x _ => x.property), s.finite_toSet.image _,
    le_trans r (iSup₂_le fun j hj => ?_)⟩
  exact dSpan_mono (Set.singleton_subset_iff.mpr ⟨j,hj,rfl⟩)

variable {k}

/-- Killing the selected constants suffices to extend over K. -/
def Linked (F K : IntermediateField k E) (C : Set E) : Prop :=
  ∀ D : Derivation k F F, (∀ x : F, (x : E) ∈ C → D x = 0) →
    ∃ D' : Derivation K E E, ∀ x : F, D' x = (D x : E)

lemma linked (F K : IntermediateField k E) (C : Set E) (incl : C ⊆ F)
    (cut : dSpan k (F : Set E) ⊓ dSpan k (K : Set E) ≤ dSpan k C) :
    Linked F K C := by
  intro δ hz
  obtain ⟨d,ext⟩ := extend_derivation (E := E) ((Algebra.linearMap F E).compDer δ)
  have eq (x : F) : d x = (δ x : E) :=
    congrArg (fun a : Derivation k F E => a x) ext
  have zero : dSpan k C ≤ d.liftKaehlerDifferential.ker := by
    refine le_ker_lift.mpr fun x hx => ?_
    let y : F := ⟨x,incl hx⟩
    change d y = _
    rw [eq,hz y hx]
    rfl
  let U := dSpan k (F : Set E)
  have a : d.liftKaehlerDifferential.comp U.subtype ∈
      ((dProj K).comp U.subtype).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator,
      LinearMap.ker_comp,ker_dProj]
    exact fun x hx => zero (cut ⟨x.property,hx⟩)
  obtain ⟨p,pe⟩ := a
  refine ⟨p.compDer (D K E),fun x => ?_⟩
  change p (D K E (x : E)) = _
  rw [← dProj_D K, ← eq, ← d.liftKaehlerDifferential_comp]
  exact DFunLike.congr_fun pe ⟨D k E x,D_mem_dSpan x.property⟩

variable (k)

theorem select (fin : S.Finite) (T : Set E) :
    ∃ C ⊆ T, C.Finite ∧ Linked (adjoin k (S ∪ C)) (adjoin k T).acl C := by
  obtain ⟨C,le,s,cut⟩ := select_aux k fin T
  refine ⟨C,le,s,linked _ _ _ (fun x hx => subset_adjoin _ _ (.inr hx)) ?_⟩
  rw [dSpan_acl,dSpan_adjoin,dSpan_adjoin,dSpan_union,
    sup_comm,sup_inf_assoc_of_le _ (dSpan_mono le)]
  exact sup_le le_rfl cut

end FieldMotion
end OAI.AlgebraicGeometry.ZilberPink.Jet
