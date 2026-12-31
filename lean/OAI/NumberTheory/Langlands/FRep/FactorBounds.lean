module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.TraceSpectra
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Assembling bounds on good eigenvalues from simple subquotients
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Filter

/-- If X must satisfy P, it often suffices to show this on its simple
subquotients (and close under constituent extensions). -/
lemma of_simple_factors {k G : Type} [Field k] [Group G]
    (P : FRep k G → Prop) (X : FRep k G)
    (zero : ∀ Y : FRep k G, Y.IsSubquotient X → Y.dim = 0 → P Y)
    (simple : ∀ Y : FRep k G, Y.IsSubquotient X → Y.Simple → P Y)
    (ext : ∀ A B C : FRep k G, A.SES B C → B.IsSubquotient X → P A → P C → P B) :
    P X := by
  refine ses_induction X (P := fun Y => Y.IsSubquotient X → P Y) ?_ ?_
    (IsSubquotient.refl X)
  · exact fun _ hz he => zero _ he hz
  · intro A B C e hs ih h
    exact ext A B C e h (simple A (e.isSubquotient_left.trans h) hs)
      (ih (e.isSubquotient_right.trans h))

variable {F : Type} [Field F] [NumberField F] {k : Type} [Field k] [IsAlgClosed k]
  (X : FRep k (AbsGal F)) (l : Filter (FinPlace F))

private lemma nil (hd : X.dim = 0) (v : FinPlace F) : X.aFrobRoots v = 0 :=
  Multiset.card_eq_zero.mp ((X.card_roots v.aFrob).trans hd)

lemma all_frob_roots (P : FinPlace F → k → Prop)
    (h : ∀ Y, IsSubquotient Y X → Y.Simple →
      ∀ᶠ v in l, ∀ x ∈ Y.aFrobRoots v, P v x) :
    ∀ᶠ v in l, ∀ x ∈ X.aFrobRoots v, P v x := by
  refine of_simple_factors (fun Y => ∀ᶠ v in l, ∀ x ∈ Y.aFrobRoots v, P v x) X ?_ h ?_
  · exact fun _ _ hd => .of_forall (by simp [nil _ hd])
  · intro A B C e _ ha hc
    filter_upwards [ha,hc] with v av cv
    rw [aFrobRoots, e.roots]
    exact fun x hx => (Multiset.mem_add.mp hx).elim (av x) (cv x)

lemma label_frob_roots {ι : Type} (P : FinPlace F → k → ι → Prop)
    (h : ∀ Y, IsSubquotient Y X → Y.Simple →
      ∃ i, ∀ᶠ v in l, ∀ x ∈ Y.aFrobRoots v, P v x i) :
    ∃ s : Finset ι, ∀ᶠ v in l, ∀ x ∈ X.aFrobRoots v, ∃ i ∈ s, P v x i := by
  classical
  refine of_simple_factors (fun Y => ∃ s : Finset ι,
    ∀ᶠ v in l, ∀ x ∈ Y.aFrobRoots v, ∃ i ∈ s, P v x i) X ?_ ?_ ?_
  · exact fun _ _ hd => ⟨∅, .of_forall (by simp [nil _ hd])⟩
  · intro Y hy hs
    obtain ⟨i,hi⟩ := h Y hy hs
    exact ⟨{i}, by simpa⟩
  · rintro A B C e _ ⟨s,hs⟩ ⟨t,ht⟩
    refine ⟨s ∪ t,?_⟩
    filter_upwards [hs,ht] with v sv tv
    rw [aFrobRoots,e.roots]
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨i,hi,hp⟩ := sv _ hx
      exact ⟨_,Finset.mem_union_left _ hi,hp⟩
    · obtain ⟨i,hi,hp⟩ := tv _ hx
      exact ⟨_,Finset.mem_union_right _ hi,hp⟩

lemma field_frob_roots (ι : AlgClosure ℚ →+* k)
    (h : ∀ Y, IsSubquotient Y X → Y.Simple →
      ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
        ∀ᶠ v in l, RootsOver ι E (Y.aFrobRoots v)) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ᶠ v in l, RootsOver ι E (X.aFrobRoots v) := by
  refine of_simple_factors _ X ?_ h ?_
  · intro Y _ hd
    refine ⟨⊥,inferInstance,.of_forall fun v => ?_⟩
    rw [nil _ hd]
    exact fun _ _ => ⟨0,by simp⟩
  · rintro A B C e _ ⟨E,fd,ha⟩ ⟨E',fd',hc⟩
    refine ⟨E ⊔ E',inferInstance,?_⟩
    filter_upwards [ha,hc] with v av cv
    suffices B.aFrobRoots v = A.aFrobRoots v + C.aFrobRoots v by
      rw [this]
      intro j hj
      obtain ⟨s,hs,hs'⟩ := av j (fun x hx => hj x ((show E ≤ _ from le_sup_left) hx))
      obtain ⟨t,ht,ht'⟩ := cv j (fun x hx => hj x ((show E' ≤ _ from le_sup_right) hx))
      exact ⟨s+t, by rw [Multiset.map_add,hs,ht], by rw [Multiset.map_add,hs',ht']⟩
    exact e.roots _

end OAI.NumberTheory.Langlands.FRep
