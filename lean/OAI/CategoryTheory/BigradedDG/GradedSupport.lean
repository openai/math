import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction
import OAI.Geometry.ExoticSphere.Charge.CollarAction

/-!
We track the support of graded modules under retractions, shifts and finite generation.
-/

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

/-! Support tests on modules. -/

def rightSupport (P : Morita.RightModule A) (i : I) := Morita.cohomSupport (P.c () i)

def leftSupport (P : Morita.LeftModule A) (i : I) := Morita.cohomSupport (P.c i ())

lemma sp_sub {X Y : Cochain} (f : Morita.CohomologyMap X Y) (h : Injective f) :
    Morita.cohomSupport X ⊆ Morita.cohomSupport Y := by
  rintro d ⟨x, g, n⟩
  exact ⟨_, f.map_degree g, fun z => n (h (z.trans (map_zero f).symm))⟩

lemma sp_eq {X Y : Cochain} (f : Morita.CohomologyMap X Y) (h : Bijective f) :
    Morita.cohomSupport X = Morita.cohomSupport Y :=
  (sp_sub f h.1).antisymm (sp_sub (f.inv h) (LeftInverse.injective (f.apply_inv h)))

lemma sp_de {P Q : Morita.Bimodule A B} (f : Morita.DerivedEquivalence P Q) (i j) :
    Morita.cohomSupport (P.c i j) = Morita.cohomSupport (Q.c i j) :=
  sp_eq f.cohomMap (f.bijective i j)

lemma sp_empty {X : Cochain} (sub : Subsingleton (Morita.Cohomology X)) :
    Morita.cohomSupport X = ∅ :=
  eq_empty_of_forall_notMem (by rintro _ ⟨_, _, n⟩; exact n (sub.elim _ _))

lemma roof_empty : Morita.BoundedAbove ∅ := ⟨0, fun _ h => h.elim⟩

namespace rightSupport
variable {S : Morita.BundledCategory} (P : Morita.RightModule S.underlying)

lemma retract {x y : S} (r : S.Retract x y) :
    rightSupport P x ⊆ rightSupport P y := by
  apply sp_sub (Morita.CohomologyMap.atRight (P.pairRight ..) r.deg_out)
  apply LeftInverse.injective (g := fun a => a ◁ r.inl)
  intro a
  change (a ◁ r.out) ◁ r.inl = a
  rw [Morita.rightAction_assoc, r.id, Morita.rightAction_one]

lemma eq_of_equivalent {x y : S} (e : S.Isomorphic x y) : rightSupport P x = rightSupport P y := by
  obtain ⟨i⟩ := e
  exact (retract P ⟨_, _, i.degree, i.inv_degree, i.inverse_laws.2⟩).antisymm
    (retract P ⟨_, _, i.inv_degree, i.degree, i.inverse_laws.1⟩)

lemma roof_gen (t : Morita.BoundedTestCriterion) {α : Type*} {f : α → S}
    (gen : S.Generates f) (h : ∀ a, Morita.BoundedAbove (rightSupport P (f a))) (x) :
    Morita.BoundedAbove (rightSupport P x) := by
  refine t.boundedAbove (range f) x 0 0 ?_ le_rfl ?_ P ?_ ?_
  · exact Morita.Homogeneous.zero
  · intro Q z
    have := gen Q (fun _ => z _ (mem_range_self _)) x
    exact fun _ _ _ => Subsingleton.elim _ _
  · rintro _ ⟨i, rfl⟩; exact h i
  · intro a
    refine ⟨1, ?_⟩
    rw [iterate_one]
    exact map_zero (P.rightAction a)

lemma exists_finite_shift_cover {x} {set} (h : S.RetractOfShifts x set) :
    ∃ n, ∃ y : Fin n → S, ∃ d : Fin n → Degree,
      (∀ i, set (y i) (d i)) ∧
      ∀ k ∈ rightSupport P x, ∃ i, k + d i ∈ rightSupport P (y i) := by
  obtain ⟨n, y, u, v, g, e⟩ := h
  choose d s gu gv using g
  refine ⟨n, y, d, s, ?_⟩
  rintro k ⟨a, ga, na⟩
  by_contra! z
  apply na
  unfold Morita.BundledCategory.one at e
  rw [← Morita.rightAction_one a, ← e, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hi : a ◁ v i = 0 := by
    by_contra hn; exact z i ⟨_, ga.rightAction (gv i), hn⟩
  rw [←Morita.rightAction_assoc, hi, map_zero]
  rfl

lemma boundedAbove_of_generated {x} {set} (h : S.RetractOfShifts x set)
    (b : ∀ y d, set y d → Morita.BoundedAbove (rightSupport P y)) :
    Morita.BoundedAbove (rightSupport P x) := by
  obtain ⟨n, y, d, s, h⟩ := exists_finite_shift_cover P h
  choose m bm using fun i => b _ _ (s i)
  obtain ⟨c, bc⟩ := Finite.bddAbove_range (fun i => m i - (d i).1)
  refine ⟨c, fun k g => ?_⟩
  obtain ⟨i, hi⟩ := h k g
  exact (le_sub_iff_add_le.mpr (bm i _ hi)).trans (bc ⟨i, rfl⟩)

lemma hasDeltaLowerBound_of_generated {x} {set} (h : S.RetractOfShifts x set) (m)
    (b : ∀ y d, set y d → Morita.HasDeltaLowerBound (rightSupport P y) (m + totalDegree d)) :
    Morita.HasDeltaLowerBound (rightSupport P x) m := by
  obtain ⟨n, y, d, s, h⟩ := exists_finite_shift_cover P h
  intro k g
  obtain ⟨i, hi⟩ := h k g
  have := b _ _ (s i) _ hi
  simp only [totalDegree, Prod.fst_add, Prod.snd_add] at this ⊢
  omega

end rightSupport

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport

namespace OAI.CategoryTheory.BigradedDG.ReflectedSupport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Set Function

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}

variable {f : I → J} {F : Morita.QuasiFunctor A B f}

lemma rightSupport_comp (r : Morita.RightAdjoint F) (P : Morita.RightModule B) (i) :
    rightSupport (P ⊚ r.bimodule) i = rightSupport P (f i) :=
  (sp_eq (Morita.CohomologyMap.atRight (Morita.Bimodule.insertPair ..) (r.generator_gr i))
    (r.enter_bij P () i)).symm

lemma sigR_t (ff : F.FullyFaithful) (P : Morita.RightModule A) (i) :
    rightSupport (P ⊚ F.bimodule) (f i) = rightSupport P i :=
  (sp_eq (Morita.CohomologyMap.atRight (Morita.Bimodule.insertPair ..) (F.degree_mark i))
    ((ff.corep i).barPairing_bij P ())).symm

lemma sigR_de {P Q : Morita.RightModule A} (e : Morita.DerivedEquivalence P Q) (i) :
    rightSupport P i = rightSupport Q i :=
  sp_de e () i

lemma sigR_assoc (P : Morita.RightModule A) (Q : Morita.Bimodule A B) (R : Morita.Bimodule B C)
    (k) :
    rightSupport (P ⊚ Q ⊚ R) k = rightSupport ((P ⊚ Q) ⊚ R) k :=
  sigR_de (Morita.barAssociator ..) k

lemma fullyFaithful_core (A : Morita.IndexedCategory I) (i : I) :
    (Morita.endInclusion A i).FullyFaithful := by
  unfold Morita.endInclusion
  intro x y
  rw [funext (A.inclusion_apply (fun _ : Unit => i) (i := x) (k := y))]
  exact bijective_id

end

end OAI.CategoryTheory.BigradedDG.ReflectedSupport
