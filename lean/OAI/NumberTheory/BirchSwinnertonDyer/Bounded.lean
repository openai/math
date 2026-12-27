module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import Mathlib.Data.Int.Interval

/-!
# Boundedness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

open BSD.SharedCat HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C]

section zero

variable [HasZeroMorphisms C] (K : CochainComplex C ℤ)

/-- Strictly bounded. -/
def StrictlyBounded : Prop := ∃ a b, K.IsStrictlyGE a ∧ K.IsStrictlyLE b

/-- Cohomologically bounded. -/
def CohBounded : Prop := ∃ a b, K.IsGE a ∧ K.IsLE b

lemma strictlyBounded_iff_finite : K.StrictlyBounded ↔ {i | ¬ IsZero (K.X i)}.Finite := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    refine (Set.finite_Icc a b).subset fun i (hi : ¬ IsZero (K.X i)) => ⟨?_,?_⟩
    · exact not_lt.mp fun h => hi (K.isZero_of_isStrictlyGE a i h)
    · exact not_lt.mp fun h => hi (K.isZero_of_isStrictlyLE b i h)
  · intro h
    obtain ⟨a,ha⟩ := h.bddBelow
    obtain ⟨b,hb⟩ := h.bddAbove
    refine ⟨a,b,(K.isStrictlyGE_iff _).mpr fun i hi => ?_,(K.isStrictlyLE_iff _).mpr fun i hi => ?_⟩
    · exact not_not.mp fun h => hi.not_ge (ha h)
    · exact not_not.mp fun h => hi.not_ge (hb h)

lemma cohBounded_iff_finite_exact : K.CohBounded ↔ {i | ¬ K.ExactAt i}.Finite := by
  constructor
  · rintro ⟨a,b,ha,hb⟩
    refine (Set.finite_Icc a b).subset fun i (hi : ¬ K.ExactAt i) => ⟨?_,?_⟩
    · exact not_lt.mp fun h => hi (K.exactAt_of_isGE a i h)
    · exact not_lt.mp fun h => hi (K.exactAt_of_isLE b i h)
  · intro h
    obtain ⟨a,ha⟩ := h.bddBelow
    obtain ⟨b,hb⟩ := h.bddAbove
    refine ⟨a,b,(K.isGE_iff _).mpr fun i hi => ?_,(K.isLE_iff _).mpr fun i hi => ?_⟩
    · exact not_not.mp fun h => hi.not_ge (ha h)
    · exact not_not.mp fun h => hi.not_ge (hb h)

lemma cohBounded_iff_finite [∀ i, K.HasHomology i] :
    K.CohBounded ↔ {i | ¬ IsZero (K.homology i)}.Finite := by
  simp only [K.cohBounded_iff_finite_exact, exactAt_iff_isZero_homology]

variable {K}

lemma StrictlyBounded.finite (h : K.StrictlyBounded) : {i | ¬ IsZero (K.X i)}.Finite :=
  K.strictlyBounded_iff_finite.mp h

lemma CohBounded.finite [∀ i, K.HasHomology i] (h : K.CohBounded) :
    {i | ¬ IsZero (K.homology i)}.Finite :=
  K.cohBounded_iff_finite.mp h

lemma StrictlyBounded.cohBounded (h : K.StrictlyBounded) : K.CohBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a,b,by infer_instance,by infer_instance⟩

lemma StrictlyBounded.iso (h : K.StrictlyBounded) {L : CochainComplex C ℤ} (e : K ≅ L) :
    L.StrictlyBounded := by
  rw [strictlyBounded_iff_finite]
  refine h.finite.subset fun i hi hi' => hi ?_
  exact hi'.of_iso ((eval C _ i).mapIso e).symm

lemma StrictlyBounded.map (h : K.StrictlyBounded)
    {D : Type*} [Category* D] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    StrictlyBounded ((F.mapHomologicalComplex _).obj K) := by
  rw [strictlyBounded_iff_finite]
  exact h.finite.subset fun i hi hi' => hi (F.map_isZero hi')

variable {I : Type*} [Finite I] {X : I → CochainComplex C ℤ}

lemma StrictlyBounded.uniform (h : ∀ i, (X i).StrictlyBounded) :
    ∃ a b, ∀ i, (X i).IsStrictlyGE a ∧ (X i).IsStrictlyLE b := by
  choose a b ha hb using h
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddBelow
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨A,B,fun i => ⟨(X i).isStrictlyGE_of_ge A (a i) (hA ⟨i,rfl⟩),
    (X i).isStrictlyLE_of_le (b i) B (hB ⟨i,rfl⟩)⟩⟩

lemma CohBounded.uniform (h : ∀ i, (X i).CohBounded) :
    ∃ a b, ∀ i, (X i).IsGE a ∧ (X i).IsLE b := by
  choose a b ha hb using h
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddBelow
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨A,B,fun i => ⟨(X i).isGE_of_ge A (a i) (hA ⟨i,rfl⟩),
    (X i).isLE_of_le (b i) B (hB ⟨i,rfl⟩)⟩⟩

end zero

section add

variable [Preadditive C] {K : CochainComplex C ℤ}

lemma StrictlyBounded.shift (h : K.StrictlyBounded) (n : ℤ) : (K⟦n⟧).StrictlyBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a-n,b-n,K.isStrictlyGE_shift a _ _ (by omega), K.isStrictlyLE_shift b _ _ (by omega)⟩

lemma CohBounded.shift [CategoryWithHomology C] (h : K.CohBounded) (n : ℤ) :
    (K⟦n⟧).CohBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a-n,b-n,K.isGE_shift a _ _ (by omega), K.isLE_shift b _ _ (by omega)⟩

end add

section abelian

variable [Abelian C] {K L : CochainComplex C ℤ}

lemma CohBounded.qRel (h : K.CohBounded) (g : QRel K L) : L.CohBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨a,b,(g.isGE a).mp ha,(g.isLE b).mp hb⟩

lemma CohBounded.iso (h : K.CohBounded) (e : K ≅ L) : L.CohBounded :=
  h.qRel (.iso e)

end abelian
end CochainComplex

namespace BSD.SharedCat.LES

variable {D : Type*} [Category* D] [Abelian D]
  {A B C : CochainComplex D ℤ}
  {f : ∀ i, A.homology i ⟶ B.homology i}
  {g : ∀ i, B.homology i ⟶ C.homology i} (s : LES f g)

include s

lemma cohBounded₁ (hc : C.CohBounded) (hb : B.CohBounded) : A.CohBounded := by
  rw [A.cohBounded_iff_finite]
  refine ((hc.finite.preimage (f := fun i => i - 1)
    (fun _ _ _ _ h => by dsimp at h; omega)).union hb.finite).subset fun i hi => ?_
  change ¬ IsZero (C.homology (i-1)) ∨ ¬ IsZero (B.homology i)
  by_contra! h
  exact hi (s.isZero₁ i h.1 h.2)

lemma cohBounded₂ (ha : A.CohBounded) (hc : C.CohBounded) : B.CohBounded := by
  rw [B.cohBounded_iff_finite]
  refine (ha.finite.union hc.finite).subset fun i hi => ?_
  change ¬ IsZero (A.homology i) ∨ ¬ IsZero (C.homology i)
  by_contra! h
  exact hi (s.isZero₂ i h.1 h.2)

lemma cohBounded₃ (hb : B.CohBounded) (ha : A.CohBounded) : C.CohBounded := by
  rw [C.cohBounded_iff_finite]
  refine (hb.finite.union (ha.finite.preimage (f := fun i => i + 1)
    (fun _ _ _ _ h => by dsimp at h; omega))).subset fun i hi => ?_
  change ¬ IsZero (B.homology i) ∨ ¬ IsZero (A.homology (i+1))
  by_contra! h
  exact hi (s.isZero₃ i h.1 h.2)

end BSD.SharedCat.LES

end OAI.NumberTheory.BirchSwinnertonDyer
