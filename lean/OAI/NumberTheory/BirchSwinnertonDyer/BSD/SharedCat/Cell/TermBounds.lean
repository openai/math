module

public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices

/-!
# Term bounds for cell complexes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cell

variable {C : Type*} [Category* C] [Preadditive C]
  {I : Type*} [Preorder I] (c : Cell I)

section cochain
variable [c.HasCochain C] (X : I ⥤ C)

lemma strictlyBounded_cochain_of_finite_range (h : (Set.range c.deg).Finite) :
    (c.cochain X).StrictlyBounded := by
  rw [CochainComplex.strictlyBounded_iff_finite]
  refine h.subset fun n hn => ?_
  by_contra h'
  exact hn (c.isZero_cochain_X X n fun i hi => (h' ⟨i, hi⟩).elim)

lemma strictlyBounded_cochain [Finite I] : (c.cochain X).StrictlyBounded :=
  c.strictlyBounded_cochain_of_finite_range X (Set.finite_range _)

lemma isZero_cochain_X_iff (n) :
    IsZero ((c.cochain X).X n) ↔ ∀ i, c.deg i = n → IsZero (X.obj i) := by
  refine ⟨fun h i hi => ?_, c.isZero_cochain_X X n⟩
  rw [IsZero.iff_id_eq_zero, ← c.ι_π X hi, h.eq_of_tgt (c.ι X n i) 0, zero_comp]

lemma isStrictlyGE_cochain_iff (a) :
    (c.cochain X).IsStrictlyGE a ↔ ∀ i, c.deg i < a → IsZero (X.obj i) := by
  simp only [CochainComplex.isStrictlyGE_iff, isZero_cochain_X_iff]
  exact ⟨fun h i hi => h _ hi i rfl, fun h _ hn i hi => h i (hi.symm ▸ hn)⟩

lemma isStrictlyLE_cochain_iff (b) :
    (c.cochain X).IsStrictlyLE b ↔ ∀ i, b < c.deg i → IsZero (X.obj i) := by
  simp only [CochainComplex.isStrictlyLE_iff, isZero_cochain_X_iff]
  exact ⟨fun h i hi => h _ hi i rfl, fun h _ hn i hi => h i (hi.symm ▸ hn)⟩

end cochain

section total
variable [HasLimitsOfShape (Discrete I) C] (X : ChDiagram I C)

lemma isZero_total_X_iff (n) :
    IsZero ((c.total X).X n) ↔ ∀ i, IsZero ((X.obj i).X (n - c.deg i)) := by
  refine ⟨fun h i => ?_, fun h => c.isZero_total_X X n (fun q i hi => hi ▸ h i)⟩
  rw [IsZero.iff_id_eq_zero, ← c.totalι_totalπ X rfl, h.eq_of_tgt (c.totalι ..) 0, zero_comp]

lemma isStrictlyGE_total_iff (a) :
    (c.total X).IsStrictlyGE a ↔ ∀ i, (X.obj i).IsStrictlyGE (a - c.deg i) := by
  simp only [CochainComplex.isStrictlyGE_iff, isZero_total_X_iff]
  constructor
  · intro h i q hq
    simpa using h (q + c.deg i) (by omega) i
  · intro h n hn i
    exact h i _ (by omega)

lemma isStrictlyGE_total_add (a b) (ha : ∀ i, a ≤ c.deg i)
    (hb : ∀ i, (X.obj i).IsStrictlyGE b) :
    (c.total X).IsStrictlyGE (a+b) :=
  (c.isStrictlyGE_total_iff X _).mpr fun i =>
    (X.obj i).isStrictlyGE_of_ge _ b (by have := ha i; omega)

lemma isStrictlyLE_total_iff (a) :
    (c.total X).IsStrictlyLE a ↔ ∀ i, (X.obj i).IsStrictlyLE (a - c.deg i) := by
  simp only [CochainComplex.isStrictlyLE_iff, isZero_total_X_iff]
  constructor
  · intro h i q hq
    simpa using h (q + c.deg i) (by omega) i
  · intro h n hn i
    exact h i _ (by omega)

lemma isStrictlyLE_total_add (a b) (ha : ∀ i, a ≥ c.deg i)
    (hb : ∀ i, (X.obj i).IsStrictlyLE b) :
    (c.total X).IsStrictlyLE (a+b) :=
  (c.isStrictlyLE_total_iff X _).mpr fun i =>
    (X.obj i).isStrictlyLE_of_le b _ (by have := ha i; omega)

lemma strictlyBounded_of_total (h : (c.total X).StrictlyBounded) (i) :
    (X.obj i).StrictlyBounded := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨_,_,(c.isStrictlyGE_total_iff X a).mp ha i,(c.isStrictlyLE_total_iff X b).mp hb i⟩

lemma strictlyBounded_total [Finite I] (h : ∀ i, (X.obj i).StrictlyBounded) :
    (c.total X).StrictlyBounded := by
  obtain ⟨a,b,h⟩ := CochainComplex.StrictlyBounded.uniform h
  obtain ⟨u,hu⟩ := (Set.finite_range c.deg).bddBelow
  obtain ⟨v,hv⟩ := (Set.finite_range c.deg).bddAbove
  exact ⟨_,_,
    c.isStrictlyGE_total_add X u a (fun i => hu ⟨i,rfl⟩) (fun i => (h i).1),
    c.isStrictlyLE_total_add X v b (fun i => hv ⟨i,rfl⟩) (fun i => (h i).2)⟩

end total
end Cell
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
