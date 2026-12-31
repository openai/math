module

public import OAI.NumberTheory.Langlands.FRep.RangeBasic
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Range and weight lemmas for geometric representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings] [GeoAPI] {p : ℕ} [Fact p.Prime]
  {F : Type} [Field F] [NumberField F]
  {X Y Z : FRep (QpBar p) (AbsGal F)} {a b c d : ℤ}

lemma Iso.effective_iff (e : X.Iso Y) : X.Effective ↔ Y.Effective := by
  rw [Effective, Effective, e.ht]

lemma SES.effective_iff (e : X.SES Y Z) (h : Y.Geometric) :
    Y.Effective ↔ X.Effective ∧ Z.Effective := by
  simp only [Effective, e.ht h, Multiset.mem_add, or_imp, forall_and]

lemma Effective.of_subquotient (r : Y.Effective) (h : Y.Geometric) (s : X.IsSubquotient Y) :
    X.Effective :=
  fun _ _ hi => r _ _ (Multiset.mem_of_le (s.ht_le h _) hi)

lemma effective_prod_iff (h : X.Geometric) (i : Y.Geometric) :
    (X.prod Y).Effective ↔ X.Effective ∧ Y.Effective :=
  (X.ses_prod Y).effective_iff (h.prod i)

lemma effective_zero : (0 : FRep (QpBar p) (AbsGal F)).Effective := by simp [Effective, ht_zero]

lemma effective_pi_iff {ι : Type} [Fintype ι] {V : ι → FRep (QpBar p) (AbsGal F)}
    (h : ∀ i, (V i).Geometric) :
    (pi V).Effective ↔ ∀ i, (V i).Effective := by
  simp only [Effective, ht_pi h, Multiset.mem_sum, Finset.mem_univ, true_and, forall_exists_index]
  exact ⟨fun h i τ j => h τ j i, fun h τ j i => h i τ j⟩

lemma Effective.tensor (r : X.Effective) (s : Y.Effective)
    (h : X.Geometric) (i : Y.Geometric) :
    (X.tensor Y).Effective := by
  intro τ i' hi
  rw [h.ht_tensor i, Multiset.mem_bind] at hi
  obtain ⟨x, hx, hi⟩ := hi
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hi
  exact add_nonneg (r _ _ hx) (s _ _ hy)


lemma Iso.htRange_iff (e : X.Iso Y) : X.HTRange a b ↔ Y.HTRange a b := by
  rw [HTRange, HTRange, e.ht]

lemma SES.htRange_iff (e : X.SES Y Z) (h : Y.Geometric) :
    Y.HTRange a b ↔ X.HTRange a b ∧ Z.HTRange a b := by
  simp only [HTRange, e.ht h, Multiset.mem_add, or_imp, forall_and]

lemma HTRange.of_subquotient (r : Y.HTRange a b) (h : Y.Geometric) (s : X.IsSubquotient Y) :
    X.HTRange a b :=
  fun _ _ hi => r _ _ (Multiset.mem_of_le (s.ht_le h _) hi)

lemma htRange_prod_iff (h : X.Geometric) (i : Y.Geometric) :
    (X.prod Y).HTRange a b ↔ X.HTRange a b ∧ Y.HTRange a b :=
  (X.ses_prod Y).htRange_iff (h.prod i)

lemma htRange_zero : (0 : FRep (QpBar p) (AbsGal F)).HTRange a b := by simp [HTRange, ht_zero]

lemma htRange_pi_iff {ι : Type} [Fintype ι] {V : ι → FRep (QpBar p) (AbsGal F)}
    (h : ∀ i, (V i).Geometric) :
    (pi V).HTRange a b ↔ ∀ i, (V i).HTRange a b := by
  simp only [HTRange, ht_pi h, Multiset.mem_sum, Finset.mem_univ, true_and, forall_exists_index]
  exact ⟨fun h i τ j => h τ j i, fun h τ j i => h i τ j⟩

lemma HTRange.tensor (r : X.HTRange a b) (s : Y.HTRange c d)
    (h : X.Geometric) (i : Y.Geometric) :
    (X.tensor Y).HTRange (a+c) (b+d) := by
  intro τ i' hi
  rw [h.ht_tensor i, Multiset.mem_bind] at hi
  obtain ⟨x, hx, hi⟩ := hi
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hi
  exact ⟨add_le_add (r _ _ hx).1 (s _ _ hy).1, add_le_add (r _ _ hx).2 (s _ _ hy).2⟩

lemma HTRange.dual (r : X.HTRange a b) (h : X.Geometric) : X.dual.HTRange (-b) (-a) := by
  intro τ i hi
  rw [h.ht_dual, Multiset.mem_map] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  simpa [Set.mem_Icc, and_comm] using r τ _ hx

lemma HTRange.tate (r : X.HTRange a b) (h : X.Geometric) (n : ℤ) :
    (X.tate n).HTRange (a+n) (b+n) := by
  intro τ i hi
  rw [h.ht_tate, Multiset.mem_map] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  simpa [Set.mem_Icc] using r τ _ hx

lemma HTRange.effective_tate (r : X.HTRange a b) (h : X.Geometric) :
    (X.tate (-a)).Effective := by
  apply HTRange.effective (b := b + -a)
  simpa only [add_neg_cancel] using r.tate h (-a)

lemma HTRange.effective_dual_tate (r : X.HTRange a b) (h : X.Geometric) :
    (X.dual.tate b).Effective := by
  simpa only [neg_neg] using (r.dual h).effective_tate h.dual

lemma Geometric.exists_effective_tate (h : X.Geometric) :
    ∃ n, (X.tate n).Effective :=
  let ⟨a, _, r⟩ := X.exists_htRange
  ⟨-a, r.effective_tate h⟩

lemma Effective.tate (e : X.Effective) (h : X.Geometric) {n : ℤ} (hn : 0 ≤ n) :
    (X.tate n).Effective := by
  intro τ i hi
  rw [h.ht_tate, Multiset.mem_map] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  exact add_nonneg (e _ _ hx) hn

lemma Iso.arithWeight (e : X.Iso Y) : X.arithWeight = Y.arithWeight := by
  simp only [FRep.arithWeight, e.ht, e.dim]

lemma Geometric.dim_mul_arithWeight (h : X.Geometric) :
    (X.dim : ℚ) * X.arithWeight =
      2 * (∑ τ, ((X.ht τ).sum : ℚ)) / Module.finrank ℚ F := by
  by_cases hd : X.dim = 0
  · have h0 (τ) := Multiset.card_eq_zero.mp ((h.ht_card τ).trans hd)
    simp [hd, h0]
  have hpos : 0 < X.dim := Nat.pos_of_ne_zero hd
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [← dim_finrank_mul_arithWeight_of_pos hpos]
  field_simp

lemma SES.dim_mul_arithWeight (e : X.SES Y Z) (h : Y.Geometric) :
    (Y.dim : ℚ) * Y.arithWeight = X.dim * X.arithWeight + Z.dim * Z.arithWeight := by
  obtain ⟨hx, hz⟩ := e.geometric h
  simp only [h.dim_mul_arithWeight, hx.dim_mul_arithWeight, hz.dim_mul_arithWeight,
    e.ht h, Multiset.sum_add, Int.cast_add, Finset.sum_add_distrib, mul_add, add_div]

lemma Geometric.arithWeight_dual (h : X.Geometric) :
    X.dual.arithWeight = -X.arithWeight := by
  simp only [arithWeight, h.ht_dual, Multiset.sum_map_neg (f := fun x : ℤ => x),
    Multiset.map_id',
    Int.cast_neg, Finset.sum_neg_distrib, dim_dual, mul_neg, neg_div]

lemma Geometric.arithWeight_tensor (h : X.Geometric) (i : Y.Geometric)
    (hx : X.dim ≠ 0) (hy : Y.dim ≠ 0) :
    (X.tensor Y).arithWeight = X.arithWeight + Y.arithWeight := by
  have sums (s t : Multiset ℤ) :
      (s.bind fun x => t.map (x + ·)).sum = t.card * s.sum + s.card * t.sum := by
    simp only [Multiset.sum_bind,
      Multiset.sum_map_add (g := fun x : ℤ => x), Multiset.map_const', Multiset.map_id',
      Multiset.sum_replicate, nsmul_eq_mul]
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left (f := fun x : ℤ => x)]
    simp only [Multiset.map_const', Multiset.map_id', Multiset.sum_replicate, nsmul_eq_mul]
  simp only [arithWeight, dim_tensor, h.ht_tensor i, sums, h.ht_card, i.ht_card]
  push_cast
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  field_simp

lemma arithWeight_tateLine (n : ℤ) : (tateLine F p n).arithWeight = 2 * n := by
  have : 0 < Module.finrank ℚ F := Module.finrank_pos
  simp [arithWeight, ht_tateLine, NumberField.Embeddings.card]
  field_simp

lemma Geometric.arithWeight_tate (h : X.Geometric) (hx : X.dim ≠ 0) (n : ℤ) :
    (X.tate n).arithWeight = X.arithWeight + 2 * n := by
  rw [← (X.tensor_tateLine n).arithWeight,
    h.arithWeight_tensor (geometric_tateLine _) hx (by simp), arithWeight_tateLine]

lemma HTRange.arithWeight_mem (r : X.HTRange a b) (h : X.Geometric) (hx : X.dim ≠ 0) :
    X.arithWeight ∈ Set.Icc (2 * (a : ℚ)) (2 * (b : ℚ)) := by
  have hl := (r.effective_tate h).nonneg
  have hu := (r.effective_dual_tate h).nonneg
  rw [h.arithWeight_tate hx, Int.cast_neg] at hl
  rw [h.dual.arithWeight_tate (by simpa using hx), h.arithWeight_dual] at hu
  constructor <;> linarith

end OAI.NumberTheory.Langlands.FRep
