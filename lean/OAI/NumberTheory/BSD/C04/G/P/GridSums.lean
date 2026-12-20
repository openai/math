module
public import OAI.NumberTheory.BSD.C04.G.P.PartitionFacts

/-!
# Fubini for physical grid cells

Structural lemmas independent of endpoint bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

variable {b : GRW} (r : Round b)

lemma denom_pos (i) : 0 < r.denom i := by
  unfold denom
  split
  · exact mul_pos (by exact_mod_cast b.W_pos) (by exact_mod_cast r.d_bounds.1)
  · exact_mod_cast b.R_pos

lemma mass_pos (i c) : 0 < r.mass i c :=
  div_pos (mul_pos ((r.col i).len_pos _) ((r.age i).len_pos _)) (r.denom_pos i)

lemma vol_pos (m) : 0 < r.vol m := Finset.prod_pos (fun _ _ ↦ r.mass_pos ..)

lemma mem_rect (i) {l u h c} :
    c ∈ r.rect i l u h ↔ c.col ∈ (r.col i).cells l u ∧ (r.age i).hi c.age ≤ h := by
  simp [rect]

lemma rect_mono (i) {l u h l' u' h'}
    (hl : l' ≤ l) (hu : u ≤ u') (hh : h ≤ h') :
    r.rect i l u h ⊆ r.rect i l' u' h' := by
  intro c hc
  rw [r.mem_rect] at hc ⊢
  exact ⟨(r.col i).cells_mono hl hu hc.1, hc.2.trans hh⟩

lemma sum_cell (i) (f : r.Cell i → ℝ) :
    ∑ c, f c = ∑ x, ∑ a, f ⟨x,a⟩ := by
  rw [← (r.cellEquiv i).symm.sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_vol_pi (s) :
    ∑ m ∈ Fintype.piFinset s, r.vol m = ∏ i, ∑ c ∈ s i, r.mass i c :=
  (Finset.prod_univ_sum _ _).symm

/-- Cells with one axis omitted. -/
abbrev Rest (i : Fin b.D) := (a : {a // a ≠ i}) → r.Cell a.val

def fill (i) (m : r.Rest i) (c : r.Cell i) : r.Cells :=
  (Equiv.piSplitAt i r.Cell).symm (c,m)

def restVol (i) (m : r.Rest i) : ℝ := ∏ a, r.mass a.val (m a)

lemma restVol_pos (i m) : 0 < r.restVol i m := Finset.prod_pos fun _ _ ↦ r.mass_pos ..

@[simp] lemma fill_self (i m c) : r.fill i m c i = c := by simp [fill]

lemma fill_ne (i m c) {a} (h : a ≠ i) :
    r.fill i m c a = m ⟨a,h⟩ := by simp [fill, h]

lemma vol_fill (i m c) :
    r.vol (r.fill i m c) = r.mass i c * r.restVol i m := by
  unfold vol restVol
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, fill_self]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [r.fill_ne _ _ _ a.property]

lemma sum_rest (i) (f : r.Cells → ℝ) :
    ∑ m, f m = ∑ m, ∑ c, f (r.fill i m c) := by
  rw [← (Equiv.piSplitAt i r.Cell).symm.sum_comp, Fintype.sum_prod_type_right]
  rfl

lemma sum_rest_pi (i) (s) (f : r.Cells → ℝ) :
    ∑ m ∈ Fintype.piFinset s, f m =
    ∑ m ∈ Fintype.piFinset (fun a : {a // a ≠ i} ↦ s a.val), ∑ c ∈ s i, f (r.fill i m c) := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_equiv (Equiv.piSplitAt i r.Cell) ?_ ?_
  · intro m
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · exact fun h ↦ ⟨h i, fun a ↦ h a.val⟩
    · rintro ⟨h,k⟩ a
      by_cases ha : a = i
      · subst a; exact h
      exact k ⟨a,ha⟩
  · intro m _
    unfold fill
    rw [Prod.mk.eta, Equiv.symm_apply_apply]

lemma sum_modulate (i) (f : r.Cells → ℝ)
    (hind : ∀ m a x y, f (r.fill i m ⟨x,a⟩) = f (r.fill i m ⟨y,a⟩))
    (g : (r.col i).Idx → ℝ)
    (hg : ∑ x, g x * (r.col i).len x = 0) :
    ∑ m, g (m i).col * (f m * r.vol m) = 0 := by
  rw [r.sum_rest i]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [r.sum_cell, Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  cases isEmpty_or_nonempty (r.col i).Idx
  · rw [Fintype.sum_empty]
  · let y : (r.col i).Idx := Classical.ofNonempty
    calc
      _ = (∑ x, g x * (r.col i).len x) *
          (f (r.fill i m ⟨y,a⟩) * (r.age i).len a / r.denom i * r.restVol i m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [vol_fill, fill_self, hind _ _ x y, mass]
        dsimp
        ring
      _ = 0 := by rw [hg, zero_mul]

/-- Restricting columns scales any column-invariant summand. -/
lemma sum_on_columns (i) (f : r.Cells → ℝ)
    (hind : ∀ m a x y, f (r.fill i m ⟨x,a⟩) = f (r.fill i m ⟨y,a⟩))
    (s : Finset (r.col i).Idx) (z : ℝ)
    (hz : ∑ x ∈ s, (r.col i).len x = z * ((r.col i).last - (r.col i).first)) :
    (∑ m, if (m i).col ∈ s then f m * r.vol m else 0) = z * ∑ m, f m * r.vol m := by
  let g x := (if x ∈ s then (1:ℝ) else 0) - z
  have hg : ∑ x, g x * (r.col i).len x = 0 := by
    simp only [g, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      hz, ← Finset.mul_sum, Partition.sum_len, sub_self]
  have := r.sum_modulate i f hind g hg
  simp only [g, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib] at this
  rw [Finset.mul_sum]
  exact sub_eq_zero.mp this

variable (j : r.J)

/-- Raw simplex "slack" before axis i consumes its share. -/
def room (i) (m : r.Rest i) : ℝ :=
  1 - ∑ a, (r.age a.val).hi (m a).age / r.H j a.val

lemma raw_fill (i m c) :
    r.raw j (r.fill i m c) = max (r.room j i m - (r.age i).hi c.age / r.H j i) 0 := by
  unfold raw room
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, fill_self, add_comm, ← sub_sub]
  congr 3
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [r.fill_ne _ _ _ a.property]

lemma raw_nonneg (m) : 0 ≤ r.raw j m := le_max_right _ _

lemma score_nonneg (bin g m) : 0 ≤ r.score j bin g m := by
  unfold score
  split
  · exact r.raw_nonneg ..
  · exact le_rfl

lemma score_le_raw (bin g m) : r.score j bin g m ≤ r.raw j m := by
  unfold score
  split
  · exact le_rfl
  · exact r.raw_nonneg ..

end OAI.NumberTheory.BSD.C04.G.Round
