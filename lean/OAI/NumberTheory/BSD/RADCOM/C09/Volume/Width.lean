module

public import Mathlib.Algebra.Order.Pi
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Budget

/-!
# Estimating a function of widths coordinate by coordinate
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

variable {ι : Type}

/-- Vanishing and secant bounds in effective widths. -/
structure WidthFn (f : (ι → ℝ) → ℝ) : Prop where
  vanish {k : ι → ℝ} {i : ι} (h : k i ≤ 0) : f k = 0
  secant (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    f (k + atOne i s) - f k ∈ Set.Icc 0 (s * budget (verase k i))

lemma atOne_nonneg (i : ι) {x : ℝ} (h : 0 ≤ x) : 0 ≤ atOne i x := by
  intro j
  by_cases h' : j = i <;> simp [h', h]

lemma atOne_mono (i : ι) : Monotone (atOne i (α := ℝ)) := by
  intro x y h j
  by_cases h' : j = i <;> simp [h', h]

@[simp] lemma atOne_neg (i : ι) (x : ℝ) : atOne i (-x) = -atOne i x := by
  funext j; by_cases h : j = i <;> simp [h]

lemma atOne_sub (i : ι) (x y : ℝ) : atOne i (x-y) = atOne i x - atOne i y := by
  rw [sub_eq_add_neg, atOne_add, atOne_neg, sub_eq_add_neg]

@[fun_prop] lemma continuous_atOne (i : ι) : Continuous (atOne i (α := ℝ)) := by
  refine continuous_pi fun j => ?_
  by_cases h : j = i
  · simpa [h] using (continuous_id' (X := ℝ))
  · simp [h, continuous_const]

lemma sum_atOne {M : Type} [AddCommMonoid M] [Fintype ι] (k : ι → M) :
    (∑ i, atOne i (k i)) = k := by funext; simp [atOne]

lemma vaug_mono {k l : ι → ℝ} (h : k ≤ l) {s t : ℝ} (h' : s ≤ t) :
    vaug k s ≤ vaug l t := by rintro (i|u); exact h i; exact h'

lemma continuous_vaug : Continuous (fun p : (ι → ℝ) × ℝ => vaug p.1 p.2) := by
  apply continuous_pi
  rintro (i|u) <;> simp only [vaug_inl, vaug_inr] <;> fun_prop

@[fun_prop] lemma continuous_vaug' {α : Type*} [TopologicalSpace α] {k : α → ι → ℝ} {s : α → ℝ}
    (h : Continuous k) (hs : Continuous s) :
    Continuous (fun x => vaug (k x) (s x)) := continuous_vaug.comp (h.prodMk hs)

@[fun_prop] lemma continuous_verase (i : ι) :
    Continuous (fun k : ι → ℝ => verase k i) :=
  continuous_pi fun j => continuous_apply j.val

namespace WidthFn

variable {f : (ι → ℝ) → ℝ}

lemma secant_abs (hf : WidthFn f) (k : ι → ℝ) (i : ι) (s t : ℝ) :
    |f (k + atOne i s) - f (k + atOne i t)| ≤ |s-t| * budget (verase k i) := by
  wlog h : t ≤ s generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s]
    exact this t s (le_of_not_ge h)
  have h' := sub_nonneg.mpr h
  have g := hf.secant (k + atOne i t) i h'
  rw [add_assoc, ← atOne_add, add_sub_cancel, verase_add, verase_atOne, add_zero] at g
  rw [abs_of_nonneg g.1, abs_of_nonneg h']
  exact g.2

lemma box [Fintype ι] (hf : WidthFn f) {k l u : ι → ℝ} (h : k ≤ l) (hu : l ≤ u) :
    f l - f k ∈ Set.Icc 0 ((∑ i, (l i - k i)) * (budget u * Real.exp 1)) := by
  let d := l - k
  have hd : 0 ≤ d := sub_nonneg.mpr h
  by_cases hu' : ∀ i, 0 ≤ u i
  case neg =>
    push Not at hu'
    obtain ⟨i, hi⟩ := hu'
    rw [hf.vanish ((hu i).trans hi.le), hf.vanish (((h.trans hu) i).trans hi.le), sub_zero]
    exact ⟨le_rfl, mul_nonneg (Finset.sum_nonneg fun i _ => hd i)
      (mul_nonneg (budget_nonneg _) (Real.exp_pos _).le)⟩
  let w (s : Finset ι) := k + ∑ i ∈ s, atOne i (d i)
  have last : w Finset.univ = l := by unfold w d; rw [sum_atOne, add_sub_cancel]

  have step (s : Finset ι) : f (w s) - f k ∈
      Set.Icc 0 ((∑ i ∈ s, d i) * (budget u * Real.exp 1)) := by
    induction s using Finset.induction with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hs : w s ≤ u := by
        refine LE.le.trans ?_ hu
        rw [← last]
        exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => atOne_nonneg _ (hd j))) k
      have hsec := hf.secant (w s) i (hd i)
      have wi : w (insert i s) = w s + atOne i (d i) := by
        unfold w; rw [Finset.sum_insert hi]; abel
      rw [wi, Finset.sum_insert hi, add_mul, ← sub_add_sub_cancel _ (f (w s)) (f k)]
      refine ⟨add_nonneg hsec.1 ih.1, add_le_add (hsec.2.trans ?_) ih.2⟩
      exact mul_le_mul_of_nonneg_left
        ((budget_mono (show verase (w s) i ≤ verase u i from fun j => hs j)).trans
          (budget_verase_le (hu' i))) (hd i)
  have z := step Finset.univ
  rw [last] at z
  exact z

lemma mono [Finite ι] (hf : WidthFn f) : Monotone f := by
  let := Fintype.ofFinite ι
  intro _ _ h
  exact sub_nonneg.mp (hf.box h le_rfl).1

lemma sub_le [Fintype ι] (hf : WidthFn f) {k l u : ι → ℝ} (hk : k ≤ u) (hl : l ≤ u) :
    |f k - f l| ≤ (∑ i, |k i - l i|) * budget u * Real.exp 1 := by
  rw [mul_assoc]
  have h : k ⊔ l ≤ u := sup_le hk hl
  refine (abs_sub_le _ (f (k ⊔ l)) _).trans ?_
  have z := hf.box le_sup_left h
  have z' := hf.box le_sup_right h
  rw [abs_sub_comm, abs_of_nonneg z.1, abs_of_nonneg z'.1]
  refine (add_le_add z.2 z'.2).trans (le_of_eq ?_)
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change max (k i) (l i) - k i + (max (k i) (l i) - l i) = |k i - l i|
  rcases le_total (k i) (l i) with hi|hi
  · rw [max_eq_right hi, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi), sub_self, add_zero]
  · rw [max_eq_left hi, abs_of_nonneg (sub_nonneg.mpr hi), sub_self, zero_add]

lemma sub_tendsto [Finite ι] {α : Type*} {L : Filter α} {F : α → (ι → ℝ) → ℝ}
    (hf : ∀ n, WidthFn (F n)) {k l : α → ι → ℝ} {u : ι → ℝ}
    (hk : Tendsto k L (𝓝 u)) (hl : Tendsto l L (𝓝 u)) :
    Tendsto (fun n => F n (k n) - F n (l n)) L (𝓝 0) := by
  let := Fintype.ofFinite ι
  have hsum := tendsto_finsetSum (Finset.univ (α := ι)) fun i _ =>
    ((tendsto_pi_nhds.mp hk i).sub (tendsto_pi_nhds.mp hl i)).abs
  have hsup : Tendsto (fun n => k n ⊔ l n) L (𝓝 (u ⊔ u)) := by
    exact tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hk i).max (tendsto_pi_nhds.mp hl i)
  have hx := (hsum.mul (continuous_budget.continuousAt.tendsto.comp hsup)).mul_const (Real.exp 1)
  simp only [sub_self, abs_zero, Finset.sum_const_zero, zero_mul, Function.comp_def] at hx
  apply squeeze_zero_norm (fun n => ?_) hx
  rw [Real.norm_eq_abs]
  exact (hf n).sub_le le_sup_left le_sup_right

lemma continuous [Finite ι] (hf : WidthFn f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  exact sub_tendsto (fun _ => hf) tendsto_id tendsto_const_nhds

end WidthFn

/-! ### Deleting one vertex -/

variable {κ M α : Type} [AddCommMonoid M] [StarAddMonoid M]

/-- Reassemble a vertex after deletion, by appending. -/
def eraseEquiv (x : ι) : {j // j ≠ x} ⊕ Unit ≃ ι where
  toFun := vaug Subtype.val x
  invFun j := if h : j = x then .inr () else .inl ⟨j,h⟩
  left_inv := by rintro (i|u); simp [i.2]; simp
  right_inv := by intro j; by_cases h : j = x <;> simp [h]

@[simp] lemma eraseEquiv_inl (x : ι) (j : {j // j ≠ x}) :
    eraseEquiv x (.inl j) = j := rfl
@[simp] lemma eraseEquiv_inr (x : ι) (u : Unit) :
    eraseEquiv x (.inr u) = x := rfl

lemma comp_eraseEquiv (k : ι → α) (x : ι) :
    k ∘ eraseEquiv x = vaug (verase k x) (k x) := by funext i; cases i <;> rfl

lemma Edges.submatrix_eraseEquiv (E : Edges ι M) (x : ι) :
    E.submatrix (eraseEquiv x) = (E.erase x).aug (fun j => E j x) := by
  apply ext; rintro (_|_) (_|_) <;> simp [flip]

/-- Delete appended probe. -/
def eraseProbe (ι : Type) : ι ≃ {j : ι ⊕ Unit // j ≠ .inr ()} :=
  Equiv.ofBijective (fun i => ⟨.inl i, by simp⟩) (by
    refine ⟨?_, ?_⟩
    · intro i j; simp
    · rintro ⟨i|u,h⟩; exact ⟨i,rfl⟩; exact False.elim (h rfl))

@[simp] lemma eraseProbe_val (i : ι) : (eraseProbe ι i).val = .inl i := rfl

@[simp] lemma comp_eraseProbe (k : ι → α) (x : α) :
    verase (vaug k x) (.inr ()) ∘ eraseProbe ι = k := rfl

@[simp] lemma Edges.submatrix_eraseProbe (E : Edges ι M) (p : ι → M) :
    ((E.aug p).erase (.inr ())).submatrix (eraseProbe ι) = E := rfl

/-- Commute deletion in left summand through an extension. -/
def eraseInl (x : ι) (κ : Type) :
    {i // i ≠ x} ⊕ κ ≃ {j : ι ⊕ κ // j ≠ .inl x} :=
  Equiv.ofBijective
    (Sum.elim (fun i => ⟨.inl i, by simp [i.2]⟩) (fun j => ⟨.inr j, by simp⟩)) (by
      refine ⟨?_, ?_⟩
      · rintro (i|j) (i'|j') <;> simp [Subtype.val_inj]
      · rintro ⟨i|j,h⟩
        · exact ⟨.inl ⟨i, fun hi => h (congrArg _ hi)⟩, rfl⟩
        · exact ⟨.inr j, rfl⟩)

@[simp] lemma eraseInl_inl_val (x : ι) (i : {i // i ≠ x}) :
    (eraseInl x κ (.inl i)).val = .inl i := rfl
@[simp] lemma eraseInl_inr_val (x : ι) (j : κ) :
    (eraseInl x κ (.inr j)).val = .inr j := rfl

@[simp] lemma comp_eraseInl (k : ι → α) (s : α) (x : ι) :
    verase (vaug k s) (.inl x) ∘ eraseInl x Unit = vaug (verase k x) s := by
  funext i; cases i <;> rfl

@[simp] lemma Edges.submatrix_eraseInl (E : Edges ι M) (p : ι → M) (x : ι) :
    ((E.aug p).erase (.inl x)).submatrix (eraseInl x Unit) =
      (E.erase x).aug (verase p x) := by
  apply ext; rintro (_|_) (_|_) <;> rfl

/-! ### Changing one width or edge -/

section
variable {N : Type} [AddMonoid N]

@[simp] lemma vaug_add_atOne_inl (k : ι → N) (t : N) (x : ι) (s : N) :
    vaug k t + atOne (.inl x) s = vaug (k + atOne x s) t := by
  funext i; cases i <;> simp [atOne]

@[simp] lemma vaug_add_atOne_inr (k : ι → N) (t s : N) (u : Unit) :
    vaug k t + atOne (.inr u) s = vaug k (t+s) := by
  funext i; cases i <;> simp [atOne]

end

@[simp] lemma vaug_sub_atOne_inl (k : ι → ℝ) (t : ℝ) (x : ι) (s : ℝ) :
    vaug k t - atOne (.inl x) s = vaug (k - atOne x s) t := by
  simp only [sub_eq_add_neg, ← atOne_neg, vaug_add_atOne_inl]

@[simp] lemma vaug_sub_atOne_inr (k : ι → ℝ) (t s : ℝ) (u : Unit) :
    vaug k t - atOne (.inr u) s = vaug k (t-s) := by
  simp only [sub_eq_add_neg, ← atOne_neg, vaug_add_atOne_inr]

lemma vaug_sub [Sub α] (k l : ι → α) (s t : α) :
    vaug (k-l) (s-t) = vaug k s - vaug l t := by funext i; cases i <;> rfl

@[simp] lemma Edges.aug_add_single (E : Edges ι M) (p : ι → M) (x : ι) (q : M) (u : Unit) :
    E.aug p + single (.inl x) (.inr u) q = E.aug (p + atOne x q) := by
  apply ext; rintro (_|_) (_|_) <;> simp [single_apply, atOne, apply_ite star]

end OAI.NumberTheory.BSD.RADCOM.C09
