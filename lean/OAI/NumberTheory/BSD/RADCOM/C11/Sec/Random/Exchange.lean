module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Mean
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Exchange bound

Suppose a rising chain of random cuts `X i` has the bounded change
property: erasing an argument enlarges the cut but no more than a single
step. Suppose also lengths are bounded. Translate or shear the tuple.
Then on a window of 2m steps the translated cuts are close to the
originals in expectation, controlled by the expected rise over the
window times `(1 + card ι / m²)`.

Instead of comparing independent copies we do the exchange calculation
directly along the translation or shear, moving one argument at a time.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Rand
open C11EC OAI.NumberTheory.RankCircuits Mean Filter Sheet OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type}

/-- Set argument to zero. -/
def blank (b : Ω ι) (a : ι) : Ω ι := by classical exact Function.update b a 0

lemma blank_spec (b : Ω ι) (a) :
    blank b a a = 0 ∧ ∀ j ≠ a, blank b a j = b j := by
  classical
  exact ⟨Function.update_self .., fun _ h ↦ Function.update_of_ne h ..⟩

lemma blank_eq {a} {b c : Ω ι} (h : ∀ j ≠ a, b j = c j) :
    blank b a = blank c a := by
  funext j
  by_cases e : j = a
  · rw [e, (blank_spec ..).1, (blank_spec ..).1]
  · rw [(blank_spec ..).2 j e, (blank_spec ..).2 j e, h j e]

inductive Pivot (ι : Type)
| fixed (z : Γ)
| sample (a : ι)

namespace Pivot

variable (p : Pivot ι)

def site (b : Ω ι) : Γ :=
  match p with
  | fixed z => z
  | sample a => b a

open Classical in
def slide (s : Finset ι) (b : Ω ι) : Ω ι := fun i ↦
  if i ∈ s ∧ p ≠ sample i then b i - p.site b else b i

lemma slide_empty (b) : p.slide ∅ b = b := by funext i; simp [slide]

lemma site_slide (s b) : p.site (p.slide s b) = p.site b := by
  cases p <;> simp [site, slide]

lemma slide_insert [DecidableEq ι] {a} {s} (ha : a ∉ s) (b) :
    p.slide s (p.slide {a} b) = p.slide (insert a s) b := by
  classical
  funext j
  rw [slide, site_slide]
  unfold slide
  by_cases h : j = a
  · simp [h, ha]
  · simp [h]

variable [Fintype ι]

lemma avg_slide (f : Ω ι → ℝ) (s) : 𝖤 (fun b ↦ f (p.slide s b)) = 𝖤 f := by
  apply avg_invariant
  · intro b c e
    have z := congrArg p.site e
    rw [site_slide, site_slide] at z
    funext i
    have h := congrFun e i
    unfold slide at h
    rw [z] at h
    split at h
    · exact sub_left_inj.mp h
    · exact h
  · have h : ∀ᶠ n : ℕ in atTop, ∀ b : Ω ι,
        (∀ i, b i ∈ Γ.grid n.factorial) → p.site b ∈ Γ.grid n.factorial := by
      cases p with
      | fixed z => exact (eventually_grid z).mono fun _ hz _ _ ↦ hz
      | sample a => exact Eventually.of_forall fun _ _ hb ↦ hb a
    refine h.mono fun _ hz b hb i ↦ ?_
    unfold slide
    split
    · exact (Γ.grid _).sub_mem (hb i) (hz b hb)
    · exact hb i

lemma avg_blank [DecidableEq ι] (f : Ω ι → Ω ι → ℝ) {a} {s} (ha : a ∉ s) :
    𝖤 (fun b ↦ f (blank b a) (p.slide (insert a s) b)) =
      𝖤 (fun b ↦ f (blank b a) (p.slide s b)) := by
  refine Eq.trans ?_ (p.avg_slide _ {a})
  congr 1
  funext b
  rw [p.slide_insert ha, blank_eq (b := p.slide {a} b) (c := b)
    (fun _ h ↦ by simp [slide, h])]

end Pivot

variable {C : Sheet} [C.Length]

lemma bdd_len {X : ι → C.Cut} {U} (h : ∀ i, X i ≤ U) : Bounded (fun i ↦ len (X i)) :=
  ⟨len U, fun i ↦ by rw [abs_of_nonneg (Cut.len_nonneg _)]; exact len_mono (h i)⟩

lemma bdd_gap {X : ι → C.Cut} {U} (h : ∀ i, X i ≤ U) {Y : ι → C.Cut} :
    Bounded (fun i ↦ gap (X i) (Y i)) :=
  ⟨len U, fun i ↦ by
    rw [abs_of_nonneg (gap_nonneg ..), gap_eq]
    exact (sub_le_self _ (Cut.len_nonneg _)).trans (len_mono (h i))⟩

variable [Fintype ι]

structure Exchange (X : ℕ → Ω ι → C.Cut) (U : C.Cut) : Prop where
  le i b : X i b ≤ U
  mono : Monotone X
  erase i b a : X i b ≤ X i (blank b a)
  restore i b a : X i (blank b a) ≤ X (i+1) b

private lemma diff {A Z : C.Cut} (h : A ≤ Z) (B) :
    gap Z B - gap A B = gap Z (A ⊔ B) := by
  rw [gap_eq_sup, gap_eq_sup, gap_eq_sup, ← sup_assoc Z A, sup_eq_left.mpr h]
  ring

namespace Exchange
variable {X : ℕ → Ω ι → C.Cut} {U : C.Cut}
  (h : Exchange X U) (p : Pivot ι) (m : ℕ)

include h

open Finset

private lemma row (i : ℕ) (s : Finset ι) (hi : i ≤ m) :
    ∑ j ∈ range m, 𝖤 (fun b ↦ gap (X i b) (X (m+j) (p.slide s b))) ≤
      s.card * (𝖤 (fun b ↦ len (X (i+1) b)) - 𝖤 (fun b ↦ len (X i b))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e (b) (j : ℕ) := gap_of_le (h.mono (hi.trans (Nat.le_add_right _ j)) b)
    simp [Pivot.slide_empty, e]
  | @insert a s ha ih =>
    let D j := 𝖤 (fun b ↦ gap (X i (blank b a)) (X i b ⊔ X (m+j) (p.slide s b)))
    calc
      _ ≤ ∑ j ∈ range m,
          (𝖤 (fun b ↦ gap (X i b) (X (m+j) (p.slide s b))) + (D j - D (j+1))) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [← add_sub_assoc, le_sub_iff_add_le]
        have eq (t) :
            𝖤 (fun b ↦ gap (X i b) (X (m+j) (p.slide t b))) +
              𝖤 (fun b ↦ gap (X i (blank b a)) (X i b ⊔ X (m+j) (p.slide t b))) =
              𝖤 (fun b ↦ gap (X i (blank b a)) (X (m+j) (p.slide t b))) := by
          simp only [← diff (h.erase i _ a), law.sub, add_sub_cancel]
        unfold D
        rw [eq s, ← p.avg_blank (fun b c ↦ gap (X i b) (X (m+j) c)) ha, ← eq]
        refine add_le_add le_rfl (law.mono (bdd_gap (fun _ ↦ h.le _ _))
          (bdd_gap (fun _ ↦ h.le _ _)) fun b ↦ gap_anti_right _ (sup_le_sup le_rfl ?_))
        refine (h.erase _ _ a).trans ?_
        rw [blank_eq (c := p.slide s b) (fun _ hne ↦ by simp [Pivot.slide, hne])]
        exact h.restore _ _ _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_range_sub', card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul]
        refine add_le_add ih ?_
        have hm : 0 ≤ D m := law.ge_const (bdd_gap (fun _ ↦ h.le _ _)) fun _ ↦ gap_nonneg ..
        refine (sub_le_self _ hm).trans ?_
        rw [← law.sub]
        refine law.mono (bdd_gap (fun _ ↦ h.le _ _))
          ((bdd_len (h.le _)).sub (bdd_len (h.le _))) fun b ↦ ?_
        rw [← gap_of_ge (h.mono (Nat.le_succ i) b)]
        exact gap_mono (h.restore i b a) le_sup_left

private lemma rows :
    (m : ℝ)^2 * 𝖤 (fun b ↦ gap (X 0 b) (X (m+m) (p.slide univ b))) ≤
      Fintype.card ι * (𝖤 (fun b ↦ len (X (m+m) b)) - 𝖤 (fun b ↦ len (X 0 b))) := by
  calc
    _ = ∑ _ ∈ range m, ∑ _ ∈ range m, 𝖤 (fun b ↦ gap (X 0 b) (X (m+m) (p.slide univ b))) :=
      by simp [sq, mul_assoc]
    _ ≤ ∑ i ∈ range m, (#(univ : Finset ι) : ℝ) *
        (𝖤 (fun b ↦ len (X (i+1) b)) - 𝖤 (fun b ↦ len (X i b))) :=
      sum_le_sum fun i hi ↦ le_trans (sum_le_sum fun j hj ↦
        law.mono (bdd_gap (h.le _)) (bdd_gap (h.le i)) fun _ ↦
          gap_mono (h.mono (Nat.zero_le i) _) (h.mono (Nat.add_le_add_left (mem_range.mp hj).le m) _))
        (h.row p m i univ (mem_range.mp hi).le)
    _ ≤ _ := by
      rw [card_univ, ← mul_sum, sum_range_sub (f := fun i ↦ 𝖤 (fun b ↦ len (X i b)))]
      refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (Nat.cast_nonneg _)
      exact law.mono (bdd_len (h.le _)) (bdd_len (h.le _)) fun _ ↦
        len_mono (h.mono (Nat.le_add_right ..) _)

theorem estimate (hm : 0 < m) :
    let err := (1 + Fintype.card ι / (m : ℝ)^2) *
      (𝖤 (fun b ↦ len (X (m+m) b)) - 𝖤 (fun b ↦ len (X 0 b)))
    𝖤 (fun b ↦ gap (X (m+m) (p.slide univ b)) (X 0 b)) ≤ err ∧
    𝖤 (fun b ↦ gap (X 0 b) (X 0 (p.slide univ b))) ≤ err := by
  intro err
  have eq i : 𝖤 (fun b ↦ gap (X i (p.slide univ b)) (X 0 b)) -
      𝖤 (fun b ↦ gap (X 0 b) (X i (p.slide univ b))) =
        𝖤 (fun b ↦ len (X i b)) - 𝖤 (fun b ↦ len (X 0 b)) := by
    rw [← law.sub]
    simp only [gap_sub_rev, law.sub, p.avg_slide (fun b ↦ len (X i b))]
  have top : 𝖤 (fun b ↦ gap (X (m+m) (p.slide univ b)) (X 0 b)) ≤ err := by
    rw [sub_eq_iff_eq_add.mp (eq (m+m))]
    unfold err
    rw [add_mul, one_mul, add_le_add_iff_left, div_mul_eq_mul_div,
      le_div_iff₀' (by positivity : 0 < (m : ℝ)^2)]
    exact h.rows p m
  refine ⟨top, le_trans ?_ top⟩
  rw [← sub_eq_zero.mp ((eq 0).trans (sub_self _))]
  exact law.mono (bdd_gap (fun _ ↦ h.le _ _)) (bdd_gap (fun _ ↦ h.le _ _))
    fun _ ↦ gap_mono_left (h.mono (Nat.zero_le _) _) _

end Exchange
end OAI.NumberTheory.BSD.RADCOM.C11.Rand
