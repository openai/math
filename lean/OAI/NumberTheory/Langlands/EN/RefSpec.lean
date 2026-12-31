module

public import OAI.NumberTheory.Langlands.EN.CostDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max

/-!
# Reference list weights

Constructions and a lemma (`Valid.sum_le`) reducing weighted sums over
a list to one full-weight contribution per place. This can take the place
of averaging over reference choices: take one maximizing each local
deficit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN.RefSpec

variable {V : Type} {wt : V → ℝ} {S : RefSpec V}

@[simp]
lemma mem_fiber {p : RefSite V} {i : S.ι} : i ∈ S.fiber p ↔ S.site i = p := by
  classical
  simp [fiber]

lemma Valid.wt_nonneg (h : S.Valid wt) (v : V) : 0 ≤ wt v :=
  le_trans (Finset.sum_nonneg fun i _ => h.nonneg i) (h.le v)

section Constructors

/-- One reference per local place in `s`, full weight. -/
def base (wt : V → ℝ) (s : Finset V) : RefSpec V where
  ι := s
  site i := .loc i
  w i := wt i

lemma valid_base (h : ∀ v, 0 ≤ wt v) (s : Finset V) : (base wt s).Valid wt := by
  classical
  refine ⟨fun i => h _, fun v => ?_⟩
  by_cases hv : v ∈ s
  · have he : (base wt s).fiber (.loc v) = {⟨v,hv⟩} := by
      ext i
      erw [mem_fiber, Finset.mem_singleton]
      exact ⟨fun h => Subtype.ext (RefSite.loc.inj h), by rintro rfl; rfl⟩
    erw [he, Finset.sum_singleton]
    exact le_rfl
  · have he : (base wt s).fiber (.loc v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨w,hw⟩ hi
      have h' : w = v := RefSite.loc.inj (mem_fiber.mp hi)
      exact hv (h' ▸ hw)
    rw [he, Finset.sum_empty]
    exact h _

/-- Generic references only. -/
def generic (V : Type) {ι : Type} [Fintype ι] (w : ι → ℝ) : RefSpec V where
  ι := ι
  site _ := .gen
  w := w

lemma valid_generic (h : ∀ v, 0 ≤ wt v) {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (generic V w).Valid wt := by
  refine ⟨hw, fun v => ?_⟩
  have he : (generic V w).fiber (.loc v) = ∅ := by
    exact Finset.eq_empty_iff_forall_notMem.mpr fun _ hi => by cases mem_fiber.mp hi
  rw [he, Finset.sum_empty]
  exact h _

/-- Single generic reference, weight one. -/
def oneGen (V : Type) : RefSpec V := generic V (fun _ : Unit => 1)

lemma valid_oneGen (h : ∀ v, 0 ≤ wt v) : (oneGen V).Valid wt :=
  valid_generic h fun _ => zero_le_one

/-- Concatenation of lists. -/
def append (S T : RefSpec V) : RefSpec V where
  ι := S.ι ⊕ T.ι
  site := Sum.elim S.site T.site
  w := Sum.elim S.w T.w

lemma sum_append (S T : RefSpec V) (f : (S.append T).ι → ℝ) :
    ∑ i, f i = ∑ i, f (Sum.inl i) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type f

lemma Valid.append {wt₁ wt₂ : V → ℝ} {T : RefSpec V}
    (h : S.Valid wt₁) (k : T.Valid wt₂) (hwt : ∀ v, wt₁ v + wt₂ v ≤ wt v) :
    (S.append T).Valid wt := by
  classical
  refine ⟨?_, fun v => le_trans ?_ (hwt v)⟩
  · rintro (i|i)
    · exact h.nonneg _
    · exact k.nonneg _
  convert add_le_add (h.le v) (k.le v) using 1
  simp only [fiber, Finset.sum_filter]
  rw [sum_append]
  rfl

lemma Valid.append_generic {ι : Type} [Fintype ι] {w : ι → ℝ}
    (h : S.Valid wt) (hw : ∀ i, 0 ≤ w i) : (S.append (generic V w)).Valid wt :=
  h.append (valid_generic (wt := fun _ => 0) (fun _ => le_rfl) hw) (fun _ => (add_zero _).le)

end Constructors

/-- Places used by a list. -/
def places (S : RefSpec V) : Finset V :=
  ((Set.finite_range S.site).preimage (f := RefSite.loc)
    (fun _ _ _ _ => RefSite.loc.inj)).toFinset

lemma mem_places {v : V} : v ∈ S.places ↔ ∃ i, S.site i = .loc v :=
  Set.Finite.mem_toFinset _

lemma sum_fiber (S : RefSpec V) (f : S.ι → ℝ) :
    ∑ i, f i = ∑ i ∈ S.fiber .gen, f i +
      ∑ v ∈ S.places, ∑ i ∈ S.fiber (.loc v), f i := by
  classical
  have h (i : S.ι) (_ : i ∈ Finset.univ) :
      S.site i ∈ insert .gen (S.places.image RefSite.loc) := by
    cases he : S.site i with
    | gen => exact Finset.mem_insert_self ..
    | loc v =>
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_places.mpr ⟨i, he⟩))
  rw [← Finset.sum_fiberwise_of_maps_to h f, Finset.sum_insert (by simp),
    Finset.sum_image (by intro _ _ _ _; exact RefSite.loc.inj)]
  rfl

lemma Valid.sum_le {Y : RefSite V → Type*} [∀ v, Nonempty (Y (.loc v))]
    (h : S.Valid wt) (z : ∀ i, Y (S.site i)) (f : ∀ p, Y p → ℝ)
    (hgen : ∀ y, f .gen y ≤ 0) :
    ∃ s : Finset V, ∃ y : ∀ v, Y (.loc v),
      ∑ i, S.w i * f _ (z i) ≤ ∑ v ∈ s, wt v * f _ (y v) := by
  classical
  have hv (p : RefSite V) {i : S.ι} (hi : i ∈ S.fiber p) :
      ∃ y, f p y = f _ (z i) := by
    rw [← mem_fiber.mp hi]; exact ⟨_,rfl⟩
  have hloc (v : V) : ∃ y, ∀ i ∈ S.fiber (.loc v), f _ (z i) ≤ f (.loc v) y := by
    by_cases hn : (S.fiber (.loc v)).Nonempty
    · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ (fun i => f _ (z i)) hn
      obtain ⟨y,he⟩ := hv _ hi
      exact ⟨y, he.symm ▸ hmax⟩
    · exact ⟨Classical.ofNonempty, fun i hi => (hn ⟨i,hi⟩).elim⟩
  choose y hy using hloc
  refine ⟨S.places.filter (fun v => 0 ≤ f _ (y v)), y, ?_⟩
  rw [sum_fiber S, Finset.sum_filter]
  refine (add_le_add ?_ ?_).trans_eq (zero_add _)
  · apply Finset.sum_nonpos
    intro i hi
    obtain ⟨y,he⟩ := hv _ hi
    exact mul_nonpos_of_nonneg_of_nonpos (h.nonneg i) (he ▸ hgen y)
  · apply Finset.sum_le_sum
    intro v _
    apply le_trans (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hy v i hi) (h.nonneg i))
    rw [← Finset.sum_mul]
    split_ifs with h0
    · exact mul_le_mul_of_nonneg_right (h.le v) h0
    · exact mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun i _ => h.nonneg i)
        (le_of_not_ge h0)

end OAI.NumberTheory.Langlands.EN.RefSpec
