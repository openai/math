module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open scoped Pointwise
namespace OAI.Combinatorics.Langlands
variable {α β γ : Type*}

/-- Natural logarithm of the size of a set; zero for the empty set (or infinite sets). -/
def logSize (s : Set α) : ℝ := Real.log s.ncard


theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast h)

theorem log_nat_mono {m n : ℕ} (h : m ≤ n) : Real.log m ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simpa [hm] using log_nat_nonneg n
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem log_nat_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Real.log (↑(m * n)) = Real.log m + Real.log n := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem log_nat_mul_le (m n : ℕ) : Real.log (↑(m * n)) ≤ Real.log m + Real.log n := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · simpa [hm] using log_nat_nonneg n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simpa [hn] using log_nat_nonneg m
  exact (log_nat_mul hm hn).le

@[simp] theorem logSize_empty : logSize (∅ : Set α) = 0 := by simp [logSize]
@[simp] theorem logSize_singleton (x : α) : logSize {x} = 0 := by simp [logSize]
theorem logSize_univ : logSize (Set.univ : Set α) = Real.log (Nat.card α) := by
  rw [logSize, Set.ncard_univ]

theorem logSize_nonneg (s : Set α) : 0 ≤ logSize s := log_nat_nonneg _

theorem logSize_mono {s t : Set α} (h : s ⊆ t) (ht : t.Finite := by toFinite_tac) :
    logSize s ≤ logSize t :=
  log_nat_mono (Set.ncard_le_ncard h ht)

theorem logSize_image_le (f : α → β) (s : Set α) (hs : s.Finite := by toFinite_tac) :
    logSize (f '' s) ≤ logSize s :=
  log_nat_mono (Set.ncard_image_le hs)

theorem logSize_range_le [Finite α] (f : α → β) :
    logSize (Set.range f) ≤ Real.log (Nat.card α) := by
  simpa [logSize_univ] using logSize_image_le f Set.univ

theorem logSize_image {s : Set α} {f : α → β} (h : Set.InjOn f s) :
    logSize (f '' s) = logSize s := by rw [logSize, h.ncard_image]; rfl

theorem logSize_le_of_injOn {s : Set α} {t : Set β} (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) (inj : Set.InjOn f s) (ht : t.Finite := by toFinite_tac) :
    logSize s ≤ logSize t :=
  log_nat_mono (Set.ncard_le_ncard_of_injOn f hf inj ht)

theorem logSize_prod_le (s : Set α) (t : Set β) :
    logSize (s ×ˢ t) ≤ logSize s + logSize t := by
  rw [logSize, Set.ncard_prod]; exact log_nat_mul_le ..

theorem logSize_prod {s : Set α} {t : Set β} (hs : s.Nonempty) (ht : t.Nonempty)
    (hs' : s.Finite := by toFinite_tac) (ht' : t.Finite := by toFinite_tac) :
    logSize (s ×ˢ t) = logSize s + logSize t := by
  rw [logSize, Set.ncard_prod]
  exact log_nat_mul ((Set.ncard_pos hs').mpr hs) ((Set.ncard_pos ht').mpr ht)

theorem logSize_image2_le (f : α → β → γ) (s : Set α) (t : Set β)
    (hs : s.Finite := by toFinite_tac) (ht : t.Finite := by toFinite_tac) :
    logSize (Set.image2 f s t) ≤ logSize s + logSize t := by
  rw [← Set.image_prod]
  exact (logSize_image_le _ _ (hs.prod ht)).trans (logSize_prod_le ..)

theorem logSize_add_le [Add α] (s t : Set α)
    (hs : s.Finite := by toFinite_tac) (ht : t.Finite := by toFinite_tac) :
    logSize (s + t) ≤ logSize s + logSize t :=
  logSize_image2_le (·+·) _ _ hs ht

theorem logSize_sub_le [Sub α] (s t : Set α)
    (hs : s.Finite := by toFinite_tac) (ht : t.Finite := by toFinite_tac) :
    logSize (s - t) ≤ logSize s + logSize t :=
  logSize_image2_le (·-·) _ _ hs ht

@[simp] theorem logSize_singleton_add [AddGroup α] (x : α) (s : Set α) :
    logSize ({x} + s) = logSize s := by
  rw [Set.singleton_add]; exact logSize_image (add_right_injective x).injOn

@[simp] theorem logSize_add_singleton [AddGroup α] (s : Set α) (x : α) :
    logSize (s + {x}) = logSize s := by
  rw [Set.add_singleton]; exact logSize_image (add_left_injective x).injOn

@[simp] theorem logSize_neg [AddGroup α] (s : Set α) : logSize (-s) = logSize s := by
  rw [← Set.image_neg_eq_neg]
  exact logSize_image neg_injective.injOn

theorem logSize_union_le (s t : Set α) :
    logSize (s ∪ t) ≤ Real.log 2 + max (logSize s) (logSize t) := by
  have h : (s ∪ t).ncard ≤ 2 * max s.ncard t.ncard :=
    (Set.ncard_union_le s t).trans (by omega)
  refine (log_nat_mono h).trans ((log_nat_mul_le ..).trans ?_)
  rw [(show Monotone (fun n : ℕ => Real.log n) from fun _ _ h => log_nat_mono h).map_max]
  simp only [logSize, Nat.cast_ofNat, le_refl]

theorem iUnion_ncard_le [Fintype α] (f : α → Set β) (hf : ∀ i, (f i).Finite) :
    (⋃ i, f i).ncard ≤ ∑ i, (f i).ncard := by
  have (i : α) : Finite (f i) := (hf i).to_subtype
  let g : (Σ i, f i) → (⋃ i, f i : Set β) :=
    fun x => ⟨x.2, Set.mem_iUnion.mpr ⟨_, x.2.2⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨x,hx⟩
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i,x,h⟩, rfl⟩
  simpa only [Nat.card_sigma, Nat.card_coe_set_eq] using Nat.card_le_card_of_surjective g hg

theorem logSize_iUnion_le [Finite α] [Nonempty α] (f : α → Set β) (c : ℝ)
    (h : ∀ i, logSize (f i) ≤ c)
    (hf : ∀ i, (f i).Finite := by intros; toFinite_tac) :
    logSize (⋃ i, f i) ≤ Real.log (Nat.card α) + c := by
  let := Fintype.ofFinite α
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => (f j).ncard)
  have h' : (⋃ j, f j).ncard ≤ Nat.card α * (f i).ncard := calc
    _ ≤ _ := iUnion_ncard_le f hf
    _ ≤ ∑ _j : α, (f i).ncard := Finset.sum_le_sum (fun j _ => hi j)
    _ = _ := by simp [Nat.card_eq_fintype_card]
  exact (log_nat_mono h').trans ((log_nat_mul_le ..).trans (by gcongr; exact h i))

theorem logSize_biUnion_le {s : Set α} (hs : s.Nonempty) (f : α → Set β) (c : ℝ)
    (h : ∀ i ∈ s, logSize (f i) ≤ c) (hs' : s.Finite := by toFinite_tac)
    (hf : ∀ i ∈ s, (f i).Finite := by intros; toFinite_tac) :
    logSize (⋃ i ∈ s, f i) ≤ logSize s + c := by
  have := hs'.to_subtype
  have := hs.to_subtype
  have h' := logSize_iUnion_le (fun i : s => f i) c (fun i => h i.1 i.2) (fun i => hf i.1 i.2)
  rw [Set.iUnion_subtype, Nat.card_coe_set_eq] at h'
  exact h'

theorem log_card_prod [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    Real.log (Nat.card (α × β)) = Real.log (Nat.card α) + Real.log (Nat.card β) := by
  rw [Nat.card_prod, log_nat_mul Nat.card_pos Nat.card_pos]

theorem log_card_pi [Fintype α] (β : α → Type*)
    [∀ i, Finite (β i)] [∀ i, Nonempty (β i)] :
    Real.log (Nat.card (∀ i, β i)) = ∑ i, Real.log (Nat.card (β i)) := by
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod]
  exact fun _ _ => by exact_mod_cast Nat.card_pos.ne'

theorem logSize_pi [Fintype α] {β : α → Type*} (s : ∀ i, Set (β i))
    (h : ∀ i, (s i).Nonempty) (hf : ∀ i, (s i).Finite := by intros; toFinite_tac) :
    logSize (Set.univ.pi s) = ∑ i, logSize (s i) := by
  have := fun i => (h i).to_subtype
  have := fun i => (hf i).to_subtype
  simp only [logSize, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), log_card_pi]

theorem logSize_sum_le [AddCommMonoid β] [Finite β] (s : Finset α) (f : α → Set β) :
    logSize (∑ i ∈ s, f i) ≤ ∑ i ∈ s, logSize (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (0 : Set β) = {0} from rfl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (logSize_add_le ..).trans (add_le_add le_rfl ih)

end OAI.Combinatorics.Langlands
