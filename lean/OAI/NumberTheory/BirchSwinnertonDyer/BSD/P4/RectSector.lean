module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sector

/-!
# A restricted class of sectors

For complexity bounds we need only a single upper cut on each ordered pair
(two cuts by using both orders). No Boolean blow-up.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

variable {ι : Type*}

inductive RectSector.Wall : Set ℝ → Prop
  | univ : Wall Set.univ
  | Iic (a : ℝ) : Wall (Set.Iic a)
  | Iio (a : ℝ) : Wall (Set.Iio a)

/-- A conjunction of upper bounds (weak/strict) on time differences. -/
def RectSector (I : Finset ι) (s : Set (ι → ℝ)) : Prop :=
  ∃ f : ι → ι → Set ℝ, (∀ i j, RectSector.Wall (f i j)) ∧
    s = {t | ∀ i ∈ I, ∀ j ∈ I, t i - t j ∈ f i j}

namespace RectSector

variable {I J : Finset ι} {s t : Set (ι → ℝ)}

lemma isSector (hs : RectSector I s) : IsSector I s := by
  obtain ⟨f,h,rfl⟩ := hs
  simp_rw [_root_.Set.ofPred_forall]
  refine .biInter fun i hi => .biInter fun j hj => ?_
  generalize he : f i j = u
  cases he ▸ h i j with
  | univ => exact .univ
  | Iic => exact .le hi hj _
  | Iio => exact .lt hi hj _


lemma Wall.inter {s t : Set ℝ} (hs : Wall s) (ht : Wall t) : Wall (s ∩ t) := by
  have mono : ∀ {s : Set ℝ}, Wall s → ∀ ⦃x y⦄, x ≤ y → y ∈ s → x ∈ s := by
    intro s h
    cases h with
    | univ => simp
    | Iic => exact fun _ _ => le_trans
    | Iio => exact fun _ _ => lt_of_le_of_lt
  by_cases k : s ⊆ t
  · rwa [Set.inter_eq_self_of_subset_left k]
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp k
  rw [Set.inter_eq_self_of_subset_right]
  · exact ht
  · intro y hy
    exact mono hs (le_of_not_ge (fun h => hx' (mono ht h hy))) hx

lemma univ : RectSector I Set.univ :=
  ⟨fun _ _ => Set.univ, fun _ _ => .univ, by simp⟩

lemma inter (hs : RectSector I s) (ht : RectSector I t) : RectSector I (s ∩ t) := by
  obtain ⟨f,h,rfl⟩ := hs
  obtain ⟨g,k,rfl⟩ := ht
  exact ⟨fun i j => f i j ∩ g i j, fun _ _ => (h _ _).inter (k _ _), by ext; simp [forall_and]⟩

lemma biInter {α : Type*} {A : Finset α} {f : α → Set (ι → ℝ)}
    (h : ∀ i ∈ A, RectSector I (f i)) : RectSector I (⋂ i ∈ A, f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (univ (I := I))
  | insert i A _ ih =>
    rw [Finset.set_biInter_insert]
    exact inter (h _ (by simp)) (ih fun j hj => h j (by simp [hj]))


variable {i j : ι}

lemma wall (hi : i ∈ I) (hj : j ∈ I) {s} (hs : Wall s) :
    RectSector I {t | t i - t j ∈ s} := by
  classical
  refine ⟨fun a b => if a = i ∧ b = j then s else Set.univ,
    fun _ _ => by dsimp only; split; exact hs; exact .univ, ?_⟩
  ext t
  simp only [_root_.Set.mem_ofPred_eq]
  constructor
  · intro h a _ b _
    split
    · next he => rwa [he.1, he.2]
    · trivial
  · intro h
    simpa using h _ hi _ hj

lemma mono (hs : RectSector I s) (k : I ⊆ J) : RectSector J s := by
  obtain ⟨f,h,rfl⟩ := hs
  simp_rw [_root_.Set.ofPred_forall]
  exact .biInter fun i hi => .biInter fun j hj => .wall (k hi) (k hj) (h i j)

lemma le (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    RectSector I {t | t i - t j ≤ a} := wall hi hj (.Iic a)

lemma lt (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    RectSector I {t | t i - t j < a} := wall hi hj (.Iio a)

lemma ge (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    RectSector I {t | a ≤ t i - t j} := by
  have h : ∀ t : ι → ℝ, a ≤ t i - t j ↔ t j - t i ≤ -a :=
    fun t => by rw [← neg_le_neg_iff, neg_sub]
  simp_rw [h]
  exact le hj hi _

lemma gt (hi : i ∈ I) (hj : j ∈ I) (a : ℝ) :
    RectSector I {t | a < t i - t j} := by
  have h : ∀ t : ι → ℝ, a < t i - t j ↔ t j - t i < -a :=
    fun t => by rw [← neg_lt_neg_iff, neg_sub]
  simp_rw [h]
  exact lt hj hi _

lemma Icc (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    RectSector I {t | t i - t j ∈ Set.Icc a b} :=
  inter (ge hi hj a) (le hi hj b)

lemma Ico (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    RectSector I {t | t i - t j ∈ Set.Ico a b} :=
  inter (ge hi hj a) (lt hi hj b)

lemma Ioc (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    RectSector I {t | t i - t j ∈ Set.Ioc a b} :=
  inter (gt hi hj a) (le hi hj b)

lemma Ioo (hi : i ∈ I) (hj : j ∈ I) (a b : ℝ) :
    RectSector I {t | t i - t j ∈ Set.Ioo a b} :=
  inter (gt hi hj a) (lt hi hj b)

end RectSector
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
