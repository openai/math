module

public import OAI.NumberTheory.Langlands.BandDefs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Basic operations on bands and profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H ι : Type*}

namespace Band

variable {J K : Band G} {s t : ℝ} {g : G} {p : ℝ × G} {e : G ≃ H}

lemma le_iff : J ≤ K ↔ ∀ ⦃s g⦄, (s, g) ∈ J → (s, g) ∈ K :=
  ⟨fun h _ _ hp => h hp, fun h ⟨_, _⟩ hp => h hp⟩

@[simp] lemma notMem_bot : p ∉ (⊥ : Band G) := id

@[simp] lemma mem_sup : p ∈ J ⊔ K ↔ p ∈ J ∨ p ∈ K := Iff.rfl
@[simp] lemma mem_inf : p ∈ J ⊓ K ↔ p ∈ J ∧ p ∈ K := Iff.rfl
@[simp] lemma mem_sdiff : p ∈ J \ K ↔ p ∈ J ∧ p ∉ K := Iff.rfl

@[simp] lemma mem_finset_sup {S : Finset ι} {f : ι → Band G} :
    p ∈ S.sup f ↔ ∃ i ∈ S, p ∈ f i := by
  classical
  induction S using Finset.induction_on <;> simp [*]

lemma disjoint_iff : Disjoint J K ↔ ∀ ⦃s g⦄, (s, g) ∈ J → (s, g) ∉ K := by
  rw [disjoint_iff_inf_le, le_iff]
  simp

lemma exists_mem (h : J ≠ ⊥) : ∃ s g, (s, g) ∈ J := by
  simpa [← le_bot_iff, le_iff] using (show ¬ J ≤ ⊥ from fun h' => h (le_bot_iff.mp h'))

@[simp] lemma mem_Ico {a b} : p ∈ Ico a b ↔ p.1 ∈ Set.Ico a b := Iff.rfl
@[simp] lemma mem_onLabels {S} : p ∈ J.onLabels S ↔ p ∈ J ∧ p.2 ∈ S := Iff.rfl
@[simp] lemma mem_one {a b} : p ∈ one g a b ↔ p.1 ∈ Set.Ico a b ∧ p.2 = g := Iff.rfl
@[simp] lemma mem_comap {f : H → G} {p} : p ∈ J.comap f ↔ (p.1, f p.2) ∈ J := Iff.rfl
@[simp] lemma mem_shift {p} : p ∈ J.shift t e ↔ (p.1 - t, e.symm p.2) ∈ J := Iff.rfl

@[simp] lemma mem_fiber : s ∈ J.fiber g ↔ (s, g) ∈ J := Iff.rfl
@[simp] lemma mem_slopes : s ∈ J.slopes ↔ ∃ g, (s, g) ∈ J := Iff.rfl

lemma unshift {s g} : (s + t, e g) ∈ J.shift t e ↔ (s, g) ∈ J := by simp

lemma shift_mono (h : J ≤ K) : J.shift t e ≤ K.shift t e := fun _ h' => h h'

lemma comap_mono {f : H → G} (h : J ≤ K) : J.comap f ≤ K.comap f := fun _ h' => h h'

lemma onLabels_le (J : Band G) (S) : J.onLabels S ≤ J := fun _ => And.left

lemma one_le_Ico (g : G) (a b) : one g a b ≤ Ico a b := onLabels_le _ _

lemma Ico_mono {a b c d} (hl : c ≤ a) (hr : b ≤ d) :
    (Ico a b : Band G) ≤ Ico c d := fun _ hp => Set.Ico_subset_Ico hl hr hp

@[simp] lemma onLabels_univ (J : Band G) : J.onLabels Set.univ = J := by ext; simp

lemma one_mono {a b c d} (hl : c ≤ a) (hr : b ≤ d) :
    one g a b ≤ one g c d := fun _ => And.imp_left (fun h => Ico_mono hl hr h)

lemma Ico_eq_bot {a b} (h : b ≤ a) : (Ico a b : Band G) = ⊥ := by
  ext
  simp [Set.Ico_eq_empty_of_le h]

lemma Ico_ne_bot [Nonempty G] {a b} (h : a < b) : (Ico a b : Band G) ≠ ⊥ := by
  inhabit G
  have ha : (a, (default : G)) ∈ Ico a b := ⟨le_rfl, h⟩
  intro he
  simp [he] at ha

lemma one_eq_bot {a b} (h : b ≤ a) : one g a b = ⊥ :=
  le_bot_iff.mp ((one_le_Ico ..).trans_eq (Ico_eq_bot h))

lemma one_ne_bot {a b} (h : a < b) : one g a b ≠ ⊥ := by
  have ha : (a, g) ∈ one g a b := ⟨⟨le_rfl, h⟩, rfl⟩
  intro he
  simp [he] at ha

end Band

namespace StepProfile

variable (x y : StepProfile G) (s : ℝ) (g : G)

lemma le_iff {x y : StepProfile G} : x ≤ y ↔ ∀ s g, x s g ≤ y s g := Iff.rfl

@[simp] lemma bot_apply : (⊥ : StepProfile G) s g = 0 := rfl
@[simp] lemma sup_apply : (x ⊔ y) s g = max (x s g) (y s g) := rfl
@[simp] lemma inf_apply : (x ⊓ y) s g = min (x s g) (y s g) := rfl
@[simp] lemma sub_apply : (x - y) s g = max (x s g - y s g) 0 := rfl
@[simp] lemma scale_apply (t) : x.scale t s g = max t 0 * x s g := rfl

lemma scale_apply_of_nonneg {t} (h : 0 ≤ t) : x.scale t s g = t * x s g := by simp [h]

open Classical in
@[simp] lemma restrict_apply (J) : x.restrict J s g = if (s, g) ∈ J then x s g else 0 := rfl

@[simp] lemma comap_apply (e : H → G) (h) : x.comap e s h = x s (e h) := rfl
@[simp] lemma shift_apply (t) (e : G ≃ H) (h) : x.shift t e s h = x (s - t) (e.symm h) := rfl

@[simp] lemma sum_apply (S : Finset ι) (f : ι → StepProfile G) :
    (∑ i ∈ S, f i) s g = ∑ i ∈ S, f i s g := by
  classical
  induction S using Finset.induction_on <;> simp [*]

instance : IsOrderedCancelAddMonoid (StepProfile G) where
  add_le_add_left _ _ h z s g := add_le_add_left (h s g) (z s g)
  le_of_add_le_add_left x _ _ h s g :=
    le_of_add_le_add_left (a := x s g) (h s g)

instance : CanonicallyOrderedAdd (StepProfile G) where
  exists_add_of_le {x y} h := by
    refine ⟨y - x, ?_⟩
    ext s g
    simp [sub_nonneg.mpr (h s g)]
  le_add_self x y s g := le_add_of_nonneg_left (y.nonneg s g)
  le_self_add x y s g := le_add_of_nonneg_right (y.nonneg s g)

instance : OrderedSub (StepProfile G) where
  tsub_le_iff_right x y z := by simp [le_iff, nonneg]

lemma finset_sup_apply_le_iff (S : Finset ι) (f : ι → StepProfile G) {u : ℝ} (h : 0 ≤ u) :
    S.sup f s g ≤ u ↔ ∀ i ∈ S, f i s g ≤ u := by
  classical
  induction S using Finset.induction_on <;> simp [*]

variable {x y s g} {J K : Band G} {t u : ℝ}

lemma comap_mono (h : x ≤ y) (e : H → G) : x.comap e ≤ y.comap e :=
  fun _ _ => h _ _

lemma shift_mono (h : x ≤ y) (t : ℝ) (e : G ≃ H) : x.shift t e ≤ y.shift t e :=
  fun _ _ => h _ _

lemma scale_mono (h : x ≤ y) (h' : t ≤ u) : x.scale t ≤ y.scale u :=
  fun s g => mul_le_mul (max_le_max_right _ h') (h s g) (x.nonneg s g) (le_max_right ..)

lemma restrict_le (x : StepProfile G) (J) : x.restrict J ≤ x := by
  rw [le_iff]
  intro s g
  rw [restrict_apply]
  split
  · exact le_rfl
  · exact x.nonneg ..

lemma restrict_mono (h : x ≤ y) (h' : J ≤ K) : x.restrict J ≤ y.restrict K := by
  rw [le_iff]
  intro s g
  by_cases hs : (s, g) ∈ J
  · simpa [hs, h' hs] using h s g
  · rw [restrict_apply, ite_eq_right hs]
    exact (y.restrict K).nonneg ..

@[simp] lemma mem_support {p} : p ∈ x.support ↔ x p.1 p.2 ≠ 0 := Iff.rfl

lemma mem_support_iff_pos : (s, g) ∈ x.support ↔ 0 < x s g :=
  (x.nonneg s g).lt_iff_ne'.symm

lemma support_mono (h : x ≤ y) : x.support ≤ y.support := by
  rw [Band.le_iff]
  intro s g
  rw [mem_support_iff_pos, mem_support_iff_pos]
  exact fun hs => hs.trans_le (h s g)

@[simp] lemma support_zero : (0 : StepProfile G).support = ⊥ := by ext; simp

@[simp] lemma support_eq_bot : x.support = ⊥ ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  ext s g
  by_contra hn
  have : (s, g) ∈ x.support := hn
  simp [h] at this

variable (x y)

@[simp] lemma support_inf : (x ⊓ y).support = x.support ⊓ y.support := by
  ext
  rw [Band.mem_inf]
  simp only [mem_support_iff_pos, inf_apply, lt_min_iff]

@[simp] lemma support_sup : (x ⊔ y).support = x.support ⊔ y.support := by
  ext
  rw [Band.mem_sup]
  simp only [mem_support_iff_pos, sup_apply, lt_max_iff]

@[simp] lemma support_add : (x + y).support = x.support ⊔ y.support := by
  ext
  simp only [Band.mem_sup, mem_support, ne_eq, add_apply,
    add_eq_zero_iff_of_nonneg (nonneg ..) (nonneg ..), not_and_or]

@[simp] lemma support_restrict (J) : (x.restrict J).support = x.support ⊓ J := by
  ext
  simp [and_comm]

@[simp] lemma support_comap (f : H → G) : (x.comap f).support = x.support.comap f := rfl

@[simp] lemma support_shift (t) (e : G ≃ H) :
    (x.shift t e).support = x.support.shift t e := rfl

@[simp] lemma scale_zero : x.scale 0 = 0 := by ext; simp
@[simp] lemma scale_one : x.scale 1 = x := by ext; simp
@[simp] lemma zero_scale (t) : (0 : StepProfile G).scale t = 0 := by ext; simp

lemma support_scale (h : 0 < t) : (x.scale t).support = x.support := by
  ext
  simp [h.le, h.ne']

lemma sup_add_inf : x ⊔ y + (x ⊓ y) = x + y := by
  ext
  simp [max_add_min]

variable {x y}

lemma disjoint_iff : Disjoint x y ↔ ∀ s g, x s g = 0 ∨ y s g = 0 := by
  rw [disjoint_iff_inf_le, le_iff]
  have h (x : StepProfile G) (s g) : x s g ≤ 0 ↔ x s g = 0 :=
    ⟨fun h => h.antisymm (x.nonneg ..), Eq.le⟩
  simp only [inf_apply, bot_apply, min_le_iff, h]

lemma disjoint_support : Disjoint x.support y.support ↔ Disjoint x y := by
  rw [_root_.disjoint_iff, ← support_inf, support_eq_bot, _root_.disjoint_iff, bot_eq_zero]

lemma sup_eq_add (h : Disjoint x y) : x ⊔ y = x + y := by
  simpa [h.eq_bot, bot_eq_zero] using sup_add_inf x y

end StepProfile

namespace Band

variable {J K : Band G} {s t u w : ℝ}

open Classical in
@[simp] lemma profile_apply (J : Band G) (w s g) :
    J.profile w s g = if (s, g) ∈ J then max w 0 else 0 := rfl

lemma profile_apply_le (J : Band G) (w s g) : J.profile w s g ≤ max w 0 := by
  rw [profile_apply]
  split <;> simp

lemma profile_mono (h : J ≤ K) (h' : t ≤ u) : J.profile t ≤ K.profile u := by
  rw [StepProfile.le_iff]
  intro s g
  by_cases hs : (s, g) ∈ J
  · simpa [hs, h hs] using max_le_max_right 0 h'
  · rw [profile_apply, ite_eq_right hs]
    exact (K.profile u).nonneg ..

lemma support_profile_le (J : Band G) (w) : (J.profile w).support ≤ J := by
  rw [le_iff]
  intro s g
  contrapose
  intro h
  simp [h]

lemma support_profile (J : Band G) (h : 0 < w) : (J.profile w).support = J := by
  ext
  simp [h.le, h.ne']

lemma disjoint_profile (h : Disjoint J K) (t u) : Disjoint (J.profile t) (K.profile u) :=
  StepProfile.disjoint_support.mp (h.mono (support_profile_le ..) (support_profile_le ..))

variable (J K)

@[simp] lemma profile_bot (w) : (⊥ : Band G).profile w = 0 := by ext; simp
@[simp] lemma profile_zero : J.profile 0 = 0 := by ext; simp

lemma profile_sup (w) :
    (J ⊔ K).profile w = J.profile w ⊔ K.profile w := by
  ext s g
  by_cases h : (s, g) ∈ J <;> by_cases h' : (s, g) ∈ K <;> simp [h, h']

lemma profile_inf (w) :
    (J ⊓ K).profile w = J.profile w ⊓ K.profile w := by
  ext s g
  by_cases h : (s, g) ∈ J <;> by_cases h' : (s, g) ∈ K <;> simp [h, h']

lemma profile_inf_min (t u) :
    (J ⊓ K).profile (min t u) = J.profile t ⊓ K.profile u := by
  ext s g
  by_cases h : (s, g) ∈ J <;> by_cases h' : (s, g) ∈ K <;> simp [h, h', max_min_distrib_right]

lemma profile_finset_sup (S : Finset ι) (f : ι → Band G) (w) :
    (S.sup f).profile w = S.sup (fun i => (f i).profile w) := by
  classical
  induction S using Finset.induction_on <;> simp [profile_sup, bot_eq_zero, *]

lemma profile_comap (f : H → G) (w) : (J.comap f).profile w = (J.profile w).comap f := rfl
lemma profile_shift (t) (e : G ≃ H) (w) :
    (J.shift t e).profile w = (J.profile w).shift t e := rfl

lemma profile_mul (hw : 0 ≤ w) (t) :
    J.profile (t * w) = (J.profile w).scale t := by
  ext s g
  by_cases h : (s, g) ∈ J <;> simp [h, hw, max_mul_of_nonneg _ _ hw]

lemma profile_eq_scale (w) : J.profile w = (J.profile 1).scale w := by
  simpa using J.profile_mul zero_le_one w

end Band
end OAI.NumberTheory.Langlands
