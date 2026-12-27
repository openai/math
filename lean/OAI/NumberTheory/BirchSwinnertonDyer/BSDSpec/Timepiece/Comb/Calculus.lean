module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Profile

/-!
Canonical calculus.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

namespace Canon

local instance : Zero (LM I A) where
  zero := Proper.matrix (f := fun _ _ => 0) (Proper.diagonal.mono (by simp))

local instance : Add (LM I A) where
  add x y := Proper.matrix (f := fun i j => x.entry i j + y.entry i j)
    ((x.proper.or y.proper).mono (by
      intro i j h
      by_contra! k
      exact h (by rw [k.1, k.2, add_zero])))

local instance : Neg (LM I A) where
  neg x := Proper.matrix (f := fun i j => -x.entry i j) (x.proper.mono (by simp))

def di (f : Cell I → A) : LM I A :=
  Proper.matrix (f := fun i j => if i = j then f i else 0)
    (Proper.diagonal.mono (by intro i j; split <;> simp_all))

local instance : One (LM I A) := ⟨di 1⟩

local instance : Mul (LM I A) where
  mul x y := Proper.matrix (f := fun i j => ∑ᶠ k, x.entry i k * y.entry k j)
    ((x.proper.comp y.proper).mono (by
      intro i j h
      obtain ⟨k, hk⟩ := finsum_witness h
      exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩))

lemma zer (i j) : (0 : LM I A).entry i j = 0 := rfl
lemma plus (x y : LM I A) (i j) :
    (x + y).entry i j = x.entry i j + y.entry i j := rfl
lemma minus (x : LM I A) (i j) : (-x).entry i j = -x.entry i j := rfl
lemma di_entry (f : Cell I → A) (i j) :
    (di f).entry i j = if i = j then f i else 0 := rfl

lemma uno (i j) : (1 : LM I A).entry i j = if i = j then 1 else 0 := rfl
lemma times (x y : LM I A) (i j) :
    (x * y).entry i j = ∑ᶠ k, x.entry i k * y.entry k j := rfl

attribute [local simp] zer plus minus di_entry uno times

lemma assoc (x y z : LM I A) : x * y*z = x * (y * z) := by
  ext i j
  simp only [times, finsum_mul' _ _ (LM.mul_finite ..),
    mul_finsum' _ _ (LM.mul_finite ..), mul_assoc]
  obtain ⟨b, hb⟩ := z.col j
  symm
  apply x.proper.swap y.proper i b
  intro k l h
  exact ⟨left_ne_zero_of_mul h, left_ne_zero_of_mul (right_ne_zero_of_mul h),
    hb _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩

local instance op : Ring (LM I A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  mul_zero _ := by ext; simp
  zero_mul _ := by ext; simp
  mul_assoc := assoc
  left_distrib _ _ _ := by
    ext
    simp only [times, plus, mul_add]
    exact finsum_add_distrib (LM.mul_finite ..) (LM.mul_finite ..)
  right_distrib _ _ _ := by
    ext
    simp only [times, plus, add_mul]
    exact finsum_add_distrib (LM.mul_finite ..) (LM.mul_finite ..)
  one_mul _ := by
    ext i j
    rw [times, finsum_eq_single _ i]
    · simp
    · intro k hk; simp [Ne.symm hk]
  mul_one _ := by
    ext i j
    rw [times, finsum_eq_single _ j]
    · simp
    · intro k hk; simp [hk]

def diag : (Cell I → A) →+* LM I A where
  toFun := di
  map_zero' := by ext; simp
  map_add' x y := by ext i j; by_cases i = j <;> simp_all
  map_one' := rfl
  map_mul' x y := by
    ext i j
    rw [times, finsum_eq_single _ i]
    · by_cases i = j <;> simp_all
    · intro k hk; simp [Ne.symm hk]

def onM (e : I ↪ J) (x : LM I A) : LM J A :=
  Proper.matrix (f := fun i j => if Off e i j then x.entry (i ∘ e) (j ∘ e) else 0)
    ((x.proper.onAxes e).mono (by intro i j; split <;> simp_all))

lemma on_entry (e : I ↪ J) (x : LM I A) (i j) :
    (onM e x).entry i j = if Off e i j then x.entry (i ∘ e) (j ∘ e) else 0 := rfl

attribute [local simp] on_entry

def axes (e : I ↪ J) : LM I A →+* LM J A where
  toFun := onM e
  map_zero' := by ext; simp
  map_add' x y := by ext i j; by_cases Off e i j <;> simp_all
  map_one' := by
    ext i j
    by_cases hij : i = j
    · simp [hij]
    by_cases h : Off e i j
    · have : i ∘ e ≠ j ∘ e := fun k => hij (h.ext k)
      simp [h, hij, this]
    · simp [h, hij]
  map_mul' x y := by
    ext i j
    rw [times, finsum_plug e i]
    · by_cases h : Off e i j <;> simp [h]
    · intro k hk
      by_contra h
      exact hk (by simp [h])

@[instance_reducible] def canonical : Calculus A where
  ops _ := op
  diagonal := diag
  onAxes := axes
  zero _ := zer
  add := plus
  one _ := uno
  mul := times
  diagonal_entry := di_entry
  onAxes_entry := on_entry

end Canon

public theorem calculus_nonempty : Nonempty (Calculus A) := ⟨Canon.canonical⟩

public noncomputable instance : Calculus A :=
  Classical.choice calculus_nonempty

@[expose] public section

namespace LM

@[simp] lemma entry_zero (i j) : (0 : LM I A).entry i j = 0 :=
  Calculus.zero ..

@[simp] lemma entry_add (x y : LM I A) (i j) :
    (x + y).entry i j = x.entry i j + y.entry i j :=
  Calculus.add ..

lemma entry_one (i j) : (1 : LM I A).entry i j = if i = j then 1 else 0 :=
  Calculus.one ..

lemma entry_mul (x y : LM I A) (i j) :
    (x * y).entry i j = ∑ᶠ k, x.entry i k * y.entry k j :=
  Calculus.mul ..

lemma entry_diagonal (f : Cell I → A) (i j) :
    (diagonal f).entry i j = if i = j then f i else 0 :=
  Calculus.diagonal_entry ..

lemma entry_onAxes (e : I ↪ J) (x : LM I A) (i j) :
    (onAxes e x).entry i j = if Off e i j then x.entry (i ∘ e) (j ∘ e) else 0 :=
  Calculus.onAxes_entry ..

/-- Taking a matrix entry, as an additive map. -/
def entryAdd (i j : Cell I) : LM I A →+ A where
  toFun x := x.entry i j
  map_zero' := entry_zero ..
  map_add' _ _ := entry_add ..

@[simp] lemma entryAdd_apply (x : LM I A) (i j) : entryAdd i j x = x.entry i j := rfl

@[simp] lemma entry_neg (x : LM I A) (i j) : (-x).entry i j = -x.entry i j :=
  map_neg (entryAdd i j) x

@[simp] lemma entry_sub (x y : LM I A) (i j) :
    (x-y).entry i j = x.entry i j - y.entry i j :=
  map_sub (entryAdd i j) x y

@[simp] lemma entry_sum {ι : Type*} (s : Finset ι) (x : ι → LM I A) (i j) :
    (∑ k ∈ s, x k).entry i j = ∑ k ∈ s, (x k).entry i j :=
  map_sum (entryAdd i j) ..

@[simp] lemma entry_one_same (i) : (1 : LM I A).entry i i = 1 := by rw [entry_one, _root_.ite_eq_left rfl]

@[simp] lemma entry_diagonal_same (f : Cell I → A) (i) : (diagonal f).entry i i = f i := by
  rw [entry_diagonal, _root_.ite_eq_left rfl]

lemma entry_mul_diagonal (x : LM I A) (f : Cell I → A) (i j) :
    (x * diagonal f).entry i j = x.entry i j * f j := by
  rw [entry_mul, finsum_eq_single _ j]
  · rw [entry_diagonal_same]
  · intro k hk; simp [entry_diagonal, hk]

lemma entry_diagonal_mul (f : Cell I → A) (x : LM I A) (i j) :
    (diagonal f * x).entry i j = f i * x.entry i j := by
  rw [entry_mul, finsum_eq_single _ i]
  · rw [entry_diagonal_same]
  · intro k hk; simp [entry_diagonal, Ne.symm hk]

lemma diagonal_injective : Injective (diagonal : (Cell I → A) →+* LM I A) :=
  fun f _ h => funext fun i => by rw [← entry_diagonal_same f i, h, entry_diagonal_same]

@[simp] lemma entry_onAxes_same (e : I ↪ J) (x : LM I A) (i) :
    (onAxes e x).entry i i = x.entry (i ∘ e) (i ∘ e) := by simp [entry_onAxes]

lemma onAxes_injective (e : I ↪ J) : Injective (onAxes e : LM I A →+* LM J A) := by
  intro x y h
  ext i j
  have h' := congrArg (fun z => z.entry (plug e 0 i) (plug e 0 j)) h
  simpa [entry_onAxes] using h'

lemma onAxes_diagonal (e : I ↪ J) (f : Cell I → A) :
    onAxes e (diagonal f) = diagonal (fun i => f (i ∘ e)) := by
  ext i j
  by_cases hij : i = j
  · simp [hij]
  simp only [entry_onAxes, entry_diagonal, _root_.ite_eq_right hij]
  split
  · rename_i h
    exact _root_.ite_eq_right (fun he => hij (h.ext he))
  · rfl

lemma onAxes_refl (x : LM I A) : onAxes (.refl I) x = x := by
  ext i j
  rw [entry_onAxes, _root_.ite_eq_left]
  · rfl
  · exact fun k hk => False.elim (hk ⟨k, rfl⟩)

end LM

lemma off_trans_iff {α : Type*} (e : I ↪ J) (f : J ↪ K) (i j : K → α) :
    Off (e.trans f) i j ↔ Off f i j ∧ Off e (i ∘ f) (j ∘ f) := by
  constructor
  · intro h
    refine ⟨fun k hk => h k ?_, fun k hk => h (f k) ?_⟩
    · rintro ⟨a, rfl⟩; exact hk ⟨e a, rfl⟩
    · rintro ⟨a, ha⟩; exact hk ⟨a, f.injective ha⟩
  · rintro ⟨h, h'⟩ k hk
    by_cases hrf : k ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hrf
      apply h' a
      rintro ⟨b, rfl⟩; exact hk ⟨b, rfl⟩
    · exact h k hrf

lemma LM.onAxes_trans (e : I ↪ J) (f : J ↪ K) (x : LM I A) :
    onAxes (e.trans f) x = onAxes f (onAxes e x) := by
  ext i j
  simp only [entry_onAxes, off_trans_iff]
  by_cases h : Off f i j
  · simp only [h, true_and, ↓reduceIte]
    rfl
  · simp [h]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
