module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Mark

/-!
# Carrying an integer winding on blocks

If the block from bin x to bin y is crossed with winding n, the
advance is approximately `base x − base y + n log p`. It is often
enough to say that a winding is possible giving advance in an interval;
when the interval is shorter than the period the winding is unique.

Transport is about a pair of parallel arrows. It certifies the
possible windings for every block which fires, together with how the
second arrow is obtained from the first by charging each block the
corresponding power. Useful because winding can be transported along
paths not knowing the intermediate phases. We just add up the intervals
and appeal to uniqueness again.

Here the variable for the charge is assumed invertible. We address
polynomial specialization separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open CategoryTheory Limits

open P5.Delta

variable {ι : Type} {k : Schedule ι}
  {C : Type*} [Category* C] [Preadditive C] {X Y Z : C}

/-- The central invertible variable for winding. -/
structure Wheel (C : Type*) [Category* C] where
  atX (X : C) : Rotation X
  natural (i : ℤ) {X Y : C} (f : X ⟶ Y) :
    (atX X).rot i ≫ f = f ≫ (atX Y).rot i

attribute [reassoc] Wheel.natural

/-- The delay computed on bins (advances old minus new). -/
def delay (k : Schedule ι) (x y : k.Bin) (i : ℤ) : ℝ :=
  k.base x - k.base y + i * k.l

variable {a b c d : ℝ} {i j : ℤ} {x y z : k.Bin}

lemma delay_zero (k : Schedule ι) (x : k.Bin) : delay k x x 0 = 0 := by simp [delay]

lemma delay_add : delay k x y i + delay k y z j = delay k x z (i+j) := by
  unfold delay
  push_cast
  ring

lemma delay_unique (w : b - a < k.l)
    (h : delay k x y i ∈ Set.Icc a b) (g : delay k x y j ∈ Set.Icc a b) :
    i = j := by
  apply k.unique (x := k.base x - k.base y)
  change |delay k x y i - delay k x y j| < _
  rw [abs_lt]
  constructor <;> linarith [h.1,h.2,g.1,g.2]

lemma base_range (x : k.Bin) : k.base x ∈ Set.Icc 0 k.l := by
  have : (x.val : ℝ) ≤ 1000 * k.l :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp x.isLt)).trans
      (Nat.floor_le (by linarith [k.pos]))
  unfold Calendar.base
  exact ⟨by positivity, by linarith⟩

lemma base_mono (k : Schedule ι) : StrictMono k.base := by
  intro x y h
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)

/-- In the main application, residual blocks advance strictly positively
but by much less than a period. Then the crossing is 0 or 1
according to whether the bins are decreasing or increasing. -/
lemma delay_short (h : 0 < delay k x y i) (g : delay k x y i < k.l) :
    (i = 0 ∧ y < x) ∨ (i = 1 ∧ x < y) := by
  unfold delay at h g
  have h₀ : 0 ≤ i := by
    by_contra! e
    have : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    linarith [(base_range x).2,(base_range y).1,
      mul_le_mul_of_nonneg_right this k.pos.le]
  have h₁ : i ≤ 1 := by
    by_contra! e
    have : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    linarith [(base_range x).1,(base_range y).2,
      mul_le_mul_of_nonneg_right this k.pos.le]
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  · push_cast at h
    exact .inl ⟨rfl,(base_mono k).lt_iff_lt.mp (by linarith)⟩
  · push_cast at g
    exact .inr ⟨rfl,(base_mono k).lt_iff_lt.mp (by linarith)⟩

/-- Law for a single block. -/
def Fare (k : Schedule ι) (u : Wheel C) (x y : k.Bin) (a b : ℝ) (f g : X ⟶ Y) : Prop :=
  (f = 0 ∧ g = 0) ∨
    ∃ i, delay k x y i ∈ Set.Icc a b ∧ g = f ≫ (u.atX Y).rot i

variable {u : Wheel C}
variable {f g f' g' : X ⟶ Y}

namespace Fare

lemma zero : Fare k u x y a b (X := X) (Y := Y) 0 0 := .inl ⟨rfl,rfl⟩

lemma mono (h : Fare k u x y a b f g) (e : c ≤ a) (r : b ≤ d) :
    Fare k u x y c d f g := by
  rcases h with h|⟨i,p,q⟩
  · exact .inl h
  exact .inr ⟨i, Set.Icc_subset_Icc e r p, q⟩

lemma self : Fare k u x x 0 0 f f := .inr ⟨0, by simp [delay_zero], by simp⟩

lemma eq (h : Fare k u x y a b f g) (w : b - a < k.l) (p : delay k x y i ∈ Set.Icc a b) :
    g = f ≫ (u.atX Y).rot i := by
  rcases h with ⟨rfl,rfl⟩|⟨j,q,r⟩
  · simp
  rwa [delay_unique w p q]

lemma unique (h : Fare k u x y a b f g) (h' : Fare k u x y a b f g') (w : b - a < k.l) :
    g = g' := by
  rcases h with ⟨rfl,rfl⟩|⟨i,p,r⟩
  · rcases h' with ⟨-,rfl⟩|⟨_,_,rfl⟩ <;> simp
  exact r.trans (h'.eq w p).symm

lemma add (h : Fare k u x y a b f g) (h' : Fare k u x y a b f' g') (w : b - a < k.l) :
    Fare k u x y a b (f+f') (g+g') := by
  rcases h with ⟨rfl,rfl⟩|⟨i,p,r⟩
  · simpa
  exact .inr ⟨i,p,by rw [Preadditive.add_comp, r, h'.eq w p]⟩

lemma neg (h : Fare k u x y a b f g) : Fare k u x y a b (-f) (-g) := by
  rcases h with ⟨rfl,rfl⟩|⟨i,p,r⟩
  · simpa using (zero (X := X) (Y := Y) (x := x) (y := y) (u := u) (a := a) (b := b))
  exact .inr ⟨i,p,by rw [Preadditive.neg_comp, r]⟩

lemma sum {J : Type*} {s : Finset J} {f g : J → (X ⟶ Y)}
    (h : ∀ j ∈ s, Fare k u x y a b (f j) (g j)) (w : b - a < k.l) :
    Fare k u x y a b (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert j s d ih =>
    rw [Finset.sum_insert d, Finset.sum_insert d]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun _ e => h _ (Finset.mem_insert_of_mem e)) w

lemma comp (h : Fare k u x y a b f g) {f' g' : Y ⟶ Z}
    (h' : Fare k u y z c d f' g') :
    Fare k u x z (a+c) (b+d) (f ≫ f') (g ≫ g') := by
  rcases h with ⟨rfl,rfl⟩|⟨i,p,rfl⟩
  · rw [zero_comp, zero_comp]; exact zero
  rcases h' with ⟨rfl,rfl⟩|⟨j,q,rfl⟩
  · rw [comp_zero, comp_zero]; exact zero
  refine .inr ⟨i+j,?_,?_⟩
  · rw [← delay_add (y := y)]
    exact ⟨add_le_add p.1 q.1, add_le_add p.2 q.2⟩
  rw [Category.assoc, u.natural_assoc, Category.assoc, Rotation.comp]

end Fare

variable (m : Mark k X) (n : Mark k Y) (o : Mark k Z)

/-- Block support with a delay constraint. -/
def Cross (a b : ℝ) (f : X ⟶ Y) : Prop :=
  ∀ x y, block m n f x y ≠ 0 → ∃ i, delay k x y i ∈ Set.Icc a b

/-- Winding along possibly many paths/evaluations.
The second arrow is the first modified by the charges. -/
def Flow (u : Wheel C) (a b : ℝ) (f g : X ⟶ Y) : Prop :=
  ∀ x y, Fare k u x y a b (block m n f x y) (block m n g x y)

variable {m n o}

namespace Flow

lemma cross (h : Flow m n u a b f g) : Cross m n a b f := by
  intro x y he
  rcases h x y with q|⟨i,j,-⟩
  · exact False.elim (he q.1)
  exact ⟨i,j⟩

lemma zero : Flow m n u a b 0 0 := by intro x y; rw [block_zero]; exact .zero

lemma mono (h : Flow m n u a b f g) (e : c ≤ a) (r : b ≤ d) :
    Flow m n u c d f g := fun _ _ => (h ..).mono e r

lemma unique (h : Flow m n u a b f g) (h' : Flow m n u a b f g') (w : b - a < k.l) :
    g = g' :=
  block_ext m n fun x y => (h x y).unique (h' x y) w

lemma neg (h : Flow m n u a b f g) : Flow m n u a b (-f) (-g) := by
  intro x y
  rw [block_neg, block_neg]
  exact (h x y).neg

lemma add (h : Flow m n u a b f g) (h' : Flow m n u a b f' g') (w : b - a < k.l) :
    Flow m n u a b (f+f') (g+g') := by
  intro x y
  rw [block_add, block_add]
  exact (h x y).add (h' x y) w

lemma sum {J : Type*} {s : Finset J} {f g : J → (X ⟶ Y)}
    (h : ∀ j ∈ s, Flow m n u a b (f j) (g j)) (w : b - a < k.l) :
    Flow m n u a b (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  intro x y
  rw [block_sum, block_sum]
  exact .sum (fun j e => h j e x y) w

lemma comp (h : Flow m n u a b f g) {f' g' : Y ⟶ Z}
    (h' : Flow n o u c d f' g') (w : b+d - (a+c) < k.l) :
    Flow m o u (a+c) (b+d) (f ≫ f') (g ≫ g') := by
  intro x z
  rw [block_comp _ n, block_comp _ n]
  exact .sum (fun y _ => (h x y).comp (h' y z)) w

end Flow

lemma Twine.flow (h : Twine m n f) : Flow m n u 0 0 f f := by
  intro x y
  by_cases e : x = y
  · subst y; exact .self
  rw [h.off e]
  exact .zero

lemma Flow.left {f' g' : Y ⟶ Z} (h : Flow n o u a b f' g') (e : Twine m n f) :
    Flow m o u a b (f ≫ f') (f ≫ g') := by
  intro x z
  have q (r : Y ⟶ Z) : block m o (f ≫ r) x z = f ≫ block n o r x z := by
    simp only [block, Category.assoc, e.comm_assoc]
  rw [q, q]
  simpa only [zero_add] using
    (Fare.self (f := f)).comp (h x z)

lemma Flow.right (h : Flow m n u a b f g) {f' : Y ⟶ Z} (e : Twine n o f') :
    Flow m o u a b (f ≫ f') (g ≫ f') := by
  intro x z
  have q (r : X ⟶ Y) : block m o (r ≫ f') x z = block m n r x z ≫ f' := by
    simp only [block, Category.assoc, e.comm]
  rw [q, q]
  simpa only [add_zero] using
    (h x z).comp (Fare.self (f := f'))

/-! ## Twisting an arrow -/

/-- Choose a crossing for each pair, to define block modification. -/
def crossing (k : Schedule ι) (a b : ℝ) (x y : k.Bin) : ℤ :=
  Classical.epsilon fun i => delay k x y i ∈ Set.Icc a b

variable (m n) in
/-- The twist. -/
def twist (u : Wheel C) (a b : ℝ) (f : X ⟶ Y) : X ⟶ Y :=
  ∑ x, ∑ y, block m n (f ≫ (u.atX Y).rot (crossing k a b x y)) x y

lemma twist_block : block m n (twist m n u a b f) x y =
    block m n f x y ≫ (u.atX Y).rot (crossing k a b x y) := by
  have := assemble_block m n
    (fun i j => f ≫ (u.atX Y).rot (crossing k a b i j)) x y
  rw [twist, this]
  simp only [block, Category.assoc, u.natural]

lemma Cross.twist (h : Cross m n a b f) (u : Wheel C) :
    Flow m n u a b f (twist m n u a b f) := by
  intro x y
  rw [twist_block]
  by_cases g : block m n f x y = 0
  · rw [g, zero_comp]
    exact .zero
  exact .inr ⟨_,Classical.epsilon_spec (h x y g),rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
