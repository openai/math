module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Kronecker.Signed

/-!
# Packed polynomial arithmetic: tensors

Convert between multi-degrees and sequential indices in a box.

We multiply polynomials in the sequential indexing. For a pair of terms,
aliasing can happen when the sum of their multi-degrees is not in the box.
(The `h` degree overflowing, by itself, is fine: then the term is dropped
and the evaluation vanishes by nilpotence.) The aliasing bound here is on
the weight of all term pairs whose sum is too high in at least one of the
first four components. In the algorithm we sum four bounds; each is computed
using one-dimensional marginals of the absolute values.

The main results about the marginal computations are `alias_le` and `total_eq`.

Finally, correctness of tensor computations for differentiating,
evaluating at endpoints, and resizing boxes.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Finset Kronecker

variable {b : Box}

namespace Kronecker

/-- Precondition on lengths in recursive computations. -/
def Len (n : ℕ) : Prop := 0 < n ∧ n ≤ 32

end Kronecker

namespace Box

/-- Well-formed tensor shape. -/
structure Good (b : Box) : Prop where
  m : Len b.m
  y : Len b.y
  s : Len b.s
  t : Len b.t

theorem ok_iff : b.ok ↔ b.Good := by
  simp only [ok, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨fun ⟨⟨⟨m, y⟩, s⟩, t⟩ ↦ ⟨m, y, s, t⟩,
    fun ⟨m, y, s, t⟩ ↦ ⟨⟨⟨m, y⟩, s⟩, t⟩⟩

end Box

namespace Kronecker

variable {p q : ℕ}

/-! ## Tensor indexing -/

/-- Multi-degree. Need not be in any particular box. -/
structure Deg where
  m : ℕ
  y : ℕ
  s : ℕ
  t : ℕ
  h : ℕ
deriving DecidableEq

instance : Zero Deg := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add Deg :=
  ⟨fun u v ↦ ⟨u.m + v.m, u.y + v.y, u.s + v.s, u.t + v.t, u.h + v.h⟩⟩

variable {d : Deg}

abbrev fits₂ (b : Box) (d : Deg) := d.m < b.m ∧ d.y < b.y
abbrev fits₃ (b : Box) (d : Deg) := fits₂ b d ∧ d.s < b.s
abbrev fits₄ (b : Box) (d : Deg) := fits₃ b d ∧ d.t < b.t
abbrev fits (b : Box) (d : Deg) := fits₄ b d ∧ d.h < 2

def idx₂ (b : Box) := grid b.m Deg.m Deg.y
def idx₃ (b : Box) := grid b.n₂ (idx₂ b) Deg.s
def idx₄ (b : Box) := grid b.n₃ (idx₃ b) Deg.t
def idx (b : Box) := grid b.n₄ (idx₄ b) Deg.h

def degree (b : Box) (i : ℕ) : Deg :=
  let u := i % b.n₄
  let v := u % b.n₃
  let w := v % b.n₂
  ⟨w % b.m, w / b.m, v / b.n₂, u / b.n₃, i / b.n₄⟩

theorem idx₂_lt (h : fits₂ b d) : idx₂ b d < b.n₂ := slot_lt h.1 h.2
theorem idx₃_lt (h : fits₃ b d) : idx₃ b d < b.n₃ := slot_lt (idx₂_lt h.1) h.2
theorem idx₄_lt (h : fits₄ b d) : idx₄ b d < b.n₄ := slot_lt (idx₃_lt h.1) h.2
theorem idx_lt (h : fits b d) : idx b d < b.size := slot_lt (idx₄_lt h.1) h.2

theorem idx_degree (b : Box) (i : ℕ) : idx b (degree b i) = i := by
  simp only [idx, idx₄, idx₃, idx₂, grid, slot, degree, Nat.mod_add_div]

private theorem parts_lt {i w n : ℕ} (h : i < w * n) : i % w < w ∧ i / w < n :=
  ⟨Nat.mod_lt _ (Nat.pos_of_mul_pos_right ((Nat.zero_le i).trans_lt h)),
    Nat.div_lt_of_lt_mul h⟩

theorem degree_fits {i} (h : i < b.size) : fits b (degree b i) := by
  obtain ⟨h₄, h⟩ := parts_lt h
  obtain ⟨h₃, h₄⟩ := parts_lt h₄
  obtain ⟨h₂, h₃⟩ := parts_lt h₃
  exact ⟨⟨⟨parts_lt h₂, h₃⟩, h₄⟩, h⟩

private theorem extract {a w : ℕ} (h : a < w) (r : ℕ) :
    slot w a r % w = a ∧ slot w a r / w = r := by
  rw [slot, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt h),
    Nat.div_eq_of_lt h, zero_add]
  exact ⟨Nat.mod_eq_of_lt h, rfl⟩

theorem degree_idx (h : fits b d) : degree b (idx b d) = d := by
  obtain ⟨m₄, d₄⟩ := extract (idx₄_lt h.1) d.h
  obtain ⟨m₃, d₃⟩ := extract (idx₃_lt h.1.1) d.t
  obtain ⟨m₂, d₂⟩ := extract (idx₂_lt h.1.1.1) d.s
  obtain ⟨m₁, d₁⟩ := extract h.1.1.1.1 d.y
  simp only [degree]
  rw [idx, grid, m₄, d₄, idx₄, grid, m₃, d₃, idx₃, grid, m₂, d₂, idx₂, grid, m₁, d₁]

private theorem slot_add (w r s : ℕ) {x y z} (h : z = x + y) :
    slot w z (r + s) = slot w x r + slot w y s := by
  unfold slot
  rw [h, mul_add, add_add_add_comm]

theorem idx_add (b : Box) (u v : Deg) : idx b (u + v) = idx b u + idx b v :=
  slot_add _ _ _ (slot_add _ _ _ (slot_add _ _ _ (slot_add _ _ _ rfl)))

theorem idx_zero (b : Box) : idx b 0 = 0 := rfl

theorem fits_zero (h : b.Good) : fits b 0 :=
  ⟨⟨⟨⟨h.m.1, h.y.1⟩, h.s.1⟩, h.t.1⟩, by decide⟩

theorem size_pos (h : b.Good) : 0 < b.size := idx_lt (fits_zero h)

def terms (b : Box) := (range b.size).image (degree b)

/-- Integer coefficient indexed by degree. -/
def entry (b : Box) (p : ℕ) (d : Deg) := coeff b.size p (idx b d)

theorem mem_terms : d ∈ terms b ↔ fits b d := by
  rw [terms, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact degree_fits (mem_range.mp hi)
  · intro h
    exact ⟨_, mem_range.mpr (idx_lt h), degree_idx h⟩

private theorem degree_inj (b : Box) : Function.Injective (degree b) :=
  Function.LeftInverse.injective (idx_degree b)

theorem terms_card (b : Box) : (terms b).card = b.size :=
  (card_image_of_injective _ (degree_inj _)).trans (card_range _)

theorem sum_terms {R : Type*} [AddCommMonoid R] (b : Box) (f : Deg → R) :
    ∑ d ∈ terms b, f d = ∑ i ∈ range b.size, f (degree b i) :=
  sum_image (degree_inj b).injOn

theorem mass_entry (b : Box) (p : ℕ) :
    mass (terms b) (entry b p) = weight b.size p := by
  simp only [weight, mass, sum_terms, entry, idx_degree]

theorem rep_terms (b : Box) (p : ℕ) :
    p ≡ serial (terms b) (entry b p) (idx b) [ZMOD base b.size] := by
  simp only [serial, sum_terms, entry, idx_degree]
  exact rep_coeff ..

theorem stores_terms (h : weight b.size p ≤ productLimit) :
    Stores b.size p (terms b) (entry b p) (idx b) :=
  ⟨rep_terms .., (mass_entry ..).trans_le h⟩

variable {α R : Type*} [AddCommGroup R]

def dot (b : Box) (p : ℕ) (f : Deg → R) :=
  ∑ d ∈ terms b, entry b p d • f d

variable {u : Finset α} {c : α → ℤ} {pos : α → ℕ}

theorem dot_eq (h : Stores b.size p u c pos) (f : Deg → R) :
    dot b p f =
      ∑ i ∈ u, c i • if pos i < b.size then f (degree b (pos i)) else 0 := by
  simp only [dot, sum_terms, entry, idx_degree]
  exact h.dot (fun i ↦ f (degree b i))

/-- Evaluate against a representation in the box. -/
theorem dot_idx {D : α → Deg}
    (h : Stores b.size p u c (fun i ↦ idx b (D i))) (f : Deg → R)
    (hb : ∀ i ∈ u, c i ≠ 0 → fits b (D i)) :
    dot b p f = ∑ i ∈ u, c i • f (D i) := by
  rw [dot_eq h]
  refine sum_congr rfl fun i hi ↦ ?_
  by_cases hi' : c i = 0
  · rw [hi', zero_smul, zero_smul]
  · rw [ite_eq_left (idx_lt (hb i hi hi')), degree_idx (hb i hi hi')]

/-! ## Balanced trees -/

private theorem len_two : Len 2 := ⟨by decide, by decide⟩

/-- Balanced tree induction (`P` takes first index, number of leaves, value). -/
private theorem balance_spec {A : Type} (P : ℕ → ℕ → A → Prop)
    {leaf : ℕ → A} {join : ℕ → ℕ → A → A → A}
    {n} (len : Len n)
    (one : ∀ k, P k 1 (leaf k))
    (step : ∀ {k l r a b}, P k l a → P (k + l) r b → P k (l + r) (join l r a b)) :
    P 0 n (balance leaf join n) := by
  suffices ∀ fuel k {n : ℕ}, 1 ≤ n → n ≤ 2 ^ fuel → P k n (treeAux leaf join fuel k n) from
    this 5 0 len.1 len.2
  intro fuel
  induction fuel with
  | zero =>
    intro k n hp hn
    obtain rfl : n = 1 := le_antisymm hn hp
    exact one k
  | succ fuel ih =>
    intro k n hp hn
    rcases hp.eq_or_lt with h | h
    · subst n
      exact one k
    let l := n / 2
    let r := n - l
    have e : l + r = n := Nat.add_sub_cancel' (Nat.div_le_self ..)
    rw [pow_succ] at hn
    have hl := ih k (n := l) (by omega) (by omega)
    have hr := ih (k + l) (n := r) (by omega) (by omega)
    have hj := step hl hr
    rw [e] at hj
    change P k n (branch leaf join (treeAux leaf join fuel) k n)
    unfold branch
    rw [Nat.ble_eq.mpr h]
    exact hj

/-! ## Marginals -/

section

/-- Specification of taking row and column sums. Given a representation of
the matrix (with unsigned entries), just replace positions with row or column indices. -/
private def Sums.Valid (w n : ℕ) (f : Sums) : Prop :=
  ∀ (s : Finset Deg) (c col row : Deg → ℕ),
    ∑ i ∈ s, c i ≤ productLimit →
    (∀ i ∈ s, col i < w) → (∀ i ∈ s, row i < n) →
    f.cols (serial s c (grid w col row)) = serial s c col ∧
    f.rows (serial s c (grid w col row)) = serial s c row

variable {w n : ℕ}

private theorem single_valid (w : ℕ) : Sums.Valid w 1 singleRow := by
  intro s c col row hs _ hr
  have hz i hi := Nat.lt_one_iff.mp (hr i hi)
  refine And.intro (serial_congr_pos fun i hi ↦ ?_) ((serial_sum _ hs).trans ?_)
  · rw [grid, hz i hi, slot_zero]
  · exact sum_congr rfl fun i hi ↦ by rw [hz i hi, base_zero, Nat.cast_one, mul_one]

private theorem join_valid {m} {f g : Sums}
    (h : Sums.Valid w n f) (h' : Sums.Valid w m g) :
    Sums.Valid w (n + m) (joinSums w n m f g) := by
  intro s c col row hs hc hr
  let r i := row i - n
  let u := {i ∈ s | row i < n}
  let v := {i ∈ s | ¬row i < n}
  have lo := h u c col row ((sum_le_sum_of_subset (filter_subset ..)).trans hs)
    (fun i hi ↦ hc i (mem_filter.mp hi).1) (fun i hi ↦ (mem_filter.mp hi).2)
  have hr' (i) (hi : i ∈ v) : r i < m := by
    obtain ⟨hi, ge⟩ := mem_filter.mp hi
    have := hr i hi
    unfold r
    omega
  have hi := h' v c col r ((sum_le_sum_of_subset (filter_subset ..)).trans hs)
    (fun i hi ↦ hc i (mem_filter.mp hi).1) hr'
  obtain ⟨el, er⟩ := split_nat (n := w *ₙ n) (pos := grid w col row) (pos' := grid w col r)
    hs (fun i ↦ row i < n)
    (fun i hi hn ↦ slot_lt (hc i hi) hn)
    (fun _ _ hn ↦ slot_shift _ _ (not_lt.mp hn))
  dsimp only [joinSums]
  unfold Kronecker.lo at el
  rw [el, er, lo.1, lo.2, hi.1, hi.2]
  have split := serial_split (n := n) (r := c) (pos' := r) (fun i ↦ row i < n)
    (fun i (_ : i ∈ s) hn ↦ (Nat.add_sub_cancel' (not_lt.mp hn)).symm)
  refine And.intro (sum_filter_add_sum_filter_not ..) ?_
  change serial u c row + (serial v c r ≪ₙ width *ₙ n) = serial s c row
  rw [shift_left, mul_comm]
  rw [Nat.cast_id] at split
  exact split.symm

private theorem sums_spec (w : ℕ) (hn : Len n) : Sums.Valid w n (sums w n) :=
  balance_spec (fun _ ↦ Sums.Valid w) hn (fun _ ↦ single_valid w) join_valid

end

private def profile (b : Box) (p : ℕ) :=
  serial (terms b) (fun i ↦ (entry b p i).natAbs)

private theorem margins_eq (hb : b.Good) (hp : weight b.size p ≤ productLimit) :
    margins b p = ⟨profile b p Deg.m, profile b p Deg.y,
      profile b p Deg.s, profile b p Deg.t⟩ := by
  let c i := (entry b p i).natAbs
  have hs : ∑ i ∈ terms b, c i ≤ productLimit := (mass_entry ..).trans_le hp
  have x : absSlots b.size p = serial (terms b) c (idx b) := by
    rw [absSlots_serial]
    simp only [serial, c, sum_terms, entry, idx_degree, id_eq]
  have h := sums_spec b.n₄ len_two _ c (idx₄ b) Deg.h hs
    (fun i hi ↦ idx₄_lt (mem_terms.mp hi).1) (fun i hi ↦ (mem_terms.mp hi).2)
  have t := sums_spec b.n₃ hb.t _ c (idx₃ b) Deg.t hs
    (fun i hi ↦ idx₃_lt (mem_terms.mp hi).1.1) (fun i hi ↦ (mem_terms.mp hi).1.2)
  have s := sums_spec b.n₂ hb.s _ c (idx₂ b) Deg.s hs
    (fun i hi ↦ idx₂_lt (mem_terms.mp hi).1.1.1) (fun i hi ↦ (mem_terms.mp hi).1.1.2)
  have y := sums_spec b.m hb.y _ c Deg.m Deg.y hs
    (fun i hi ↦ (mem_terms.mp hi).1.1.1.1) (fun i hi ↦ (mem_terms.mp hi).1.1.1.2)
  rw [margins, x, idx, h.1, idx₄, t.1, t.2, idx₃, s.1, s.2, idx₂, y.1, y.2]
  rfl

theorem total_eq (hb : b.Good) (hp : weight b.size p ≤ productLimit) :
    total (margins b p) = weight b.size p := by
  rw [margins_eq hb hp]
  exact (serial_sum Deg.m ((mass_entry ..).trans_le hp)).trans (mass_entry ..)

/-! ## Products and aliasing -/

def pairs (b : Box) := terms b ×ˢ terms b

def cross (b : Box) (p q : ℕ) (i : Deg × Deg) := entry b p i.1 * entry b q i.2

theorem mass_cross (b : Box) (p q : ℕ) :
    mass (pairs b) (cross b p q) = weight b.size p * weight b.size q := by
  simp only [← mass_entry b, mass, pairs, cross, Int.natAbs_mul, sum_product, sum_mul_sum]

theorem stores_mul (h : weight b.size p * weight b.size q ≤ productLimit) :
    Stores b.size (mulBlocks b.size p q)
      (pairs b) (cross b p q) (fun i ↦ idx b (i.1 + i.2)) := by
  refine ⟨?_, (mass_cross ..).trans_le h⟩
  have z (x : ℕ) := (lo_modEq ..).trans (rep_terms b x)
  have r := (z p).mul (z q)
  rw [serial_prod] at r
  simp only [idx_add, mulBlocks, Nat.mul_eq, Nat.cast_mul]
  exact r

private theorem tail {f : α → ℕ} (hs : ∑ i ∈ u, f i ≤ productLimit) (pos : α → ℕ) (n : ℕ) :
    (serial u f pos ≫ₙ width *ₙ n) %ₙ mask 1 =
      ∑ i ∈ u, if pos i < n then 0 else f i := by
  rw [(split_nat (pos := pos) (pos' := fun i ↦ pos i - n) hs (fun i ↦ pos i < n)
    (fun _ _ h ↦ h) (fun _ _ h ↦ (Nat.add_sub_cancel' (not_lt.mp h)).symm)).2]
  refine (serial_sum _ ((sum_le_sum_of_subset (filter_subset ..)).trans hs)).trans ?_
  simp only [sum_filter, ite_not]

private theorem high_eq (h : weight b.size p * weight b.size q ≤ productLimit)
    (n : ℕ) (axis : Deg → ℕ) :
    high n (profile b p axis) (profile b q axis) =
      ∑ i ∈ pairs b, if axis i.1 + axis i.2 < n then 0 else (cross b p q i).natAbs := by
  have e : profile b p axis *ₙ profile b q axis =
      serial (pairs b) (fun i ↦ (cross b p q i).natAbs) (fun i ↦ axis i.1 + axis i.2) := by
    simp only [cross, Int.natAbs_mul]
    exact serial_prod ..
  rw [high, e]
  exact tail ((mass_cross ..).trans_le h) _ _

private theorem cost_and {P Q : Prop} [Decidable P] [Decidable Q] (x : ℕ) :
    (if P ∧ Q then 0 else x) ≤ (if P then 0 else x) + (if Q then 0 else x) := by
  by_cases hp : P <;> simp [hp]

def fee (b : Box) (p q : ℕ) (i : Deg × Deg) :=
  if fits₄ b (i.1 + i.2) then 0 else (cross b p q i).natAbs

/-- Bound the weight at risk of aliasing by summing four marginal bounds. -/
theorem alias_le (hb : b.Good)
    (hp : weight b.size p ≤ productLimit) (hq : weight b.size q ≤ productLimit)
    (h : weight b.size p * weight b.size q ≤ productLimit) :
    ∑ i ∈ pairs b, fee b p q i ≤ highSum b (margins b p) (margins b q) := by
  simp only [margins_eq hb hp, margins_eq hb hq, highSum, high_eq h, Nat.add_eq,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  unfold fee
  exact (cost_and _).trans (Nat.add_le_add_right
    ((cost_and _).trans (Nat.add_le_add_right (cost_and _) _)) _)

end Kronecker

/-! ## Row operations

`tree` maps a function over the rows. Typically we have a specification for
the map at a leaf (acting on terms represented by this row), and then
`stores_map` gives the specification for the whole operation. We use an
induction principle for this and the related map-and-sum.
-/

namespace Kronecker

variable {w n : ℕ} {s : Finset Deg} {c d : Deg → ℤ} {col col' row : Deg → ℕ}
variable {leaf : ℕ → Transform} {node : ℕ → ℕ → ℕ → ℕ → ℕ}
variable {p : ℕ}

/-- Induction principle on a tree, splitting a representation between
the two subtrees. `P t u n x` is the desired postcondition on the result `x`
for a subtree of `n` rows with relevant terms indexed by `t`, at relative rows `u`. -/
private theorem tree_spec
    (P : Finset Deg → (Deg → ℕ) → ℕ → ℕ → Prop)
    (len : Len n)
    (h : Stores (w * n) p s c (grid w col row))
    (hc : ∀ i ∈ s, col i < w)
    (hr : ∀ i ∈ s, row i < n)
    (hleaf : ∀ {t k u p}, t ⊆ s → (∀ i ∈ t, row i = k) → (∀ i ∈ t, u i = 0) →
      Stores w p t c col → P t u 1 ((leaf k).run p))
    (hnode : ∀ {t u l r a b}, t ⊆ s →
      P {i ∈ t | u i < l} u l a → P {i ∈ t | ¬u i < l} (fun i ↦ u i - l) r b →
      P t u (l + r) (node l r a b)) :
    P s row n ((tree w leaf node n).run p) := by
  let Q k n (f : Transform) :=
    ∀ {t u p}, t ⊆ s → (∀ i ∈ t, u i < n ∧ k + u i = row i) →
      Stores (w * n) p t c (grid w col u) → P t u n (f.run p)
  refine balance_spec Q len ?_ ?_ (fun _ hi ↦ hi) (fun i hi ↦ ⟨hr i hi, zero_add _⟩) h
  · intro k t u p ht hr h
    have hu i hi := Nat.lt_one_iff.mp (hr i hi).1
    refine hleaf ht (fun i hi ↦ ?_) hu ((Stores.oneRow hu).mp h)
    rw [← (hr i hi).2, hu i hi, add_zero]
  · intro k l r _ _ ihl ihr t u p ht hr h
    obtain ⟨hl, hr'⟩ := h.splitRows fun i hi ↦ hc i (ht hi)
    apply hnode ht (ihl ((filter_subset ..).trans ht) ?_ hl)
      (ihr ((filter_subset ..).trans ht) ?_ hr')
    · exact fun i hi ↦ ⟨(mem_filter.mp hi).2, (hr i (mem_filter.mp hi).1).2⟩
    · intro i hi
      obtain ⟨hi, high⟩ := mem_filter.mp hi
      have := hr i hi
      omega

private theorem stores_map {w' : ℕ}
    (h : Stores (w * n) p s c (grid w col row))
    (len : Len n)
    (hc : ∀ i ∈ s, col i < w)
    (hr : ∀ i ∈ s, row i < n)
    (hd : mass s d ≤ productLimit)
    (hc' : ∀ i ∈ s, d i ≠ 0 → col' i < w')
    (hleaf : ∀ {t k a}, t ⊆ s → (∀ i ∈ t, row i = k) →
      Stores w a t c col → Stores w' ((leaf k).run a) t d col') :
    Stores (w' * n) ((tree w leaf (catStride w') n).run p) s d (grid w' col' row) :=
  tree_spec (fun t u n a ↦ Stores (w' * n) a t d (grid w' col' u)) len h hc hr
    (fun ht hk hu ha ↦ (Stores.oneRow hu).mpr (hleaf ht hk ha))
    (fun ht hl hr ↦ hl.catRows hr ((mass_mono_set ht).trans hd) (fun i hi ↦ hc' i (ht hi)))

private theorem stores_reduce
    (h : Stores (w * n) p s c (grid w col row))
    (len : Len n)
    (hc : ∀ i ∈ s, col i < w)
    (hr : ∀ i ∈ s, row i < n)
    (hd : mass s d ≤ productLimit)
    (hleaf : ∀ {t k a}, t ⊆ s → (∀ i ∈ t, row i = k) →
      Stores w a t c col → Stores w ((leaf k).run a) t d col) :
    Stores w ((tree w leaf (fun _ _ ↦ Nat.add) n).run p) s d col := by
  refine tree_spec (fun t _ _ a ↦ Stores w a t d col) len h hc hr
    (fun ht hk _ ↦ hleaf ht hk) ?_
  intro t u l r a b ht hl hr
  refine ⟨?_, (mass_mono_set ht).trans hd⟩
  change (a + b : ℕ) ≡ _ [ZMOD base w]
  rw [Nat.cast_add, serial, ← sum_filter_add_sum_filter_not t (fun i ↦ u i < l)]
  exact hl.rep.add hr.rep

/-! ## Differentiating -/

/-- Lower row index by one when row zero has no weight. -/
private theorem lower_rows
    (h : Stores (w * n) p s c (grid w col row))
    (hn : 1 ≤ n)
    (hc : ∀ i ∈ s, col i < w)
    (hr : ∀ i ∈ s, row i < n)
    (hz : ∀ i ∈ s, row i = 0 → c i = 0) :
    Stores (w * n) (catBlocks (w * n - w) w (hi w p) 0) s c
      (grid w col (fun i ↦ row i - 1)) := by
  rw [← Nat.add_sub_cancel' hn] at h
  have h' := (h.splitRows hc).2
  rw [mul_one] at h'
  have h'' := h'.pad w (fun i hi _ ↦ by
    obtain ⟨hi, hh⟩ := mem_filter.mp hi
    exact slot_lt (hc i hi) (show row i - 1 < n - 1 by have := hr i hi; omega))
  rw [show w * (n - 1) + w = w * n by rw [← mul_add_one, Nat.sub_add_cancel hn],
    Nat.mul_sub_one] at h''
  refine h''.extend (filter_subset ..) fun i hi hi' ↦ hz i hi ?_
  exact Nat.lt_one_iff.mp (by_contra fun high ↦ hi' (mem_filter.mpr ⟨hi, high⟩))

/-- Multiply each row by its index. -/
private theorem weight_rows
    (h : Stores (w * n) p s c (grid w col row))
    (hn : Len n)
    (hc : ∀ i ∈ s, col i < w)
    (hr : ∀ i ∈ s, row i < n)
    (hd : mass s (fun i ↦ (row i : ℤ) * c i) ≤ productLimit) :
    Stores (w * n) ((tree w (fun i ↦ ⟨Nat.mul i⟩) (catStride w) n).run p) s
      (fun i ↦ (row i : ℤ) * c i) (grid w col row) := by
  apply stores_map h hn hc hr hd (fun i hi _ ↦ hc i hi)
  intro t k a ht hk ha
  refine ⟨?_, (mass_mono_set ht).trans hd⟩
  have h' := ha.rep.mul_left (k : ℤ)
  have e : (k : ℤ) * serial t c col =
      serial t (fun i ↦ (row i : ℤ) * c i) col := by
    rw [serial, mul_sum]
    exact sum_congr rfl fun i hi ↦ by rw [← hk i hi, ← mul_assoc]
  rwa [e, ← Nat.cast_mul] at h'

def Deg.lowerT (d : Deg) := { d with t := d.t - 1 }

theorem fits_lowerT {d : Deg} (h : fits b d) : fits b d.lowerT :=
  ⟨⟨h.1.1, (Nat.sub_le ..).trans_lt h.1.2⟩, h.2⟩

def dcoef (b : Box) (p : ℕ) (i : Deg) := (i.t : ℤ) * entry b p i

theorem mass_dcoef (b : Box) (p : ℕ) :
    mass (terms b) (dcoef b p) ≤ b.t * weight b.size p := by
  rw [← mass_entry b, mass, mass, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [dcoef, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_right _ (mem_terms.mp hi).1.2.le

theorem dOuter_spec (hb : b.Good)
    (hp : b.t * weight b.size p ≤ productLimit) :
    Stores b.size (dOuter b.n₃ b.t p) (terms b) (dcoef b p)
      (fun i ↦ idx b i.lowerT) := by
  have hd := (mass_dcoef ..).trans hp
  have h := stores_terms ((Nat.le_mul_of_pos_left _ hb.t.1).trans hp)
  rw [dOuter]
  refine stores_map (col := idx₄ b) (row := Deg.h)
    (col' := fun i ↦ idx₄ b i.lowerT) h len_two
    (fun _ hi ↦ idx₄_lt (mem_terms.mp hi).1) (fun _ hi ↦ (mem_terms.mp hi).2)
    hd (fun _ hi _ ↦ idx₄_lt (fits_lowerT (mem_terms.mp hi)).1) ?_
  intro t k a ht _ ha
  have hc i (hi : i ∈ t) := idx₃_lt (mem_terms.mp (ht hi)).1.1
  have hr i (hi : i ∈ t) := (mem_terms.mp (ht hi)).1.2
  refine lower_rows (weight_rows ha hb.t hc hr ((mass_mono_set ht).trans hd))
    hb.t.1 hc hr ?_
  intro i _ hz
  rw [dcoef, hz, Nat.cast_zero, zero_mul]

/-! ## Evaluating at an endpoint -/

def endpoint (positive : Bool) : ℤ := cond positive 1 (-1)

def edgeCoef (b : Box) (p : ℕ) (positive : Bool) (i : Deg) :=
  endpoint positive ^ i.t * entry b p i

def Deg.edge (d : Deg) := { d with t := 0 }

theorem fits_edge {d : Deg} (h : fits b d) : fits b.edge d.edge :=
  ⟨⟨h.1.1, Nat.zero_lt_one⟩, h.2⟩

theorem mass_edgeCoef (b : Box) (p : ℕ) (positive : Bool) :
    mass (terms b) (edgeCoef b p positive) = weight b.size p := by
  have e : (endpoint positive).natAbs = 1 := by cases positive <;> rfl
  rw [← mass_entry b]
  simp only [mass, edgeCoef, Int.natAbs_mul, Int.natAbs_pow, e, one_pow, one_mul]

theorem atOuter_spec (positive : Bool) (hb : b.Good) (hp : weight b.size p ≤ productLimit) :
    Stores b.edge.size (atOuter b.n₃ b.t positive p) (terms b) (edgeCoef b p positive)
      (fun i ↦ idx b.edge i.edge) := by
  have hd := (mass_edgeCoef b p positive).trans_le hp
  have hc i (hi : i ∈ terms b) := idx₃_lt (mem_terms.mp hi).1.1
  have en : b.edge.n₄ = b.n₃ := mul_one _
  have ei : (fun i : Deg ↦ idx b.edge i.edge) = grid b.n₃ (idx₃ b) Deg.h := by
    funext i
    rw [idx, idx₄, grid, grid, en, show i.edge.t = 0 from rfl, slot_zero]
    rfl
  rw [ei, Box.size, en, atOuter]
  refine stores_map (col := idx₄ b) (stores_terms hp) len_two
    (fun _ hi ↦ idx₄_lt (mem_terms.mp hi).1) (fun _ hi ↦ (mem_terms.mp hi).2)
    hd (fun i hi _ ↦ hc i hi) ?_
  intro t _ _ ht _ ha
  refine stores_reduce (row := Deg.t) ha hb.t
    (fun i hi ↦ hc i (ht hi)) (fun i hi ↦ (mem_terms.mp (ht hi)).1.2)
    ((mass_mono_set ht).trans hd) ?_
  intro u k a _ hk ha
  cases positive
  · cases h : Nat.beq (k %ₙ 2) 0
    · have odd : Odd k := Nat.not_even_iff_odd.mp fun even ↦ by
        have e : k %ₙ 2 = 0 := Nat.even_iff.mp even
        rw [e] at h
        contradiction
      refine ha.neg.congr (fun i hi ↦ ?_) (fun _ _ _ ↦ rfl)
      rw [edgeCoef, endpoint, Bool.cond_false, hk i hi, odd.neg_one_pow, neg_one_mul]
    · have even := Nat.even_iff.mpr (Nat.eq_of_beq_eq_true h)
      refine ha.congr (fun i hi ↦ ?_) (fun _ _ _ ↦ rfl)
      rw [edgeCoef, endpoint, Bool.cond_false, hk i hi, even.neg_one_pow, one_mul]
  · refine ha.congr (fun i _ ↦ ?_) (fun _ _ _ ↦ rfl)
    rw [edgeCoef, endpoint, Bool.cond_true, one_pow, one_mul]

/-! ## Resizing

To reason compositionally with `resizeOuter`, we package a specification
for resizing a sub-tensor (e.g., the first two axes). The terms in its
representation are still labeled by full multi-degrees.
-/

/-- Layout constraint and slot number for a degree, e.g., `fits₂` and `idx₂`. -/
private structure Layout where
  size : ℕ
  valid : Deg → Prop
  pos : Deg → ℕ
  lt : ∀ {i}, valid i → pos i < size

private def Layout.axis (x : Deg → ℕ) (n : ℕ) : Layout :=
  ⟨n, fun i ↦ x i < n, x, id⟩

private def Layout.stack (A : Layout) (row : Deg → ℕ) (n : ℕ) : Layout :=
  ⟨A.size * n, fun i ↦ A.valid i ∧ row i < n, grid A.size A.pos row,
    fun h ↦ slot_lt (A.lt h.1) h.2⟩

/-- `d` agrees with `c` on degrees in the layout, and is zero outside. -/
private structure Crop (A : Layout) (s : Finset Deg) (c d : Deg → ℤ) : Prop where
  kept : ∀ i ∈ s, A.valid i → c i = d i
  dropped : ∀ i ∈ s, ¬A.valid i → d i = 0

/-- Specification of resize: crop an in-layout representation to output layout.
Also carries an identity flag to optimize resizing higher up. -/
private structure Resize (A B : Layout) (same : Bool) (f : Transform) : Prop where
  eq : same → A = B
  run : ∀ {s c d p}, (∀ i ∈ s, A.valid i) → Crop B s c d → Stores A.size p s c A.pos →
    Stores B.size (f.run p) s d B.pos

variable {same : Bool} {f : Transform}

private theorem Crop.valid {A : Layout} (h : Crop A s c d) {i} (hi : i ∈ s) (ne : d i ≠ 0) :
    A.valid i :=
  by_contra fun hh ↦ ne (h.dropped i hi hh)

private theorem Crop.le {A : Layout} (h : Crop A s c d) : mass s d ≤ mass s c :=
  mass_mono fun i hi ↦ by
    by_cases hv : A.valid i
    · rw [h.kept i hi hv]
    · rw [h.dropped i hi hv, Int.natAbs_zero]
      exact Nat.zero_le _

private theorem Crop.inner {A : Layout} (h : Crop (A.stack row n) s c d)
    {t : Finset Deg} (ht : t ⊆ s) (hr : ∀ i ∈ t, row i < n) : Crop A t c d where
  kept i hi hv := h.kept i (ht hi) ⟨hv, hr i hi⟩
  dropped i hi hn := h.dropped i (ht hi) (fun hv ↦ hn hv.1)

private theorem pad_run (m : ℕ) (h : Stores n p s c col)
    (hp : ∀ i ∈ s, c i ≠ 0 → col i < n) :
    Stores m ((padTop n m).run p) s c col := by
  rw [padTop]
  cases e : Nat.ble m n
  · have le : n ≤ m := le_of_not_ge (by simpa only [← Bool.not_eq_true, Nat.ble_eq] using e)
    have h' := h.pad (m - n) hp
    rw [Nat.add_sub_cancel' le] at h'
    exact h'
  · exact h.truncate (Nat.le_of_ble_eq_true e)

private theorem pad_top {B : Layout} (h : Stores n p s c B.pos) (hp : ∀ i ∈ s, B.pos i < n)
    (hb : ∀ i ∈ s, ¬B.valid i → B.size ≤ B.pos i) (hd : Crop B s c d) :
    Stores B.size ((padTop n B.size).run p) s d B.pos := by
  have raw := pad_run B.size h (fun i hi _ ↦ hp i hi)
  classical
  have sub := filter_subset B.valid s
  refine ((raw.restrict sub ?_).congr
    (fun i hi ↦ hd.kept i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    (fun _ _ _ ↦ rfl)).extend sub ?_
  · exact fun i hi ne ↦ hb i hi (fun ok ↦ ne (mem_filter.mpr ⟨hi, ok⟩))
  · exact fun i hi ne ↦ hd.dropped i hi (fun ok ↦ ne (mem_filter.mpr ⟨hi, ok⟩))

private theorem Resize.axis (x : Deg → ℕ) (n n' : ℕ) :
    Resize (.axis x n) (.axis x n') (Nat.beq n n') (padTop n n') where
  eq h := by rw [Nat.eq_of_beq_eq_true h]
  run hv hd h := pad_top h hv (fun _ _ ↦ not_lt.mp) hd

private theorem slot_high {w r k : ℕ} (col : ℕ) (h : k ≤ r) :
    w * k ≤ slot w col r :=
  (Nat.mul_le_mul_left w h).trans (Nat.le_add_left ..)

private theorem Crop.subset {A : Layout} (h : Crop A s c d)
    {t : Finset Deg} (ht : t ⊆ s) : Crop A t c d :=
  ⟨fun i hi ↦ h.kept i (ht hi), fun i hi ↦ h.dropped i (ht hi)⟩

private theorem Resize.map {A B : Layout} (h : Resize A B same f)
    {n' : ℕ} (hn : n ≤ n')
    (len : Len n)
    (hv : ∀ i ∈ s, (A.stack row n).valid i)
    (hd : Crop (B.stack row n') s c d)
    (hp : Stores (A.size * n) p s c (grid A.size A.pos row)) :
    Stores (B.size * n) ((tree A.size (fun _ ↦ f) (catStride B.size) n).run p)
      s d (grid B.size B.pos row) :=
  stores_map hp len (fun i hi ↦ A.lt (hv i hi).1) (fun i hi ↦ (hv i hi).2)
    (hd.le.trans hp.small) (fun _ hi ne ↦ B.lt (hd.valid hi ne).1)
    (fun ht _ ↦ h.run (fun i hi ↦ (hv i (ht hi)).1)
      (hd.inner ht fun i hi ↦ ((hv i (ht hi)).2).trans_le hn))

private theorem Resize.stack {A B : Layout} (h : Resize A B same f) (row : Deg → ℕ)
    {m : ℕ} (hn : Len n) (hm : Len m) :
    Resize (A.stack row n) (B.stack row m)
      (same && Nat.beq n m)
      (resizeOuter same A.size B.size f n m) where
  eq e := by
    obtain ⟨ab, nm⟩ := (Bool.and_eq_true _ _).mp e
    rw [h.eq ab, Nat.eq_of_beq_eq_true nm]
  run := by
    intro s c d p hv hd hp
    rw [resizeOuter]
    cases e : same
    case true =>
      obtain rfl := h.eq e
      apply pad_top (B := A.stack row m) hp (fun i hi ↦ (A.stack row n).lt (hv i hi)) _ hd
      exact fun i hi hh ↦ slot_high _ (not_lt.mp fun lo ↦ hh ⟨(hv i hi).1, lo⟩)
    let k := min n m
    have kn : k ≤ n := min_le_left ..
    have km : k ≤ m := min_le_right ..
    have kl : Len k := ⟨lt_min hn.1 hm.1, kn.trans hn.2⟩
    let t := {i ∈ s | row i < k}
    have sub : t ⊆ s := filter_subset ..
    have low i (hi : i ∈ t) : row i < k := (mem_filter.mp hi).2
    have high (i) (hi : i ∈ s) (ne : i ∉ t) : k ≤ row i :=
      not_lt.mp fun lt ↦ ne (mem_filter.mpr ⟨hi, lt⟩)
    have h₁ := (hp.truncate (Nat.mul_le_mul_left A.size kn)).restrict sub
      (fun i hi ne ↦ slot_high _ (high i hi ne))
    have h₂ := h.map km kl
      (fun i hi ↦ ⟨(hv i (sub hi)).1, low i hi⟩)
      (hd.subset sub) h₁
    refine (pad_run (B.size * m) h₂ (fun i hi ne ↦
      slot_lt (B.lt (hd.valid (sub hi) ne).1) (low i hi))).extend sub ?_
    exact fun i hi ne ↦ hd.dropped i hi
      (fun ok ↦ (lt_min (hv i hi).2 ok.2).not_ge (high i hi ne))

theorem resizeBits_spec {a b : Box} (ha : a.Good) (hb : b.Good)
    (hp : weight a.size p ≤ productLimit) :
    Stores b.size (resizeBits a b p) {i ∈ terms a | fits b i} (entry a p) (idx b) := by
  let d i := if fits b i then entry a p i else 0
  have h₁ := Resize.axis Deg.m a.m b.m
  have h₂ := h₁.stack Deg.y ha.y hb.y
  have h₃ := h₂.stack Deg.s ha.s hb.s
  have h₄ := h₃.stack Deg.t ha.t hb.t
  have h : Stores b.size (resizeBits a b p) (terms a) d (idx b) := by
    refine h₄.map (row := Deg.h) (le_refl 2) len_two
      (fun _ hi ↦ mem_terms.mp hi) ?_ (stores_terms hp)
    exact ⟨fun _ _ hi ↦ (ite_eq_left (show fits b _ from hi)).symm,
      fun _ _ hi ↦ ite_eq_right (show ¬fits b _ from hi)⟩
  constructor
  · have e := h.rep
    simpa only [serial, d, ite_mul, zero_mul, ← sum_filter] using e
  · have e := h.small
    simpa only [mass, d, apply_ite Int.natAbs, Int.natAbs_zero, ← sum_filter] using e

end Kronecker

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
