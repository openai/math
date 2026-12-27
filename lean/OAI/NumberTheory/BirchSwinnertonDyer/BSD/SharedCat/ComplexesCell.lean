module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Cellular complexes on preorders

A `Cell ι` equips the elements of a preorder with a degree and incidence numbers
whose square is zero. We require finite incidence into each cell (so use row-finite
matrices in the case of infinitely many cells).

Examples used throughout the project:
* simplex (face complexes as in P3),
* Koszul cubes (slots for lists of cuts),
* the multi-Čech complex in P2.

Any diagram on `ι` in an additive category with the required products gives a complex,
via this incidence differential. If the diagram takes values in complexes we can totalize.
See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain` and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

/-- Incidence numbers on a graded preorder. -/
@[ext] structure Cell (ι : Type*) [Preorder ι] where
  /-- Cellular degree. -/
  deg : ι → ℤ
  /-- Incidence number `inc i j` for differential from `i` to `j`. -/
  inc : ι → ι → ℤ
  le : ∀ {i j}, inc i j ≠ 0 → i ≤ j
  step : ∀ {i j}, inc i j ≠ 0 → deg i + 1 = deg j
  finite : ∀ j, {i | inc i j ≠ 0}.Finite
  sq : ∀ i k, ∑ᶠ j, inc i j * inc j k = 0

namespace Cell

variable {ι : Type*} [Preorder ι] (c : Cell ι)

/-- Cells incident into j. -/
def faces (j : ι) : Finset ι := (c.finite j).toFinset

@[simp] lemma mem_faces {i j} : i ∈ c.faces j ↔ c.inc i j ≠ 0 := by simp [faces]

lemma inc_eq_zero {i j} (h : ¬ i ≤ j) : c.inc i j = 0 :=
  not_ne_iff.mp fun h' => h (c.le h')

@[simp] lemma inc_self (i) : c.inc i i = 0 := by
  by_contra h
  have := c.step h
  omega

lemma sum_inc_mul_inc (i k) (s : Finset ι) (hs : c.faces k ⊆ s) :
    ∑ j ∈ s, c.inc i j * c.inc j k = 0 := by
  rw [← finsum_eq_sum_of_support_subset _ ?_, c.sq]
  intro j hj
  exact hs (c.mem_faces.mpr (right_ne_zero_of_mul hj))

variable {κ : Type*}

/-- Summing along an embedded subset containing the support. -/
lemma finsum_emb {A B M : Type*} [AddCommMonoid M]
    (f : B → M) (e : A → B) (he : Function.Injective e)
    (hf : ∀ b, f b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ a, f (e a) = ∑ᶠ b, f b := by
  rw [← finsum_mem_range he]
  apply finsum_congr
  intro b
  by_cases h : f b = 0
  · simp [h]
  · simp [hf b h]

/-- Pull back along an order embedding. -/
@[simps]
def pull [Preorder κ] (e : κ ↪o ι) (he : (Set.range e).OrdConnected) : Cell κ where
  deg i := c.deg (e i)
  inc i j := c.inc (e i) (e j)
  le h := e.le_iff_le.mp (c.le h)
  step h := c.step h
  finite j := (c.finite (e j)).preimage e.injective.injOn
  sq i k := by
    refine Eq.trans (finsum_emb (fun j => c.inc (e i) j * c.inc j (e k)) e e.injective ?_)
      (c.sq _ _)
    intro j h
    exact he.out ⟨_, rfl⟩ ⟨_, rfl⟩
      ⟨c.le (left_ne_zero_of_mul h), c.le (right_ne_zero_of_mul h)⟩

/-- Restrict to a convex subset. -/
@[simps!]
def restrict (s : Set ι) (h : s.OrdConnected) : Cell s :=
  c.pull (.subtype (· ∈ s)) (by simpa using h)

/-- Shift degrees by an offset (without changing incidence signs). -/
@[simps]
def offset (k : ℤ) : Cell ι where
  deg i := c.deg i + k
  inc := c.inc
  le := c.le
  step h := by rw [add_right_comm, c.step h]
  finite := c.finite
  sq := c.sq

/-- Reverse all arrows and degrees on finitely many cells. -/
def dual [Finite ι] : Cell ιᵒᵈ where
  deg i := -c.deg (OrderDual.ofDual i)
  inc i j := c.inc (OrderDual.ofDual j) (OrderDual.ofDual i)
  le h := c.le h
  step h := by have := c.step h; omega
  finite _ := Set.toFinite _
  sq i k := by
    refine Eq.trans (finsum_eq_of_bijective OrderDual.ofDual OrderDual.ofDual.bijective ?_)
      (c.sq (OrderDual.ofDual k) (OrderDual.ofDual i))
    intro; exact mul_comm _ _

@[simp] lemma dual_deg [Finite ι] (i : ιᵒᵈ) : c.dual.deg i = -c.deg (OrderDual.ofDual i) := rfl
@[simp] lemma dual_inc [Finite ι] (i j : ιᵒᵈ) :
    c.dual.inc i j = c.inc (OrderDual.ofDual j) (OrderDual.ofDual i) := rfl

/-- Change orientations by signs. -/
@[simps]
def reorient (ε : ι → ℤˣ) : Cell ι where
  deg := c.deg
  inc i j := (ε i : ℤ) * c.inc i j * ((ε j)⁻¹ : ℤˣ)
  le h := c.le (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  step h := c.step (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  finite j := (c.finite j).subset fun _ h => right_ne_zero_of_mul (left_ne_zero_of_mul h)
  sq i k := by
    have h := c.sq i k
    calc
      _ = (ε i : ℤ) * (∑ᶠ j, c.inc i j * c.inc j k) * ((ε k)⁻¹ : ℤˣ) := by
        rw [mul_finsum, finsum_mul]
        apply finsum_congr
        intro j
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-! Pulling cells back under local isomorphisms of preorders. -/

open Classical in
/-- Pull back under a map inducing bijections on closed intervals. -/
def localPull [Preorder κ] [Finite κ] (e : κ → ι)
    (he : ∀ i k, i ≤ k → Set.BijOn e (Set.Icc i k) (Set.Icc (e i) (e k))) : Cell κ where
  deg i := c.deg (e i)
  inc i j := if i ≤ j then c.inc (e i) (e j) else 0
  le := by intros; split_ifs at * <;> simp_all
  step := by
    intro i j h
    split_ifs at h
    · exact c.step h
    · contradiction
  finite _ := Set.toFinite _
  sq i k := by
    calc
      _ = ∑ᶠ j ∈ Set.Icc i k, c.inc (e i) (e j) * c.inc (e j) (e k) := by
        apply finsum_congr
        intro j
        by_cases hij : i ≤ j <;> by_cases hjk : j ≤ k <;> simp [*, Set.mem_Icc]
      _ = 0 := by
        by_cases hik : i ≤ k
        · rw [← finsum_mem_image (f := fun j => c.inc (e i) j * c.inc j (e k)) (he i k hik).injOn,
            (he i k hik).image_eq]
          refine Eq.trans ?_ (c.sq (e i) (e k))
          apply finsum_congr
          intro j
          by_cases hj : c.inc (e i) j * c.inc j (e k) = 0
          · simp [hj]
          · simp [Set.mem_Icc, c.le (left_ne_zero_of_mul hj), c.le (right_ne_zero_of_mul hj)]
        · rw [Set.Icc_eq_empty hik]; simp

end Cell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
