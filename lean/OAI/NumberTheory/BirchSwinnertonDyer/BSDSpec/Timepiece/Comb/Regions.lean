module
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Profile

/-!
Some zones useful in the comb geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical


open BSD.P3.Radial
variable {I J K : Type}

/-- Restriction on coordinate space. -/
def restrict (e : I ↪ J) : (J → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_eq (e : I ↪ J) (x : J → ℝ) : restrict e x = x ∘ e := rfl

@[simp] lemma restrict_apply (e : I ↪ J) (x : J → ℝ) (i) :
    restrict e x i = x (e i) := rfl

lemma pull_restrict_trans (e : I ↪ J) (f : J ↪ K) (s : Zone I) :
    s.pull (restrict (e.trans f)) = (s.pull (restrict e)).pull (restrict f) := rfl

lemma pull_high (f : Form I) (t : ℝ) (g : (J → ℝ) →ₗ[ℝ] (I → ℝ)) :
    (high f t).pull g = high (f.comp g) t := rfl

lemma pull_slab (f : Form I) (a b : ℝ) (g : (J → ℝ) →ₗ[ℝ] (I → ℝ)) :
    (slab f a b).pull g = slab (f.comp g) a b := rfl

lemma ax_comp_restrict (i : I) (e : I ↪ J) :
    (ax i).comp (restrict e) = ax (e i) := rfl

variable [Fintype I]

/-- Half open box. -/
def rect (a b : I → ℝ) : Zone I :=
  Finset.univ.inf fun i => slab (ax i) (a i) (b i)


@[simp] lemma mem_rect {x a b : I → ℝ} :
    x ∈ rect a b ↔ ∀ i, x i ∈ Set.Ico (a i) (b i) := by simp [rect]

lemma bdd_rect (a b : I → ℝ) : (rect a b).Bdd :=
  fun i => ⟨_, _, fun _ h => mem_rect.mp h i⟩

lemma rect_le_slab (a b : I → ℝ) (i) : rect a b ≤ slab (ax i) (a i) (b i) :=
  fun _ h => mem_slab.mpr (mem_rect.mp h i)

/-- Box with total replacing coordinate r. -/
def window (r : I) (a b : I → ℝ) : Zone I :=
  slab total (a r) (b r) ⊓
  (Finset.univ.erase r).inf (fun i => slab (ax i) (a i) (b i))

@[simp] lemma mem_window {r : I} {x a b : I → ℝ} :
    x ∈ window r a b ↔
      total x ∈ Set.Ico (a r) (b r) ∧ ∀ i ≠ r, x i ∈ Set.Ico (a i) (b i) := by
  simp [window]

lemma window_le_total (r : I) (a b : I → ℝ) :
    window r a b ≤ slab total (a r) (b r) := inf_le_left

lemma window_le_slab {r : I} (a b : I → ℝ) {i} (h : i ≠ r) :
    window r a b ≤ slab (ax i) (a i) (b i) :=
  fun _ hx => mem_slab.mpr ((mem_window.mp hx).2 _ h)


lemma bdd_window (r : I) (a b : I → ℝ) : (window r a b).Bdd := by
  intro i
  by_cases h : i = r
  · subst i
    let s := Finset.univ.erase r
    refine ⟨a r - ∑ i ∈ s, b i, b r - ∑ i ∈ s, a i, ?_⟩
    intro x hx
    obtain ⟨⟨hl, hu⟩, hi⟩ := mem_window.mp hx
    have lo : ∑ i ∈ s, a i ≤ ∑ i ∈ s, x i :=
      Finset.sum_le_sum (fun _ h => (hi _ (Finset.mem_erase.mp h).1).1)
    have hi' : ∑ i ∈ s, x i ≤ ∑ i ∈ s, b i :=
      Finset.sum_le_sum (fun _ h => (hi _ (Finset.mem_erase.mp h).1).2.le)
    have tx : x r + ∑ i ∈ s, x i = total x := by
      rw [total_apply]
      exact Finset.add_sum_erase _ _ (Finset.mem_univ _)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨_, _, fun _ hx => (mem_window.mp hx).2 _ h⟩

/-- Cell with side lengths c and integer indices m. -/
def cell (c : I → ℝ) (m : Cell I) : Zone I :=
  rect (fun i => m i * c i) (fun i => ((m i : ℝ) + 1) * c i)

@[simp] lemma mem_cell {c x : I → ℝ} {m : Cell I} :
    x ∈ cell c m ↔ ∀ i, x i ∈ Set.Ico (m i * c i) (((m i : ℝ) + 1) * c i) := mem_rect

lemma bdd_cell (c : I → ℝ) (m) : (cell c m).Bdd := bdd_rect _ _


omit [Fintype I] in
/-- Cell containing a given exponent point. -/
def address (c x : I → ℝ) : Cell I := fun i => ⌊x i / c i⌋

variable {c : I → ℝ} (hc : ∀ i, 0 < c i)
include hc

lemma mem_cell_iff_address {x : I → ℝ} {m : Cell I} :
    x ∈ cell c m ↔ address c x = m := by
  rw [mem_cell, funext_iff]
  apply forall_congr'
  intro i
  simp [address, Int.floor_eq_iff, le_div_iff₀ (hc i), div_lt_iff₀ (hc i)]

lemma mem_cell_address (x : I → ℝ) : x ∈ cell c (address c x) :=
  (mem_cell_iff_address hc).mpr rfl

lemma cell_disjoint {m n} (h : m ≠ n) : Disjoint (cell c m) (cell c n) :=
  fun _ h₁ h₂ _ hx => (h (((mem_cell_iff_address hc).mp (h₁ hx)).symm.trans
    ((mem_cell_iff_address hc).mp (h₂ hx)))).elim

omit [Fintype I] in
lemma address_mono : Monotone (address c) :=
  fun _ _ h i => Int.floor_mono (div_le_div_of_nonneg_right (h i) (hc i).le)

omit hc

/-- Cells meeting a zone. -/
def cells (c : I → ℝ) (s : Zone I) : Set (Cell I) :=
  {m | ∃ x ∈ s, x ∈ cell c m}

lemma mem_cells {m : Cell I} {s : Zone I} : m ∈ cells c s ↔ ∃ x ∈ s, x ∈ cell c m := .rfl

include hc

lemma address_mem_cells {s : Zone I} {x} (hx : x ∈ s) : address c x ∈ cells c s :=
  ⟨x, hx, mem_cell_address hc x⟩

lemma finite_cells {s : Zone I} (hs : s.Bdd) : (cells c s).Finite := by
  choose a b h using hs
  apply (Set.finite_Icc (address c a) (address c b)).subset
  rintro m ⟨x, hx, hm⟩
  rw [← (mem_cell_iff_address hc).mp hm]
  exact ⟨address_mono hc (fun i => (h i x hx).1), address_mono hc (fun i => (h i x hx).2.le)⟩

lemma cells_finset {s : Zone I} (hs : s.Bdd) : ∃ S : Finset (Cell I), cells c s ⊆ S :=
  ⟨(finite_cells hc hs).toFinset, (finite_cells hc hs).coe_toFinset.ge⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
