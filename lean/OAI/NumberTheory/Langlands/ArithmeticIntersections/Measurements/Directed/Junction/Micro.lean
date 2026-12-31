module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Occupancy states and paths

Part of the directed junction proof of Paper 1.
-/

@[expose] public section

noncomputable section

/-!
## A finite grand canonical bath

Purely combinatorial part of Paper 1 directed junctions.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

structure Micro where
  /-- Minus occupancy. Thus boundary occupancy is `n+1`. -/
  n : ℕ
  /-- Mode radius. -/
  R : ℕ

namespace Micro

variable (m : Micro)

abbrev Slot := Fin (m.n + 2)

def modes := Finset.Icc (-(m.R : ℤ)) m.R

/-- Tag reserve, chosen to cover all arrangements and weights in [-R,R]. -/
def bank : ℤ := (m.n + 3 : ℤ) * m.R

/-- Total weight w with holes at H. Each non-hole occupied with one mode. Tag is
a spectator with multiplicity exponential in its allotted weight. -/
@[ext] structure Cell (H : Finset m.Slot) (w : ℤ) where
  p : m.Slot → ℤ
  tag : ℕ
  mode i : p i ∈ m.modes
  blank i : i ∈ H → p i = 0
  limit : tag < 2 ^ ((m.bank + w - ∑ i, p i).toNat)

theorem zero_mem_modes : 0 ∈ m.modes := by simp [modes]

def allowed (H : Finset m.Slot) (i : m.Slot) : Finset ℤ :=
  if i ∈ H then {0} else m.modes

theorem mem_allowed {H : Finset m.Slot} {i : m.Slot} {a : ℤ} :
    a ∈ m.allowed H i ↔ a ∈ m.modes ∧ (i ∈ H → a = 0) := by
  by_cases hi : i ∈ H
  · simp only [allowed, ↓reduceIte, Finset.mem_singleton, hi, true_implies]
    exact ⟨fun h => ⟨by rw [h]; exact m.zero_mem_modes, h⟩, And.right⟩
  · simp [allowed, hi]

def cellEquiv (H : Finset m.Slot) (w : ℤ) :
    m.Cell H w ≃ Σ p : ∀ i, m.allowed H i, Fin (2 ^ ((m.bank + w - ∑ i, (p i).val).toNat)) where
  toFun x := ⟨fun i => ⟨_, m.mem_allowed.mpr ⟨x.mode i, x.blank i⟩⟩, x.tag, x.limit⟩
  invFun y := ⟨_, _, (fun i => (m.mem_allowed.mp (y.1 i).property).1),
    (fun i => (m.mem_allowed.mp (y.1 i).property).2), y.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (H : Finset m.Slot) (w : ℤ) : Fintype (m.Cell H w) :=
  Fintype.ofEquiv _ (m.cellEquiv H w).symm

/-- Boundary: one slot vacant. -/
abbrev End (w : ℤ) := Σ i : m.Slot, m.Cell {i} w

/-- Intermediate in forward order: full occupancy. -/
abbrev Plus (w : ℤ) := m.Cell ∅ w

/-- Two distinct vacancies, ordered. -/
abbrev Holes := Σ i : m.Slot, ↥(Finset.univ.erase i)

variable {m}

theorem Holes.ne (ij : m.Holes) : ij.1 ≠ ij.2.val := (Finset.mem_erase.mp ij.2.property).1.symm

def holes (i j : m.Slot) (h : i ≠ j) : m.Holes :=
  ⟨i, j, Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩⟩

variable (m)

/-- Intermediate in reverse order: two vacancies. -/
abbrev Minus (w : ℤ) := Σ ij : m.Holes, m.Cell {ij.1, ij.2.val} w

/-- Intermediate in either order. -/
abbrev Mid : Bool → ℤ → Type
  | false => m.Plus
  | true => m.Minus

instance (o : Bool) (w : ℤ) : Fintype (m.Mid o w) :=
  match o with
  | false => inferInstanceAs (Fintype (m.Plus w))
  | true => inferInstanceAs (Fintype (m.Minus w))

end Micro

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Cancellation of occupancy paths for a directed junction
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

namespace Micro

variable {m : Micro} {d a c r : ℤ}

/-- Forward edge (either direction in time): fill vacancy with the weight difference. -/
def Enter (x : m.End d) (z : m.Plus c) : Prop :=
  z.p = x.2.p + Pi.single x.1 (c-d) ∧ z.tag = x.2.tag

/-- First reverse edge: remove a particle giving the second vacancy. -/
def Leave (x : m.End d) (z : m.Minus r) : Prop :=
  z.1.1 = x.1 ∧ z.2.p = x.2.p + Pi.single z.1.2.val (r-d) ∧ z.2.tag = x.2.tag

/-- Second reverse edge: fill the original vacancy. -/
def Return (z : m.Minus r) (y : m.End a) : Prop :=
  z.1.2.val = y.1 ∧ z.2.p = y.2.p + Pi.single z.1.1 (r-a) ∧ z.2.tag = y.2.tag

/-- Canonical outer criterion for the forward path. -/
def Match (x : m.End d) (y : m.End a) (c : ℤ) : Prop :=
  x.2.p + Pi.single x.1 (c-d) = y.2.p + Pi.single y.1 (c-a) ∧
  x.2.tag = y.2.tag

lemma forward_match {x : m.End d} {y : m.End a} {z : m.Plus c}
    (hx : Enter x z) (hy : Enter y z) : Match x y c :=
  ⟨hx.1.symm.trans hy.1, hx.2.symm.trans hy.2⟩

lemma forward_unique {x : m.End d} {z z' : m.Plus c}
    (hx : Enter x z) (hx' : Enter x z') : z = z' :=
  Cell.ext (hx.1.trans hx'.1.symm) (hx.2.trans hx'.2.symm)

lemma blank_end (x : m.End d) : x.2.p x.1 = 0 := x.2.blank _ (Finset.mem_singleton_self _)

private lemma tag_bound (x : m.End d) (i : m.Slot) (c : ℤ) :
    x.2.tag < 2 ^ ((m.bank + c - ∑ j, (x.2.p + Pi.single i (c-d) : m.Slot → ℤ) j).toNat) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [show m.bank + c - ((∑ j, x.2.p j) + (c-d)) = m.bank + d - ∑ j, x.2.p j from by omega]
  exact x.2.limit

lemma Match.forward {x : m.End d} {y : m.End a}
    (h : Match x y c) (hmode : c-d ∈ m.modes) :
    ∃ z : m.Plus c, Enter x z ∧ Enter y z := by
  refine ⟨⟨_, _, ?_, ?_, tag_bound x x.1 c⟩, ⟨rfl, rfl⟩, h⟩
  · intro i
    simp only [Pi.add_apply, Pi.single_apply]
    split
    · subst i
      rwa [blank_end, zero_add]
    · rw [add_zero]
      exact x.2.mode i
  · simp

private lemma rectangle (hr : c+r = d+a) (x : m.End d) (y : m.End a) :
    x.2.p + Pi.single y.1 (r-d) = y.2.p + Pi.single x.1 (r-a) ↔
    x.2.p + Pi.single x.1 (c-d) = y.2.p + Pi.single y.1 (c-a) := by
  rw [show r-d = -(c-a) by omega, show r-a = -(c-d) by omega, Pi.single_neg, Pi.single_neg,
    ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]

lemma reverse_match {x : m.End d} {y : m.End a} {z : m.Minus r}
    (hr : c+r = d+a) (hx : Leave x z) (hy : Return z y) :
    Match x y c ∧ x.1 ≠ y.1 := by
  refine ⟨⟨(rectangle hr x y).mp ?_, hx.2.2.symm.trans hy.2.2⟩, ?_⟩
  · simpa only [hx.1, hy.1] using hx.2.1.symm.trans hy.2.1
  · rw [← hx.1, ← hy.1]
    exact Holes.ne z.1

lemma holes_ext {u v : m.Holes} (h : u.1 = v.1) (g : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨i, j, hj⟩
  rcases v with ⟨i', j', hj'⟩
  change i = i' at h
  change j = j' at g
  subst i' j'
  rfl

lemma reverse_unique {x : m.End d} {y : m.End a} {z z' : m.Minus r}
    (hx : Leave x z) (hy : Return z y) (hx' : Leave x z') (hy' : Return z' y) :
    z = z' := by
  have e := holes_ext (hx.1.trans hx'.1.symm) (hy.1.trans hy'.1.symm)
  rcases z with ⟨ij, z⟩
  rcases z' with ⟨ij', z'⟩
  change ij = ij' at e
  subst ij'
  exact congrArg (Sigma.mk ij) (Cell.ext (hx.2.1.trans hx'.2.1.symm) (hx.2.2.trans hx'.2.2.symm))

lemma Match.reverse {x : m.End d} {y : m.End a}
    (h : Match x y c) (hr : c+r = d+a) (hne : x.1 ≠ y.1) :
    ∃ z : m.Minus r, Leave x z ∧ Return z y := by
  let p : m.Slot → ℤ := x.2.p + Pi.single y.1 (r-d)
  have hp : p = y.2.p + Pi.single x.1 (r-a) := (rectangle hr x y).mpr h.1
  have hi : p x.1 = 0 := by
    rw [show p x.1 = _ from Pi.add_apply .., Pi.single_eq_of_ne hne, add_zero, blank_end]
  have hj : p y.1 = 0 := by
    rw [hp, Pi.add_apply, Pi.single_eq_of_ne hne.symm, add_zero, blank_end]
  refine ⟨⟨holes x.1 y.1 hne, p, _, ?_, ?_, tag_bound x y.1 r⟩, ⟨rfl, rfl, rfl⟩, rfl, hp, h.2⟩
  · intro i
    by_cases e : i = y.1
    · rw [e, hj]
      exact m.zero_mem_modes
    · rw [show p i = _ from Pi.add_apply .., Pi.single_eq_of_ne e, add_zero]
      exact x.2.mode i
  · intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl|h'
    · exact hi
    rw [Finset.mem_singleton.mp h']
    exact hj

/-- Identical boundary weights and states. -/
def Same (x : m.End d) (y : m.End a) : Prop := (⟨d, x⟩ : Σ w, m.End w) = ⟨a, y⟩

lemma same_iff (x y : m.End d) : Same x y ↔ x = y := by simp [Same]

lemma Same.weight {x : m.End d} {y : m.End a} (h : Same x y) : d = a := congrArg Sigma.fst h

lemma same_iff_match (x : m.End d) (y : m.End a) (c : ℤ) :
    Same x y ↔ Match x y c ∧ x.1 = y.1 := by
  constructor
  · intro h
    obtain rfl := h.weight
    obtain rfl := (same_iff ..).mp h
    exact ⟨⟨rfl,rfl⟩, rfl⟩
  · rintro ⟨⟨hp,ht⟩,e⟩
    rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    change i = j at e
    subst j
    change x.p + Pi.single i (c-d) = y.p + Pi.single i (c-a) at hp
    have hc := congrFun hp i
    simp only [Pi.add_apply, Pi.single_eq_same, x.blank _ (Finset.mem_singleton_self _),
      y.blank _ (Finset.mem_singleton_self _)] at hc
    obtain rfl : d = a := by omega
    exact (same_iff ..).mpr (congrArg (Sigma.mk i) (Cell.ext (add_right_cancel hp) ht))

open Classical in
/-- Occupancy path identity, valued in an additive group (later channel maps).
Requires a template for slot insertion and extraction providing the square
identity away from the diagonal and the direct map on it. -/
theorem path_sum {G : Type} [AddCommGroup G]
    (x : m.End d) (y : m.End a) (hr : c+r = d+a) (hm : c-d ∈ m.modes)
    (f : m.Plus c → G) (g : m.Minus r → G) (p q : G)
    (ff : ∀ z, Enter x z → Enter y z → f z = p)
    (fz : ∀ z, ¬ (Enter x z ∧ Enter y z) → f z = 0)
    (gg : ∀ z, Leave x z → Return z y → g z = p)
    (gz : ∀ z, ¬ (Leave x z ∧ Return z y) → g z = 0)
    (diag : x.1 = y.1 → p = q) :
    (∑ z, f z) - ∑ z, g z = if Same x y then q else 0 := by
  have F : ∑ z, f z = if Match x y c then p else 0 := by
    split
    · rename_i h
      obtain ⟨z,hx,hy⟩ := h.forward hm
      rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun _ _ ne =>
        fz _ (fun h => ne (forward_unique h.1 hx)))]
      exact ff z hx hy
    · rename_i h
      exact Finset.sum_eq_zero fun _ _ => fz _ (fun e => h (forward_match e.1 e.2))
  have G' : ∑ z, g z = if Match x y c ∧ x.1 ≠ y.1 then p else 0 := by
    split
    · rename_i h
      obtain ⟨z,hx,hy⟩ := h.1.reverse hr h.2
      rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun _ _ ne =>
        gz _ (fun h => ne (reverse_unique h.1 h.2 hx hy)))]
      exact gg z hx hy
    · rename_i h
      exact Finset.sum_eq_zero fun _ _ => gz _ (fun e => h (reverse_match hr e.1 e.2))
  rw [F, G']
  simp only [same_iff_match x y c]
  by_cases h : Match x y c
  · by_cases e : x.1 = y.1
    · simp [h,e,diag e]
    · simp [h,e]
  · simp [h]

end Micro

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Exactly dyadic profiles of the occupancy bath
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

namespace Micro

variable (m : Micro)

def Z : ℝ := ∑ i : m.modes, (2:ℝ) ^ (-i.val)

theorem two_pow_le_Z : (2:ℝ) ^ m.R ≤ m.Z := by
  let j : m.modes := ⟨-(m.R:ℤ), Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  calc
    _ = (2:ℝ) ^ (-j.val) := by simp [j]
    _ ≤ m.Z := Finset.single_le_sum (f := fun i : m.modes => (2:ℝ) ^ (-i.val))
      (fun _ _ => zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _) (Finset.mem_univ j)

theorem Z_pos : 0 < m.Z := lt_of_lt_of_le (by positivity) m.two_pow_le_Z

private lemma zpow_two_sum {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    (2:ℝ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (2:ℝ) ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ih]

variable {m} {w : ℤ}

private lemma fund {H : Finset m.Slot} (hw : -(m.R:ℤ) ≤ w) (p : ∀ i, m.allowed H i) :
    0 ≤ m.bank + w - ∑ i, (p i).val := by
  have h : (∑ i, (p i).val) ≤ ∑ _i : m.Slot, (m.R:ℤ) :=
    Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (m.mem_allowed.mp (p i).property).1).2
  simp [Slot] at h
  unfold bank
  linarith

private lemma allowed_sum (H : Finset m.Slot) (i : m.Slot) :
    (∑ k : m.allowed H i, (2:ℝ) ^ (-k.val)) = if i ∈ Hᶜ then m.Z else 1 := by
  unfold Z
  simp only [Finset.sum_coe_sort _ (fun k : ℤ => (2:ℝ) ^ (-k)), Finset.mem_compl]
  by_cases h : i ∈ H <;> simp [h, allowed]

theorem card_cell (H : Finset m.Slot) (hw : -(m.R:ℤ) ≤ w) :
    (Fintype.card (m.Cell H w) : ℝ) =
      2 ^ (m.bank + w) * m.Z ^ (m.n+2 - H.card) := by
  calc
    _ = 2 ^ (m.bank + w) *
        ∏ i : m.Slot, ∑ k : m.allowed H i, (2:ℝ) ^ (-k.val) := by
      rw [Fintype.card_congr (m.cellEquiv H w), Fintype.card_sigma, Nat.cast_sum,
        Fintype.prod_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        Int.toNat_of_nonneg (fund hw p), sub_eq_add_neg, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
        ← Finset.sum_neg_distrib, zpow_two_sum]
    _ = _ := by
      simp only [allowed_sum]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_compl]
      simp only [Slot, Fintype.card_fin]

variable (m)

lemma card_holes : Fintype.card m.Holes = (m.n+2) * (m.n+1) := by
  rw [show Fintype.card m.Holes = ∑ _i : m.Slot, (m.n+1) from ?_]
  · simp [Slot]
  · unfold Holes
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [Slot]

/-- Occupancy for either boundary (`none`) or a middle bath. -/
abbrev State : Option Bool → ℤ → Type
  | none => m.End
  | some o => m.Mid o

instance (k : Option Bool) (w) : Fintype (m.State k w) :=
  match k with
  | none => inferInstanceAs (Fintype (m.End w))
  | some o => inferInstanceAs (Fintype (m.Mid o w))

def coeff : Option Bool → ℝ
  | none => (m.n+2) * m.Z ^ (m.n+1)
  | some false => m.Z ^ (m.n+2)
  | some true => (m.n+2) * (m.n+1) * m.Z ^ m.n

theorem coeff_pos (k) : 0 < m.coeff k := by
  have := m.Z_pos
  rcases k with _|(_|_) <;> unfold coeff <;> positivity

theorem card_state (k) (hw : -(m.R:ℤ) ≤ w) :
    (Fintype.card (m.State k w) : ℝ) = 2 ^ (m.bank+w) * m.coeff k := by
  rcases k with _|(_|_)
  · change (Fintype.card (Σ i : m.Slot, m.Cell {i} w) : ℝ) = _
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp only [card_cell _ hw, Finset.card_singleton, Nat.reduceSubDiff, coeff,
      Finset.sum_const, Finset.card_univ]
    simp only [Slot, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  · change (Fintype.card (m.Cell ∅ w) : ℝ) = _
    rw [card_cell _ hw, Finset.card_empty, Nat.sub_zero]; rfl
  · have h (ij : m.Holes) : ({ij.1, ij.2.val} : Finset m.Slot).card = 2 :=
      Finset.card_pair (Holes.ne ij)
    change (Fintype.card (Σ ij : m.Holes, m.Cell {ij.1, ij.2.val} w) : ℝ) = _
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp only [card_cell _ hw, h, Nat.add_sub_cancel, coeff, Finset.sum_const,
      Finset.card_univ, card_holes, nsmul_eq_mul]
    push_cast
    ring

/-- Exact dyadic blocks. -/
theorem equiv_exists (k) (hw : -(m.R:ℤ) ≤ w) (b : ℕ)
    (u : ℤ) (hu : w + b = u) :
    Nonempty (Fin (2^b) × m.State k w ≃ m.State k u) := by
  apply Fintype.card_eq.mp
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, card_state _ _ hw,
    card_state _ _ (show -(m.R:ℤ) ≤ u by omega),
    show m.bank + u = b + (m.bank + w) by omega,
    zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) (b:ℤ), zpow_natCast, mul_assoc]

end Micro

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
