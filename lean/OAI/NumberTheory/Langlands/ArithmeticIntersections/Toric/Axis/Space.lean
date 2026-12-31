module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Masks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Format

/-!
# Polynomial monomial axes at factorial scale

There are `g` axes of lengths scaling like `a i`. Width limits of interest
do not depend on these multiplicities; instead lengths contribute to rank.
Lengths and shifts are additive in the eventual sense. A zero axis length
still uses one coordinate, of negligible rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis

open Combinatorics.Langlands
open Filter Topology _root_.NumberField LinearAlgebra.Langlands.BinaryJet

abbrev Vec (g : ℕ) := Fin g → ℝ
abbrev Mark (g : ℕ) := Fin g → Apple

variable {g : ℕ}

def Pos (a : Vec g) : Prop := ∀ i, 0 < a i

lemma Pos.le {a : Vec g} (h : Pos a) : 0 ≤ a := fun i => (h i).le

def Over (F : LField) (P : Mark g) : Prop := ∀ i, (P i).Over F

def zeroMark : Mark g := fun _ => .origin

lemma zeroMark_over (F : LField) : Over F (zeroMark : Mark g) := fun _ => Apple.over_origin

abbrev U := UFrame.omega

lemma growth : Tendsto (fun n => (n.factorial : ℝ)) U.f atTop :=
  (OrdFrame.single _ UFrame.omega_le_atTop).tends

def frame (g : ℕ) : OrdFrame where
  U := U
  free := UFrame.omega_le_atTop
  M n := ⟨n.factorial ^ g, pow_pos n.factorial_pos _⟩
  small := by
    have h : Tendsto (fun n => Real.log n.factorial / n.factorial) U.f (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp growth
    change Tendsto (fun n => Real.log ↑(Nat.factorial n ^ g : ℕ) / n.factorial) _ _
    simpa [Real.log_pow, mul_div_assoc] using h.const_mul (g:ℝ)

/-! ## Lengths -/

def tick (n) (x : ℝ) := scaledNat n (max x 0)

def deg (n) (x : ℝ) := tick n x - 1

variable {x y : ℝ}

@[simp] lemma tick_zero (n) : tick n 0 = 0 := by simp [tick]

lemma tick_limit (hx : 0 ≤ x) :
    Tendsto (fun n => (tick n x : ℝ) / n.factorial) U.f (𝓝 x) := by
  simp only [tick, max_eq_left hx]
  exact (tendsto_scaledNat hx).mono_left UFrame.omega_le_atTop

lemma deg_eq (hx : 0 < x) : ∀ᶠ n in U.f, deg n x + 1 = tick n x := by
  filter_upwards [(tick_limit hx.le).eventually (lt_mem_nhds hx)] with n hn
  suffices 0 < tick n x by unfold deg; omega
  by_contra! h
  change 0 < (tick n x : ℝ) / _ at hn
  simp [Nat.eq_zero_of_le_zero h] at hn

lemma len_limit (x) :
    Tendsto (fun n => (deg n x + 1 : ℝ) / n.factorial) U.f (𝓝 (max x 0)) := by
  rcases le_or_gt x 0 with h|h
  · simpa [deg, tick, h] using (tendsto_const_nhds (x := (1:ℝ))).div_atTop growth
  rw [max_eq_left h.le]
  refine (tick_limit h.le).congr' ?_
  filter_upwards [deg_eq h] with n hn
  simp [← hn]

lemma deg_limit (hx : 0 ≤ x) :
    Tendsto (fun n => (deg n x : ℝ) / n.factorial) U.f (𝓝 x) := by
  simpa [add_div, hx] using
    (len_limit x).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop growth)

lemma tick_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ n in U.f, tick n (x+y) = tick n x + tick n y := by
  simp only [tick, max_eq_left (add_nonneg hx hy), max_eq_left hx, max_eq_left hy]
  exact UFrame.omega_le_atTop (eventually_scaledNat_add hx hy)

lemma tick_sum {α : Type} {x : α → ℝ} (hx : 0 ≤ x) (s : Finset α) :
    ∀ᶠ n in U.f, tick n (∑ i ∈ s, x i) = ∑ i ∈ s, tick n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    filter_upwards [ih, tick_add (hx i) (Finset.sum_nonneg (s := s) (fun i _ => hx i))]
      with n hn h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h, hn]

lemma tick_le (hx : 0 ≤ x) (h : x ≤ y) : ∀ᶠ n in U.f, tick n x ≤ tick n y := by
  filter_upwards [tick_add hx (sub_nonneg.mpr h)] with n hn
  rw [add_sub_cancel] at hn
  omega

lemma deg_le (hx : 0 ≤ x) (h : x ≤ y) : ∀ᶠ n in U.f, deg n x ≤ deg n y :=
  (tick_le hx h).mono fun _ hn => Nat.sub_le_sub_right hn _

lemma deg_shift {l : ℝ} (hl : 0 ≤ l) (hx : 0 < x) (h : l+x ≤ y) :
    ∀ᶠ n in U.f, tick n l + deg n x ≤ deg n y := by
  have h' : 0 < l+x := by linarith
  filter_upwards [tick_add hl hx.le, tick_le h'.le h, deg_eq hx, deg_eq (h'.trans_le h)]
  intros; omega

/-! ## Axes -/

abbrev Slot (a : Vec g) (n) := ∀ i, I (deg n (a i))

def area (a : Vec g) := ∏ i, max (a i) 0

@[implicit_reducible]
def axes (a : Vec g) : (frame g).Axes where
  ι := Slot a
  ρ := area a
  tends := by
    refine (tendsto_finsetProd Finset.univ (fun i _ => len_limit (a i))).congr (fun n => ?_)
    change _ = Nat.card (Slot a n) / (↑(n.factorial ^ g : ℕ) : ℝ)
    simp [Finset.prod_div_distrib, Slot, Nat.card_eq_fintype_card, I]

variable {a b l : Vec g}

lemma area_eq (ha : 0 ≤ a) : area a = ∏ i, a i :=
  Finset.prod_congr rfl fun i _ => max_eq_left (ha i)

lemma area_pos (ha : Pos a) : 0 < area a := by
  rw [area_eq ha.le]
  exact Finset.prod_pos fun i _ => ha i

lemma area_mul (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area (a*b) = area a * area b := by
  rw [area_eq (a := a*b) (fun i => mul_nonneg (ha i) (hb i)), area_eq ha, area_eq hb]
  exact Finset.prod_mul_distrib

lemma fit (hl : 0 ≤ l) (ha : Pos a) (h : l+a ≤ b) :
    ∀ᶠ n in U.f, ∀ i, tick n (l i) + deg n (a i) ≤ deg n (b i) :=
  eventually_all.mpr (fun i => deg_shift (hl i) (ha i) (h i))

lemma sub (ha : 0 ≤ a) (h : a ≤ b) :
    ∀ᶠ n in U.f, ∀ i, deg n (a i) ≤ deg n (b i) :=
  eventually_all.mpr (fun i => deg_le (ha i) (h i))

/-! ## Coordinate windows -/

open scoped Matrix

/-- The scalar coefficient matrix for inclusion of a sub-window, starting
at the shifts l, in a larger window. -/
def ins (R : Type) [CommRing R] (a b l : Vec g) (n) : Matrix (Slot b n) (Slot a n) R :=
  kron fun i => pad R _ _ (tick n (l i))

def In {n : ℕ} (y : Slot a n) (b l : Vec g) : Prop :=
  ∀ i, (y i).val ∈ Set.Icc (tick n (l i)) (tick n (l i)+deg n (b i))

variable {R : Type} [CommRing R] {n : ℕ}

def Low (y : Slot a n) (b : Vec g) : Prop := ∀ i, (y i).val ≤ deg n (b i)

lemma in_zero_iff {y : Slot a n} : In y b 0 ↔ Low y b := by simp [In, Low]

lemma ins_self (a : Vec g) : ins R a a 0 n = 1 := by
  simp [ins, pad_self, kron_one]

lemma ins_comp {c p : Vec g} (hl : 0 ≤ l) (hp : 0 ≤ p) (hc : Pos c) (h : p+c ≤ b)
    (a : Vec g) :
    ∀ᶠ n in U.f, ins R b c p n * ins R a b l n = ins R a c (l+p) n := by
  filter_upwards [fit hp hc h, eventually_all.mpr (fun i => tick_add (hl i) (hp i))]
    with n hn e
  simp_rw [ins, ← kron_mul, pad_pad (hn _), Pi.add_apply, e]

lemma ins_rows (h : ∀ i, tick n (l i) + deg n (b i) ≤ deg n (a i)) :
    ins R a b l n * (ins R a b l n)ᵀ = 1 := by
  simp_rw [ins, ← kron_transpose, ← kron_mul, pad_transpose (h _), kron_one]

lemma ins_nonzero {x y} (h : ins R a b l n x y ≠ 0) (i) :
    tick n (l i) + (x i).val = (y i).val := by
  have := kron_nonzero h i
  exact Classical.byContradiction (fun e => this (ite_eq_right e))

set_option backward.isDefEq.respectTransparency.types false in
lemma ins_one {x : Slot b n} {y : Slot a n}
    (h : ∀ i, tick n (l i) + (x i).val = (y i).val) :
    ins R a b l n x y = 1 := by
  simp [ins, kron_apply, pad, h]

lemma ins_in {x y} (h : ins R a b l n x y ≠ 0) : In y b l := by
  intro i
  rw [← ins_nonzero h i]
  have := (x i).isLt
  constructor <;> omega

set_option backward.isDefEq.respectTransparency.types false in
open Classical in
lemma ins_cols (a b l : Vec g) :
    (ins R a b l n)ᵀ * ins R a b l n =
      Matrix.diagonal (fun y => if In y b l then 1 else 0) := by
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases e : i = j; swap
  · rw [Matrix.diagonal_apply_ne _ e]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h : ins R a b l n x i = 0
    · rw [h, zero_mul]
    by_cases h' : ins R a b l n x j = 0
    · rw [h', mul_zero]
    exact (e (funext (fun k => Fin.ext ((ins_nonzero h k).symm.trans (ins_nonzero h' k))))).elim
  subst j
  rw [Matrix.diagonal_apply_eq]
  split_ifs with h
  · let x : Slot b n := fun k => ⟨(i k).val - tick n (l k), by have := (h k).2; omega⟩
    have hx k : tick n (l k) + (x k).val = (i k).val := Nat.add_sub_of_le (h k).1
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _), ins_one hx, one_mul]
    intro y _ ne
    suffices ins R a b l n y i = 0 by rw [this, zero_mul]
    by_contra h
    exact ne (funext fun k => Fin.ext (add_left_cancel ((ins_nonzero h k).trans (hx k).symm)))
  · exact Finset.sum_eq_zero fun x _ => by
      rw [not_ne_iff.mp (mt ins_in h), zero_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
