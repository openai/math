module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Space

/-!
# Tensor Taylor matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open Filter _root_.NumberField LinearAlgebra.Langlands.BinaryJet
open scoped Matrix

variable {g : ℕ} (F : LField)

def T (P : Mark g) (a : Vec g) (n) : Matrix (Slot a n) (Slot a n) (𝓞 F) :=
  kron (fun i => mat F (P i) _)

def D (P : Mark g) (a : Vec g) (n) : Matrix (Slot a n) (Slot a n) (𝓞 F) :=
  kron (fun i => back F (P i) _)

def rows (P : Mark g) (a b : Vec g) (n) :=
  ins (𝓞 F) a b 0 n * T F P a n

open Classical in
def short (P : Apple) (m d) :=
  if P = .origin then row F .origin m d else grad F P m d

def jets (P : Mark g) (a b : Vec g) (n) : Matrix (Slot b n) (Slot a n) (𝓞 F) :=
  kron (fun i => short F (P i) _ _)

variable {F} {P Q : Mark g} {a b : Vec g} {n : ℕ}

lemma TD (h : Over F P) : T F P a n * D F P a n = 1 := by
  simp_rw [T, D, ← kron_mul, mat_back (h _), kron_one]

lemma DT (h : Over F P) : D F P a n * T F P a n = 1 :=
  mul_eq_one_comm.mp (TD h)

def Classic (P : Mark g) := ∀ i, (P i).Classic

lemma masks_T (h : Over F P) (cl : Classic P) : Masks (T F P a n) (D F P a n) :=
  masks h cl _

lemma T_zeroMark : T F zeroMark a n = 1 := by
  simp [T, zeroMark, mat_origin, kron_one]

lemma D_zeroMark : D F zeroMark a n = 1 := by
  simpa [T_zeroMark] using DT (a := a) (n := n) (zeroMark_over F)

lemma rows_full : rows F P a a n = T F P a n := by rw [rows, ins_self, Matrix.one_mul]

lemma rows_eq : rows F P a b n = kron (fun i => row F (P i) _ _) := by
  simp [rows, T, ins, ← kron_mul, row]

lemma rows_D (h : Over F P) :
    rows F P a b n * D F P a n = ins (𝓞 F) a b 0 n := by
  rw [rows, Matrix.mul_assoc, TD h, Matrix.mul_one]

/-! ### Right inverses -/

def Rich (v : FinPlace F) (r : ℝ) {α β : Type} [DecidableEq α] [Fintype β]
    (A : Matrix α β (𝓞 F)) : Prop :=
  ∃ (z : 𝓞 F) (B : Matrix β α (𝓞 F)), A * B = z • 1 ∧ r ≤ v.toPlace.abv z

variable {v : FinPlace F}

lemma Rich.of_mul {α β : Type} [DecidableEq α] [Fintype β]
    {A : Matrix α β (𝓞 F)} {r} {B : Matrix β α (𝓞 F)}
    (h : A * B = 1) (hr : r ≤ 1) : Rich v r A :=
  ⟨1, B, by rw [h, one_smul], by simpa⟩

lemma rows_rich (h : Over F P) (hb : 0 ≤ b) (hle : b ≤ a) :
    ∀ᶠ n in U.f, Rich v 1 (rows F P a b n) := by
  filter_upwards [sub hb hle] with n hn
  refine Rich.of_mul (B := D F P a n * (ins (𝓞 F) a b 0 n)ᵀ) ?_ le_rfl
  rw [← Matrix.mul_assoc, rows_D h, ins_rows (by simpa)]

lemma rich_kron {α β : Fin g → Type} [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)]
    {A : ∀ i, Matrix (α i) (β i) (𝓞 F)} {r : Fin g → ℝ}
    (hr : 0 ≤ r) (h : ∀ i, Rich v (r i) (A i)) :
    Rich v (∏ i, r i) (kron A) := by
  choose z B hmul hz using h
  refine ⟨∏ i, z i, kron B, ?_, ?_⟩
  · rw [← kron_mul, ← kron_one]
    ext x y : 1
    simp [hmul, kron_apply, Finset.prod_mul_distrib]
  · simp only [map_prod]
    exact Finset.prod_le_prod₀ (fun i _ => hr i) (fun i _ => hz i)

private lemma short_rich {P : Apple} (h : P.Over F) {m d : ℕ} (hm : m ≤ d) :
    Rich v (1 / (d+1:ℝ)) (short F P m d) := by
  unfold short
  split
  · obtain ⟨_, he⟩ := row_inv (F := F) Apple.over_origin hm
    exact Rich.of_mul he (one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by simp))
  · exact grad_inv v h hm

lemma jets_rich (h : Over F P) (hb : 0 ≤ b) (hle : b ≤ a) :
    ∀ᶠ n in U.f, Rich v (1 / Fintype.card (Slot a n)) (jets F P a b n) := by
  filter_upwards [sub hb hle] with n hn
  have := rich_kron (v := v) (by intro i; simp; positivity)
    (fun i => short_rich (h i) (hn i))
  simpa [jets, Finset.prod_div_distrib, Slot, I] using this

/-! ### Support in a prefix -/

/-- Row support in a Taylor tile. Degree vector d is specified through
the corresponding length parameter b. -/
def On {α : Type} (P : Mark g) (b : Vec g) (A : Matrix α (Slot a n) (𝓞 F)) : Prop :=
  ∀ x y, (A * D F P a n) x y ≠ 0 → Low y b

lemma rows_on (h : Over F P) : On P b (rows F P a b n) := by
  intro x y hn
  rw [rows_D h] at hn
  exact in_zero_iff.mp (ins_in hn)

lemma On.eq {α : Type} {A : Matrix α (Slot a n) (𝓞 F)}
    (h : On P b A) (hp : Over F P) :
    A * D F P a n * (ins (𝓞 F) a b 0 n)ᵀ * rows F P a b n = A := by
  classical
  have e : A * D F P a n * (ins (𝓞 F) a b 0 n)ᵀ * ins (𝓞 F) a b 0 n = A * D F P a n := by
    rw [Matrix.mul_assoc, ins_cols]
    ext x y : 1
    rw [Matrix.mul_diagonal]
    split
    · rw [mul_one]
    · rw [not_ne_iff.mp (mt (h x y) (mt in_zero_iff.mpr ‹_›)), zero_mul]
  rw [rows, ← Matrix.mul_assoc, e, Matrix.mul_assoc, DT hp, Matrix.mul_one]

lemma jets_on (h : Over F P) (hb : 0 ≤ b) (hle : b ≤ a) :
    ∀ᶠ n in U.f, On P b (jets F P a b n) := by
  filter_upwards [sub hb hle] with n hn
  intro x y hx i
  rw [jets, D, ← kron_mul] at hx
  have hi := kron_nonzero hx i
  unfold short at hi
  split at hi
  · rename_i e
    rw [← e, row_back (h i)] at hi
    simp [pad] at hi
    rw [← hi]
    exact Nat.le_of_lt_succ (x i).isLt
  · exact grad_support (h i) (hn i) hi

lemma change_same (h : Over F Q) {x y} (hx : (T F P a n * D F Q a n) x y ≠ 0)
    {i} (hi : P i = Q i) : x i = y i := by
  rw [T, D, ← kron_mul] at hx
  have := kron_nonzero hx i
  rw [hi, mat_back (h i)] at this
  exact Classical.byContradiction fun ne => this (Matrix.one_apply_ne ne)

lemma slice_low (h : Over F P) {l : Vec g} (hl : 0 ≤ l) (hb : Pos b) (hle : l + b ≤ a) :
    ∀ᶠ n in U.f, ∀ x y,
      (T F P a n * (ins (𝓞 F) a b l n)ᵀ * D F P b n) x y ≠ 0 →
      ∀ i, (y i).val ≤ (x i).val := by
  filter_upwards [fit hl hb hle] with n hn
  rw [T, ins, D, ← kron_transpose, ← kron_mul, ← kron_mul]
  intro x y hx i
  exact slice_support (h i) (hn i) (kron_nonzero hx i)

lemma origin (i) (hi : P i = .origin) {x y} (hx : T F P a n x y ≠ 0) :
    x i = y i := by
  have := kron_nonzero hx i
  rw [hi, mat_origin] at this
  exact Classical.byContradiction fun ne => this (Matrix.one_apply_ne ne)

lemma infinity (i) (hi : P i = .infinity) {x y} (hx : T F P a n x y ≠ 0) :
    (x i).val + (y i).val = deg n (a i) := by
  have := kron_nonzero hx i
  rw [hi] at this
  exact infinity_support this

lemma contact (v : FinPlace F) (h : Over F Q) (i) (x y) :
    v.toPlace.abv ((T F P a n * D F Q a n) x y) ≤
      Apple.dist v (P i) (Q i) ^ ((y i).val - (x i).val) := by
  rw [T, D, ← kron_mul, kron_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [map_mul]
  exact (mul_le_of_le_one_right (v.toPlace.abv.nonneg _) (v.abv_int_le_one _)).trans
    (dist_pow v (h i) _ _)

/-! ### Stack on one axis -/

def flag (i : Fin g) (P : Apple) : Mark g := Function.update zeroMark i P

private def plant (a : Vec g) (n : ℕ) (i : Fin g)
    (A : Matrix (I (deg n (a i))) (I (deg n (a i))) (𝓞 F)) :
    ∀ j, Matrix (I (deg n (a j))) (I (deg n (a j))) (𝓞 F) :=
  Function.update (fun _ => 1) i A

lemma stack_flag (v : FinPlace F) (ha : Pos a) (i : Fin g)
    {α : Type} [Fintype α] {P : α → Apple} (h : ∀ j, (P j).Over F)
    (s : Pairwise (fun j k => Apple.dist v (P j) (P k) = 1))
    {d : α → ℝ} (hd : 0 ≤ d) (sum : ∑ j, d j = a i) :
    ∀ᶠ n in U.f, ∃ A : Matrix (Slot a n) (Slot a n) (𝓞 F),
      Rich v 1 A ∧ ∀ x, ∃ j, ∃ y : Slot a n, (y i).val ≤ deg n (d j) ∧
        A x = T F (flag i (P j)) a n y := by
  filter_upwards [deg_eq (ha i), tick_sum hd Finset.univ] with n hn e
  rw [sum, ← hn] at e
  obtain ⟨A, hx, z, B, hz, hz'⟩ := stack v h s e.symm
  let f := plant a n i A
  refine ⟨kron f, ?_, ?_⟩
  · have hj (j) : Rich v 1 (f j) := by
      by_cases he : j = i
      · subst j
        simpa [f, plant] using (show Rich v 1 A from ⟨z,B,hz,hz'.ge⟩)
      · simp only [f, plant, Function.update_of_ne he]
        exact Rich.of_mul (Matrix.one_mul _) le_rfl
    simpa using rich_kron (fun _ => zero_le_one) hj
  · intro x
    obtain ⟨j, k, hk, hx⟩ := hx (x i)
    refine ⟨j, Function.update x i k, ?_, ?_⟩
    · rw [Function.update_self]
      exact Nat.le_sub_one_of_lt hk
    funext w
    rw [kron_apply, T, kron_apply]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · subst l
      simp [f, plant, flag, hx]
    · simp [f, plant, flag, hl, zeroMark, mat_origin]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
