module

public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic

/-!
# Unitriangular matrices

Travel order; column strictly higher than row at off-diagonal terms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

structure Height (ι : Shape) where
  wt : ι → ℕ
  base : ι
  base_wt : wt base = 0
  depth : ℕ
  wt_le (i) : wt i ≤ depth

namespace Height
variable {ι : Shape}

section
variable {A B : Type*} [Semiring A] [Semiring B]

def Unitri (H : Height ι) (M : Matrix ι ι A) : Prop :=
  ∀ i j, H.wt j ≤ H.wt i → M i j = if i = j then 1 else 0

namespace Unitri
variable {H : Height ι} {M N : Matrix ι ι A}

lemma diag (h : H.Unitri M) (i) : M i i = 1 := by
  rw [h i i le_rfl, _root_.ite_eq_left rfl]

lemma base (h : H.Unitri M) (i) : M i H.base = if i = H.base then 1 else 0 :=
  h i _ (H.base_wt ▸ Nat.zero_le _)

lemma one (H : Height ι) : H.Unitri (1 : Matrix ι ι A) :=
  fun _ _ _ => Matrix.one_apply ..

lemma map (h : H.Unitri M) (f : A →+* B) : H.Unitri (M.map f) := by
  intro i j le; rw [Matrix.map_apply, h i j le]; split <;> simp

lemma rise (h : H.Unitri M) {i j} (ne : M i j ≠ 0) (hij : i ≠ j) : H.wt i < H.wt j :=
  lt_of_not_ge fun le => ne ((h i j le).trans (_root_.ite_eq_right hij))

lemma mul_eq_left (g : H.Unitri N) (M : Matrix ι ι A) (i j) :
    (M * N) i j = M i j + ∑ k with H.wt k < H.wt j, M i k * N k j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), g.diag, mul_one]
  congr 1
  symm; apply Finset.sum_subset
  · intro k hk
    apply Finset.mem_erase.mpr
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hk
    exact ⟨fun e => h2.ne (congrArg _ e), h1⟩
  · intro k hk he
    obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hk
    rw [g k j (le_of_not_gt fun l => he (Finset.mem_filter.mpr ⟨h2,l⟩)), _root_.ite_eq_right h1, mul_zero]

lemma mul (h : H.Unitri M) (g : H.Unitri N) : H.Unitri (M * N) := by
  intro i j le
  rw [g.mul_eq_left, h i j le, Finset.sum_eq_zero, add_zero]
  intro k hk
  have lt := (Finset.mem_filter.mp hk).2.trans_le le
  rw [h i k lt.le, _root_.ite_eq_right (ne_of_apply_ne _ lt.ne'), zero_mul]

end Unitri
end

/-- Group of integral unitriangular labels. -/
def frames (H : Height ι) : Subgroup (Matrix ι ι ℤ)ˣ where
  carrier := {u | H.Unitri (u : Matrix ι ι ℤ) ∧ H.Unitri (u⁻¹ : (Matrix ι ι ℤ)ˣ).val}
  one_mem' := ⟨.one _, .one _⟩
  mul_mem' h k := ⟨h.1.mul k.1, k.2.mul h.2⟩
  inv_mem' h := ⟨h.2, h.1⟩

/-- An integral unitriangular label. -/
def Frame (H : Height ι) := ↥H.frames

variable {H : Height ι}

instance : Group H.Frame := inferInstanceAs (Group H.frames)

def Frame.mat (f : H.Frame) : Matrix ι ι ℤ := f.val.val

lemma Frame.unitri (f : H.Frame) : H.Unitri f.mat := f.property.1

@[simp] lemma Frame.mat_one : (1 : H.Frame).mat = 1 := rfl

@[simp] lemma Frame.mat_mul (f g : H.Frame) : (f*g).mat = f.mat * g.mat := rfl

@[simp] lemma Frame.mat_mul_inv (f : H.Frame) : f.mat * f⁻¹.mat = 1 := f.val.val_inv

@[simp] lemma Frame.mat_inv_mul (f : H.Frame) : f⁻¹.mat * f.mat = 1 := f.val.inv_val

@[ext] lemma Frame.ext {f g : H.Frame} (h : f.mat = g.mat) : f = g :=
  Subtype.ext (Units.ext h)

def lift {G : Type*} [Group G] (f : G →* Matrix ι ι ℤ) (h : ∀ g, H.Unitri (f g)) :
    G →* H.Frame :=
  f.toHomUnits.codRestrict H.frames fun g => ⟨h g,h g⁻¹⟩

end Height

section Expense

variable {A : Type*} [Semiring A] {ι : Shape} {H : Height ι} {n : ℕ}

open scoped Pointwise

def blends (J : Type) [Fintype J] (S : Set A) : Set A :=
  {x | ∃ f : J → A, (∀ j, f j = 0 ∨ f j ∈ S) ∧ ∑ j, f j = x}

/-- Allowance for a sum of words. Parameter is maximum word length. -/
def harvest (J : Type) [Fintype J] (S : Set A) : ℕ → Set A
  | 0 => {0, 1}
  | d+1 => {0, 1} + blends J (harvest J S d * S)

variable (M : Fin n → Matrix ι ι A)

/-- Running product. -/
def passing : Fin (n+1) → Matrix ι ι A :=
  Fin.induction 1 fun s B => B * M s

lemma passing_zero : passing M 0 = 1 :=
  Fin.induction_zero _ _

lemma passing_succ (s : Fin n) : passing M s.succ = passing M s.castSucc * M s :=
  Fin.induction_succ ..

lemma passing_unitri (h : ∀ s, H.Unitri (M s)) (s) : H.Unitri (passing M s) := by
  induction s using Fin.induction with
  | zero => rw [passing_zero]; exact .one _
  | succ s ih => rw [passing_succ]; exact ih.mul (h s)


private lemma running (f : Fin (n+1) → A) (g : Fin n → A)
    (h : ∀ s : Fin n, f s.succ = f s.castSucc + g s) (s) :
    f s = f 0 + ∑ t : Fin n, if t.castSucc < s then g t else 0 := by
  induction s using Fin.induction with
  | zero => simp
  | succ s ih =>
    rw [h, ih, add_assoc]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    rw [_root_.ite_eq_right (lt_irrefl _), _root_.ite_eq_left (show s.castSucc < s.succ from Nat.lt_succ_self _), zero_add, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have := (Finset.mem_erase.mp ht).1
    congr 1
    exact propext (show t.val < s.val ↔ t.val < s.val + 1 by omega)

private lemma passing_mem_aux (h : ∀ s, H.Unitri (M s)) {S : Set A}
    (e : ∀ s i j, M s i j ∈ S) (s i j) (d : ℕ) (hj : H.wt j ≤ d) :
    passing M s i j ∈ harvest (Fin n × ι) S d := by
  have base_cost (j) : (if i = j then (1 : A) else 0) ∈ ({0,1} : Set A) := by
    split <;> simp
  induction d generalizing s j with
  | zero =>
    rw [passing_unitri M h s i j (hj.trans (Nat.zero_le _)), harvest]
    exact base_cost j
  | succ d ih =>
    let r t k := passing M (Fin.castSucc t) i k * M t k j
    let g (t : Fin n) := ∑ k with H.wt k < H.wt j, r t k
    have sch := running (fun s => passing M s i j) g (fun t => by
      rw [passing_succ, (h t).mul_eq_left]) s
    rw [sch, passing_zero, Matrix.one_apply, harvest]
    apply Set.add_mem_add (base_cost j)
    refine ⟨fun z => if z.1.castSucc < s ∧ H.wt z.2 < H.wt j then r z.1 z.2 else 0, ?_, ?_⟩
    · intro z
      dsimp only
      split
      · rename_i hy
        right; apply Set.mul_mem_mul _ (e _ _ _)
        apply ih _ _ (Nat.le_of_lt_succ (hy.2.trans_le hj))
      · left; rfl
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t.castSucc < s <;> simp [ht, g, Finset.sum_filter]

/-- Basic cost estimate for entries of a concatenation. Independent of number
of factors for word length. -/
lemma passing_mem (h : ∀ s, H.Unitri (M s)) {S : Set A}
    (e : ∀ s i j, M s i j ∈ S) (s i j) :
    passing M s i j ∈ harvest (Fin n × ι) S H.depth :=
  passing_mem_aux M h e s i j _ (H.wt_le _)

end Expense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
