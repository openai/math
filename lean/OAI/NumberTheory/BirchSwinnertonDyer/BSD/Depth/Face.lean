module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

/-- Clock face: a half-open reference frame of width a power of two. -/
@[ext] structure ClockFace where
  lo : ℝ
  size : ℕ

namespace ClockFace

variable (D : ClockFace)

/-- Unit-width frame starting at `lo`. -/
def unit (lo : ℝ) : ClockFace := ⟨lo,0⟩

def width : ℝ := 2 ^ D.size

def hi : ℝ := D.lo + D.width

def frame : Set ℝ := Set.Ico D.lo D.hi

/-- Mesh after reading n bits. -/
def step (n : ℕ) : ℝ := D.width / 2^n

@[simp] lemma unit_lo (a : ℝ) : (unit a).lo = a := rfl
@[simp] lemma unit_size (a : ℝ) : (unit a).size = 0 := rfl
@[simp] lemma unit_width (a : ℝ) : (unit a).width = 1 := by simp [width]
@[simp] lemma unit_hi (a : ℝ) : (unit a).hi = a+1 := by simp [hi]

lemma one_le_width : 1 ≤ D.width := one_le_pow₀ (by norm_num)
lemma width_pos : 0 < D.width := lt_of_lt_of_le zero_lt_one D.one_le_width
lemma lo_lt_hi : D.lo < D.hi := lt_add_of_pos_right _ D.width_pos

lemma step_pos (n : ℕ) : 0 < D.step n := div_pos D.width_pos (by positivity)

@[simp] lemma step_zero : D.step 0 = D.width := by simp [step]
lemma step_succ (n : ℕ) : D.step (n+1) = D.step n / 2 := by
  unfold step
  rw [pow_succ]
  field_simp

lemma two_mul_step_succ (n : ℕ) : 2 * D.step (n+1) = D.step n := by rw [step_succ]; ring

lemma pow_mul_step (n : ℕ) : 2^n * D.step n = D.width :=
  mul_div_cancel₀ _ (by positivity)

lemma step_resolution (k : ℕ) : D.step (D.size + k) = (2^k)⁻¹ := by
  unfold step width
  rw [pow_add]
  field_simp

lemma neg_log_step_le (n : ℕ) : -Real.log (D.step n) ≤ Real.log 2 * n := by
  unfold step
  rw [Real.log_div D.width_pos.ne' (by positivity), Real.log_pow]
  linarith [Real.log_nonneg D.one_le_width]

/-- The n-th digit (zeroth digit: whether in the right half).
Extended periodically. -/
def digit (n : ℕ) (x : ℝ) : Bool :=
  decide (Odd ⌊(x-D.lo) / D.step (n+1)⌋)

lemma digit_eq_true (n : ℕ) (x : ℝ) :
    D.digit n x = true ↔ Odd ⌊(x-D.lo) / D.step (n+1)⌋ :=
  decide_eq_true_iff

variable {n : ℕ}

/-- Cell number (word, MSB first). -/
def index : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, s => 2 * index (fun i => s i.castSucc) + (s (Fin.last n)).toNat

@[simp] lemma index_zero (s : Fin 0 → Bool) : index s = 0 := rfl
lemma index_succ (s : Fin (n+1) → Bool) :
    index s = 2 * index (fun i => s i.castSucc) + (s (Fin.last n)).toNat := rfl

lemma index_lt (s : Fin n → Bool) : index s < 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun i => s i.castSucc)
    have := Bool.toNat_le (s (Fin.last n))
    rw [index_succ,pow_succ]
    omega

lemma index_injective : Function.Injective (@index n) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro s t h
    rw [index_succ,index_succ] at h
    have := Bool.toNat_le (s (Fin.last n))
    have := Bool.toNat_le (t (Fin.last n))
    have he : (fun i : Fin n => s i.castSucc) = (fun i : Fin n => t i.castSucc) := ih (by omega)
    have he' : (s (Fin.last n)).toNat = (t (Fin.last n)).toNat := by omega
    have inj : Function.Injective Bool.toNat := by decide
    exact funext (Fin.lastCases (inj he') (congrFun he))

def lower (s : Fin n → Bool) : ℝ := D.lo + index s * D.step n
def upper (s : Fin n → Bool) : ℝ := D.lower s + D.step n

/-- Dyadic cell. -/
def cell (s : Fin n → Bool) : Set ℝ := Set.Ico (D.lower s) (D.upper s)

/-- Closed dyadic cell. -/
def box (s : Fin n → Bool) : Set ℝ := Set.Icc (D.lower s) (D.upper s)

@[simp] lemma lower_zero (s : Fin 0 → Bool) : D.lower s = D.lo := by simp [lower]
@[simp] lemma upper_zero (s : Fin 0 → Bool) : D.upper s = D.hi := by simp [upper,hi]
@[simp] lemma cell_zero (s : Fin 0 → Bool) : D.cell s = D.frame := by simp [cell,frame]

lemma cell_box (s : Fin n → Bool) : D.cell s ⊆ D.box s :=
  Set.Ico_subset_Icc_self

lemma lo_le_lower (s : Fin n → Bool) : D.lo ≤ D.lower s :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (D.step_pos _).le)

lemma lower_lt_upper (s : Fin n → Bool) : D.lower s < D.upper s :=
  lt_add_of_pos_right _ (D.step_pos _)

lemma upper_le_hi (s : Fin n → Bool) : D.upper s ≤ D.hi := by
  have h : (index s : ℝ) + 1 ≤ 2^n := by exact_mod_cast index_lt s
  unfold upper lower hi
  linarith [mul_le_mul_of_nonneg_right h (D.step_pos n).le, D.pow_mul_step n]

lemma cell_frame (s : Fin n → Bool) : D.cell s ⊆ D.frame :=
  Set.Ico_subset_Ico (D.lo_le_lower s) (D.upper_le_hi s)

lemma lower_succ (s : Fin (n+1) → Bool) :
    D.lower s = D.lower (fun i => s i.castSucc) +
      if s (Fin.last n) then D.step (n+1) else 0 := by
  unfold lower
  rw [index_succ,D.step_succ]
  cases s (Fin.last n) <;> simp <;> ring

lemma lower_eq_sum (s : Fin n → Bool) :
    D.lower s = D.lo + D.width * ∑ i, if s i then (2^(i.val+1))⁻¹ else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lower_succ, ih, Fin.sum_univ_castSucc, mul_add, ← add_assoc]
    cases h : s (Fin.last n) <;> simp [step,div_eq_mul_inv]

lemma mem_cell_floor {x : ℝ} {s : Fin n → Bool} :
    x ∈ D.cell s ↔ ⌊(x-D.lo) / D.step n⌋ = (index s : ℤ) := by
  rw [Int.floor_eq_iff, le_div_iff₀ (D.step_pos _), div_lt_iff₀ (D.step_pos _)]
  simp [cell,lower,upper]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma cell_parent (s : Fin (n+1) → Bool) :
    D.cell s ⊆ D.cell (fun i => s i.castSucc) := by
  apply Set.Ico_subset_Ico
  · rw [lower_succ]
    exact le_add_of_nonneg_right (by split <;> have := D.step_pos (n+1) <;> linarith)
  · unfold upper
    rw [lower_succ]
    split <;> linarith [D.step_pos n, D.step_succ n]

lemma digit_cell {x : ℝ} {s : Fin n → Bool} (hx : x ∈ D.cell s) :
    ∀ i : Fin n, D.digit i x = s i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (ih (D.cell_parent s hx))
    rw [Bool.eq_iff_iff, digit_eq_true, Fin.val_last, D.mem_cell_floor.mp hx, index_succ, Int.odd_iff]
    cases s (Fin.last n) <;> simp

lemma exists_cell {x : ℝ} (hx : x ∈ D.frame) (n : ℕ) :
    ∃ s : Fin n → Bool, x ∈ D.cell s := by
  induction n with
  | zero => exact ⟨fun _ => true,by simpa⟩
  | succ n ih =>
    obtain ⟨s,hlo,hhi⟩ := ih
    have eq (b : Bool) : D.lower (Fin.snoc s b) =
        D.lower s + if b then D.step (n+1) else 0 := by rw [lower_succ]; simp
    by_cases h : x < D.lower s + D.step (n+1)
    · exact ⟨Fin.snoc s false,by simp [cell,upper,eq,hlo,h]⟩
    · refine ⟨Fin.snoc s true,?_⟩
      simp [cell,upper,eq,← not_lt,h]
      unfold upper at hhi
      linarith [D.step_succ n]

lemma mem_cell {x : ℝ} {s : Fin n → Bool} :
    x ∈ D.cell s ↔ x ∈ D.frame ∧ ∀ i : Fin n, D.digit i x = s i := by
  refine ⟨fun h => ⟨D.cell_frame _ h, D.digit_cell h⟩, fun ⟨h,h'⟩ => ?_⟩
  obtain ⟨t,ht⟩ := D.exists_cell h n
  rwa [show t = s from funext fun i => (D.digit_cell ht i).symm.trans (h' i)] at ht

lemma digit_true_mem {x : ℝ} (n : ℕ) :
    (x ∈ D.frame ∧ D.digit n x = true) ↔
      ∃ s : Fin (n+1) → Bool, x ∈ D.cell s ∧ s (Fin.last n) = true := by
  constructor
  · exact fun ⟨h,h'⟩ => ⟨(fun i => D.digit i x),D.mem_cell.mpr ⟨h,fun _ => rfl⟩,h'⟩
  · exact fun ⟨s,h,h'⟩ => ⟨D.cell_frame _ h,(D.digit_cell h (Fin.last n)).trans h'⟩

lemma lo_mem : D.lo ∈ D.frame := ⟨le_rfl,D.lo_lt_hi⟩

@[simp] lemma digit_lo (n : ℕ) : D.digit n D.lo = false := by simp [digit]

@[simp] lemma lower_false (n : ℕ) : D.lower (fun _ : Fin n => false) = D.lo := by
  simp [lower_eq_sum]

/-! ### Choice of frame -/

lemma findWidth (x : ℝ) :
    ∃ n : ℕ, x < 2^n ∧ (2:ℝ)^n ≤ max 1 (2*x) ∧ (x < 1 → n = 0) := by
  by_cases hx : x < 1
  · exact ⟨0,by simpa,by simp,fun _ => rfl⟩
  · obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (not_lt.mp hx) (show (1:ℝ)<2 from by norm_num)
    refine ⟨n+1,hn',le_max_of_le_right ?_,fun h => False.elim (hx h)⟩
    rw [pow_succ]
    linarith

/-- Frame starting at `a`, ending strictly after `b`. -/
def cover (a b : ℝ) : ClockFace := ⟨a,(findWidth (b-a)).choose⟩

@[simp] lemma cover_lo (a b : ℝ) : (cover a b).lo = a := rfl

lemma cover_hi (a b : ℝ) : b < (cover a b).hi :=
  sub_lt_iff_lt_add'.mp (findWidth (b-a)).choose_spec.1

lemma subset_cover (a b : ℝ) : Set.Icc a b ⊆ (cover a b).frame :=
  fun _ h => ⟨h.1,h.2.trans_lt (cover_hi _ _)⟩

lemma cover_width (a b : ℝ) : (cover a b).width ≤ max 1 (2*(b-a)) :=
  (findWidth _).choose_spec.2.1

lemma cover_eq {a b : ℝ} (h : b-a < 1) : cover a b = unit a :=
  ClockFace.ext rfl ((findWidth _).choose_spec.2.2 h)

end ClockFace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
