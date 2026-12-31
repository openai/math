module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockDefs

/-!
# Absolute and relative clocks: basic lemmas
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists

open LatticeModifications

variable {n : ℕ} {Emb : Type} (d : Lists n Emb)

section highOnly

variable {G : Type*} [Zero G]

@[simp] lemma highOnly_inl (s : d.High → G) (i : d.Low) : d.highOnly s (.inl i) = 0 :=
  rfl

@[simp] lemma highOnly_inr (s : d.High → G) (i : d.High) : d.highOnly s (.inr i) = s i :=
  rfl

@[simp] lemma highOnly_zero : d.highOnly (0 : d.High → G) = 0 := by
  funext i; cases i <;> rfl

end highOnly

lemma highOnly_add {G : Type*} [AddZeroClass G] (s t : d.High → G) :
    d.highOnly (s + t) = d.highOnly s + d.highOnly t := by
  funext i
  cases i
  · simp only [highOnly_inl, Pi.add_apply, add_zero]
  · rfl

lemma highOnly_neg {G : Type*} [AddGroup G] (s : d.High → G) :
    d.highOnly (-s) = -d.highOnly s := by
  funext i
  cases i
  · simp only [highOnly_inl, Pi.neg_apply, neg_zero]
  · rfl

section highLag
variable (p : ℕ) (k : d.High → ℤ)

@[simp] lemma highFold_order : (d.highFold k).order = d.order := rfl

@[simp] lemma highFold_turn : (d.highFold k).turn = d.highOnly k := rfl

lemma lag_highFold : (d.highFold k).lag p = d.highLag p k := rfl

@[simp] lemma highLag_inl (i : d.Low) : d.highLag p k (.inl i) = 0 := by
  simp only [highLag, Fold.lag, highFold_turn, highOnly_inl, Int.cast_zero, zero_mul]

@[simp] lemma highLag_inr (i : d.High) :
    d.highLag p k (.inr i) = (k i : ℝ) * Real.log p :=
  rfl

lemma highLag_eq :
    d.highLag p k = d.highOnly (fun i ↦ (k i : ℝ) * Real.log p) := by
  funext i
  cases i
  · rw [highLag_inl, highOnly_inl]
  · rfl

@[simp] lemma highLag_zero : d.highLag p 0 = 0 :=
  Fold.lag_eq_zero _ _ (by rw [highFold_turn, highOnly_zero])

lemma highLag_add (l : d.High → ℤ) :
    d.highLag p (k + l) = d.highLag p k + d.highLag p l := by
  funext i
  simp only [highLag, Fold.lag, highFold_turn, highOnly_add,
    Pi.add_apply, Int.cast_add, add_mul]

end highLag

lemma order_pairwise (R : d.Leg → d.Leg → Prop) :
    d.order.Pairwise R ↔
    (∀ i k, i < k → R (.inl i) (.inl k)) ∧
    (∀ i k, i < k → R (.inr i) (.inr k)) ∧
    (∀ i k, R (.inl i) (.inr k)) := by
  simp only [order, List.pairwise_append, List.pairwise_ofFn, List.mem_ofFn]
  simp

variable {d} {c : ClockData d.Leg} {t : c.Color} {B : ℝ} {p : ℕ}
variable {A : Type*} {axis : d.High → A}

lemma Regular.packets (h : d.Regular c t) (axis : d.High → A) :
    d.Packets c axis t where
  basic := h.strict.basic
  low_order := ((d.order_pairwise _).1 h.strict.pairwise).1
  low i j := ⟨h.pos _, h.low_lt i j⟩
  high_order i k hik _ := ((d.order_pairwise _).1 h.strict.pairwise).2.1 i k hik

lemma Range.mono (h : d.Range c B t) {B' : ℝ} (le : B ≤ B') : d.Range c B' t :=
  ⟨h.regular, fun j ↦ (h.lt j).trans_le le⟩

lemma Short.range (h : d.Short c t) : d.Range c (1 / 2) t := h

lemma Packets.refine (h : d.Packets c axis t) {A' : Type*} {axis' : d.High → A'}
    (finer : ∀ i k, axis' i = axis' k → axis i = axis k) :
    d.Packets c axis' t :=
  ⟨h.basic, h.low_order, h.low, fun i k lt e ↦ h.high_order i k lt (finer i k e)⟩

lemma Packets.shift (h : d.Packets c axis t) (r : A → ℝ) :
    d.Packets c axis (c.shift (d.highOnly (fun i ↦ r (axis i))) t) where
  basic := h.basic.shift _
  low_order i k hik := (h.low_order i k hik).shift le_rfl
  low i j := by
    rw [ClockData.time_shift, ClockData.extend_inl, highOnly_inl, add_zero]
    exact h.low i j
  high_order i k hik e := (h.high_order i k hik e).shift (by
    simp only [highOnly_inr, e, le_refl])

lemma Regular.shift (h : d.Regular c t) {s : d.High → ℝ}
    (sn : ∀ i, 0 ≤ s i) (sm : Monotone s) :
    d.Regular c (c.shift (d.highOnly s) t) where
  strict := h.strict.shift ((d.order_pairwise _).2
    ⟨fun _ _ _ ↦ le_rfl, fun _ _ lt ↦ sm lt.le, fun _ _ ↦ sn _⟩)
  pos j := by
    rw [ClockData.shift_apply]
    apply add_pos_of_pos_of_nonneg (h.pos _)
    rcases j.1 with ((i|i)|i)
    · exact le_rfl
    · exact sn i
    · exact le_rfl
  low_lt i j := by
    rw [ClockData.time_shift, ClockData.extend_inl, highOnly_inl, add_zero]
    exact h.low_lt i j

lemma Regular.shift_highLag (h : d.Regular c t) {k : d.High → ℤ}
    (kn : ∀ i, 0 ≤ k i) (km : Monotone k) (p : ℕ) :
    d.Regular c (c.shift (d.highLag p k) t) := by
  have hp : 0 ≤ Real.log p := by
    cases p
    · simp only [Nat.cast_zero, Real.log_zero, le_refl]
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  rw [highLag_eq]
  apply h.shift
  · exact fun i ↦ mul_nonneg (by exact_mod_cast kn i) hp
  · exact fun _ _ le ↦ mul_le_mul_of_nonneg_right (Int.cast_le.mpr (km le)) hp

lemma Range.spread (h : d.Range c B t) : c.Spread B t :=
  fun _ _ _ _ ↦ lt_trans (sub_lt_self _ (h.regular.pos _)) (h.lt _)

lemma Range.chamber_shift (h : d.Range c B t) (hB : B ≤ Real.log p) (k : d.High → ℤ) :
    c.Chamber p (d.highFold k) (c.shift (d.highLag p k) t) := by
  constructor
  · rw [← lag_highFold, ClockData.fold_shift]
    exact h.regular.strict
  · rw [← lag_highFold, ClockData.fold_shift]
    exact h.spread.mono hB

lemma Range.chamber (h : d.Range c B t) (hB : B ≤ Real.log p) :
    c.Chamber p (d.highFold 0) t := by
  simpa only [highLag_zero, ClockData.shift_zero] using h.chamber_shift hB 0

lemma half_le_log (hp : 1 < p) : 1 / 2 ≤ Real.log p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact (show (1 : ℝ) / 2 ≤ 1 - 2⁻¹ by norm_num).trans
    ((Real.one_sub_inv_le_log_of_pos (by norm_num)).trans (Real.log_le_log (by norm_num) h2))

lemma Short.chamber_shift (h : d.Short c t) (hp : 1 < p) (k : d.High → ℤ) :
    c.Chamber p (d.highFold k) (c.shift (d.highLag p k) t) :=
  h.range.chamber_shift (half_le_log hp) k

lemma Short.chamber (h : d.Short c t) (hp : 1 < p) : c.Chamber p (d.highFold 0) t :=
  h.range.chamber (half_le_log hp)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
