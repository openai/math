module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Paint

/-!

# Splitting the horizontal pole flag

`P.retain V j`: integral projector to the jth filtration step,
readable at each prime as projection onto Fil(-j). These are arranged
to commute: at zero take the given F projector, and higher up
correct against the preceding one.
Thus also `P.chip V j` projectors to individual grades.
All jointly tame, supported.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log Columns

variable {C : Context} (P : Pool C) (V : Primary)

/-- Projector to pole filtration step. -/
def retain : ℕ → (P.D V ⟶ P.D V)
  | 0 => P.projF V ≫ P.incF V
  | j+1 =>
    let g := (painted C V (j+1)).choose P
    g + (retain j - g ≫ retain j)

/-- Projector to a grade. -/
def chip : ℕ → (P.D V ⟶ P.D V)
  | 0 => P.retain V 0
  | j+1 => P.retain V (j+1) - P.retain V j

lemma shows_retain (C : Context) (V : Primary) (j : ℕ) :
    Shows C (fun P => P.retain V j) := by
  induction j with
  | zero => exact (shows_projF C V).comp (shows_incF C V)
  | succ j ih =>
    have a := (painted C V (j+1)).choose_spec.1
    exact a.add (ih.sub (a.comp ih))

lemma shows_chip (C : Context) (V : Primary) (j : ℕ) :
    Shows C (fun P => P.chip V j) := by
  cases j with
  | zero => exact shows_retain ..
  | succ j => exact (shows_retain ..).sub (shows_retain ..)

variable {j k : ℕ}

lemma chip_zero : P.chip V 0 = P.projF V ≫ P.incF V := rfl

lemma retains (j : ℕ) : P.Retains j (P.retain V j) := by
  induction j with
  | zero => exact .fil
  | succ j ih => exact ih.adjust ((painted C V (j+1)).choose_spec.2 P) (Nat.le_succ _)

lemma retain_high (h : V.height ≤ j) : P.retain V j = 𝟙 _ :=
  (P.retains V j).eq_id h

@[reassoc] lemma retain_le (h : j ≤ k) :
    P.retain V j ≫ P.retain V k = P.retain V j :=
  (P.retains V j).later (P.retains V k) h

@[reassoc] lemma retain_ge (h : j ≤ k) :
    P.retain V k ≫ P.retain V j = P.retain V j := by
  induction k, h using Nat.le_induction with
  | base => exact P.retain_le V le_rfl
  | succ k _ ih =>
    rw [retain,Preadditive.add_comp,Preadditive.sub_comp, Category.assoc,ih]
    exact add_sub_cancel _ _

lemma chip_high (h : V.height < j) : P.chip V j = 0 := by
  cases j with
  | zero => omega
  | succ j => rw [chip, retain_high _ _ h.le, retain_high _ _ (by omega), sub_self]

@[reassoc] lemma chip_le (h : j ≤ k) :
    P.chip V j ≫ P.retain V k = P.chip V j := by
  cases j with
  | zero => exact P.retain_le V h
  | succ j =>
    rw [chip,Preadditive.sub_comp,retain_le _ _ h,retain_le _ _ (by omega)]

@[reassoc] lemma chip_gt (h : k < j) :
    P.chip V j ≫ P.retain V k = 0 := by
  cases j with
  | zero => omega
  | succ j => rw [chip,Preadditive.sub_comp,retain_ge _ _ h.le,retain_ge _ _ (by omega), sub_self]

@[reassoc] lemma lt_chip (h : j < k) :
    P.retain V j ≫ P.chip V k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [chip,Preadditive.comp_sub,retain_le _ _ h.le,retain_le _ _ (by omega),sub_self]

@[reassoc] lemma chip_idem (j : ℕ) : P.chip V j ≫ P.chip V j = P.chip V j := by
  cases j with
  | zero => exact P.chip_le V le_rfl
  | succ j =>
    conv => lhs; rhs; rw [chip]
    rw [Preadditive.comp_sub,chip_le _ _ le_rfl,chip_gt _ _ (Nat.lt_succ_self _), sub_zero]

@[reassoc] lemma chip_ne (n : j ≠ k) :
    P.chip V j ≫ P.chip V k = 0 := by
  cases k with
  | zero => exact P.chip_gt V (by omega)
  | succ k =>
    conv => lhs; rhs; rw [chip]
    rw [Preadditive.comp_sub]
    rcases lt_or_gt_of_ne n with l|l
    · rw [chip_le _ _ l.le, chip_le _ _ (by omega), sub_self]
    · rw [chip_gt _ _ l, chip_gt _ _ (by omega), sub_self]

lemma chip_triangular {W : Primary} {f : P.D V ⟶ P.D W} (h : P.Follows f) (l : j < k) :
    P.chip V j ≫ f ≫ P.chip W k = 0 := by
  rw [← P.chip_le V (le_refl j), Category.assoc, ← Category.assoc _ f,
    ← (P.retains V j).keep (P.retains W j) h,Category.assoc,Category.assoc,
    lt_chip _ _ l, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

lemma chip_through (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), P.chip V j = P.retain V m := by
  induction m with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, chip]
    abel

lemma chip_sum :
    ∑ j ∈ Finset.range (V.height+1), P.chip V j = 𝟙 _ := by
  rw [chip_through,retain_high _ _ le_rfl]

lemma chip_pos_sum :
    ∑ j ∈ Finset.range V.height, P.chip V (j+1) = P.projJ V ≫ P.incJ V := by
  apply add_left_cancel (a := P.chip V 0)
  rw [add_comm, ← Finset.sum_range_succ' (P.chip V),chip_sum,chip_zero,total]

lemma chip_lands (j : ℕ) (p : Nat.Primes) :
    (P.jetD V p).Lands (V.flag p j) ((P.chip V j).finite p) := by
  change (P.jetD V p).Lands _ ((dip C p).map _)
  rw [← P.chip_le V (le_refl j), Functor.map_comp]
  exact (P.retains V j p).lands.pre _

lemma chip_col (l : j < k) (p : Nat.Primes) (v) (hv : v ∈ V.flag p j) :
    (P.jetD V p).col v ≫ (P.chip V k).finite p = 0 := by
  change _ ≫ (dip C p).map _ = 0
  rw [← (P.retains V j p).left v hv,Category.assoc, ← Functor.map_comp, lt_chip _ _ l,
    Functor.map_zero, Limits.comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
