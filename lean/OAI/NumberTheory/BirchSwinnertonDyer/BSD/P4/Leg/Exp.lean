module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegBasic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg

open Real

variable {x y z : Leg} {a b c : ℝ}

/-- Physical charge, i.e. horizontal mass. -/
def charge : Leg →+ ℝ := mass exp

@[simp] theorem charge_band (a b : ℝ) : charge (band a b) = exp b - exp a :=
  mass_band exp a b

theorem charge_strictMono : StrictMono charge := mass_strictMono exp_strictMono

/-- Cost of presenting a leg by Tate pairs, before multiplying by the Tate cost. -/
def fee (x : Leg) := ∑ r ∈ x.jump.support, |(x.jump r : ℝ)| * exp r

@[simp] theorem fee_zero : (0 : Leg).fee = 0 := by simp [fee]
@[simp] theorem fee_neg (x : Leg) : (-x).fee = x.fee := by simp [fee]
theorem fee_nonneg (x : Leg) : 0 ≤ x.fee := Finset.sum_nonneg (by intros; positivity)

theorem fee_eq (s : Finset ℝ) (h : x.jump.support ⊆ s) :
    x.fee = ∑ r ∈ s, |(x.jump r : ℝ)| * exp r :=
  Finset.sum_subset h (by simp +contextual)

theorem abs_charge_le (x : Leg) : |charge x| ≤ x.fee := by
  rw [charge, mass_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  simp [abs_mul]

theorem fee_add (x y : Leg) : (x+y).fee ≤ x.fee + y.fee := by
  rw [fee_eq _ Finsupp.support_add, fee_eq _ Finset.subset_union_left,
    fee_eq _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [jump_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (exp_pos _).le

theorem fee_add_of_budget (h : (x+y).budget = x.budget + y.budget) :
    (x+y).fee = x.fee + y.fee := by
  rw [budget_eq _ Finsupp.support_add, budget_eq _ Finset.subset_union_left,
    budget_eq _ Finset.subset_union_right, ← Finset.sum_add_distrib, jump_add] at h
  simp only [Finsupp.add_apply] at h
  rw [Finset.sum_eq_sum_iff_of_le (by intros; omega)] at h
  rw [fee_eq _ Finsupp.support_add, fee_eq _ Finset.subset_union_left,
    fee_eq _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [jump_add, Finsupp.add_apply, ← add_mul]
  specialize h a ha
  congr 1
  norm_cast
  simp only [abs_eq_max_neg]
  omega

theorem fee_band (a b : ℝ) :
    (band a b).fee = if a = b then 0 else exp a + exp b := by
  split
  · subst b; simp
  · rename_i h
    rw [fee_eq _ (support_band _ _), jump_band]
    simp [h, Ne.symm h]

theorem fee_band_le (a b : ℝ) : (band a b).fee ≤ exp a + exp b := by
  rw [fee_band]; split
  · positivity
  · exact le_rfl

def bands (l : List (ℝ × ℝ)) := (l.map (fun p => band p.1 p.2)).sum

@[simp] theorem bands_nil : bands [] = 0 := rfl
@[simp] theorem bands_cons (p : ℝ × ℝ) (l) : bands (p :: l) = band p.1 p.2 + bands l := rfl

theorem budget_bands (l : List (ℝ × ℝ)) : (bands l).budget ≤ l.length := by
  induction l with
  | nil => simp
  | cons p _ ih =>
    rw [bands_cons]
    refine (budget_add _ _).trans ?_
    rw [budget_band, List.length_cons]
    split <;> omega

theorem fee_bands (l : List (ℝ × ℝ)) (h : (bands l).budget = l.length) :
    (bands l).fee = (l.map (fun p => exp p.1 + exp p.2)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [bands_cons, List.length_cons] at h
    have ha := budget_add (band p.1 p.2) (bands l)
    have hb := budget_bands l
    rw [budget_band] at ha
    split at ha
    · omega
    rename_i hne
    rw [bands_cons, List.map_cons, List.sum_cons, fee_add_of_budget, ih (by omega), fee_band, _root_.ite_eq_right hne]
    rw [budget_band, _root_.ite_eq_right hne]; omega

/-- Chosen short presentation by bands. -/
def pieces (x : Leg) : List (ℝ × ℝ) := (decomposition x).choose

@[simp] theorem length_pieces (x : Leg) : x.pieces.length = x.budget :=
  (decomposition x).choose_spec.1

@[simp] theorem bands_pieces (x : Leg) : bands x.pieces = x :=
  (decomposition x).choose_spec.2.1

theorem pieces_spec {p : ℝ × ℝ} (h : p ∈ x.pieces) :
    p.1 ∈ x.jump.support ∧ p.2 ∈ x.jump.support ∧
      p.1 ≠ p.2 ∧ (0 ≤ x → p.1 < p.2) := (decomposition x).choose_spec.2.2 _ h

theorem fee_pieces (x : Leg) :
    (x.pieces.map (fun p => exp p.1 + exp p.2)).sum = x.fee := by
  simpa using (fee_bands x.pieces (by simp)).symm

@[simp] theorem pieces_zero : (0 : Leg).pieces = [] := by rw [← List.length_eq_zero_iff]; simp

theorem fee_le (h : ∀ a ∈ x.jump.support, a ≤ b) :
    x.fee ≤ x.budget * (exp b + exp b) := by
  rw [← fee_pieces]
  refine (_root_.List.sum_le_length_nsmul _ (exp b + exp b) ?_).trans (by simp [mul_add])
  intro _ he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact add_le_add (exp_le_exp.mpr (h _ (pieces_spec hp).1)) (exp_le_exp.mpr (h _ (pieces_spec hp).2.1))

/-- Change endpoints of a band by a function. -/
def push (f : ℝ → ℝ) : Leg →+ Leg := mass fun a => band 0 (f a)

@[simp] theorem push_band (f : ℝ → ℝ) (a b : ℝ) : push f (band a b) = band (f a) (f b) := by
  rw [push, mass_band, sub_eq_add_neg, neg_band, add_comm, band_add_band]

theorem push_mono {f : ℝ → ℝ} (h : Monotone f) : Monotone (push f) :=
  mass_mono fun _ _ he => band_mono le_rfl (h he)

/-- Translate to higher frequencies by the factor exp t. -/
def shift (t : ℝ) : Leg →+o Leg :=
  ⟨push (· + t), push_mono fun _ _ h => add_le_add_left h t⟩

@[simp] theorem shift_band (t a b : ℝ) :
    shift t (band a b) = band (a+t) (b+t) := push_band _ _ _

theorem shift_apply (t : ℝ) (x : Leg) (r : ℝ) : shift t x r = x (r-t) := by
  refine induction x (by simp) ?_
  intro a b y hy
  simp [hy, band_apply, le_sub_iff_add_le]

theorem jump_shift (t : ℝ) (x : Leg) (r : ℝ) : (shift t x).jump r = x.jump (r-t) := by
  refine induction x (by simp) ?_
  intro a b y hy
  simp [hy, jump_band, Finsupp.single_apply, eq_sub_iff_add_eq]

@[simp] theorem shift_zero (x : Leg) : shift 0 x = x := ext fun _ => by simp [shift_apply]

theorem shift_shift (t s : ℝ) (x : Leg) : shift t (shift s x) = shift (t+s) x :=
  ext fun _ => by simp [shift_apply, sub_add_eq_sub_sub]

@[simp] theorem shift_le_shift (t : ℝ) : shift t x ≤ shift t y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => (shift t).monotone' h⟩
  simpa [shift_shift] using (shift (-t)).monotone' h

@[simp] theorem budget_shift (t : ℝ) (x : Leg) : (shift t x).budget = x.budget := by
  symm
  apply Finset.sum_equiv (Equiv.addRight t) <;> simp [jump_shift]

theorem charge_shift (t : ℝ) (x : Leg) : charge (shift t x) = charge x * exp t := by
  refine induction x (by simp) ?_
  intro a b y hy
  simp [hy, exp_add, add_mul, sub_mul]

theorem fee_shift (t : ℝ) (x : Leg) : (shift t x).fee = x.fee * exp t := by
  symm
  rw [fee, Finset.sum_mul]
  apply Finset.sum_equiv (Equiv.addRight t) <;> simp [jump_shift, exp_add, ← mul_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
