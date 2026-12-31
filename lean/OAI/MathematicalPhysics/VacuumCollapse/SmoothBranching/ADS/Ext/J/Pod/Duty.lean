module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Pod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

/-!
# Net wages for the pay and jump estimates

In the anchors (ADS, `janchor`) we use raw equation estimates,
but need also a detailed classification of earnings in the graded
returns, to know which terms are too small to matter — e.g. returns
with the letters of a whole lock paid, and surplus still left.

Here we define **net** wages by weight class, at the cost of slight
overhead against the actual price of each occurrence. This covers
the price of the summation in each degree: we pay `volume` times
the number of wave leaves, and `score` is what remains to spend.
The net loss per wave occurrence is small in F-units: we can afford
even the sum of losses in a Reserve or Tanner lock. Per non-wave
occurrence there is a bigger loss.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Duty

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped StampCalc

open ZoomCalc
open scoped FastAdd

variable [Zoom] [Request] [Design] [Forecast] (s : Stage)

/-! ## Prices -/

/-- Price scale for power by side (low Reserve weight on the active side). -/
abbrev sideCost (e : ℤˣ) := if e = 1 then s.tCost else s.rCost

@[simp] theorem sideCost_pos_side : sideCost s 1 = s.tCost := rfl
@[simp] theorem sideCost_neg_side : sideCost s (-1) = s.rCost := rfl

abbrev sidePower (e : ℤˣ) := 2 * sideCost s e

@[simp] theorem sidePower_pos_side : sidePower s 1 = 2 * s.tCost := rfl
@[simp] theorem sidePower_neg_side : sidePower s (-1) = 2 * s.rCost := rfl

/-- Price scale of a jump-column from one Reserve lock. -/
abbrev signal := s.rCost + 2 * s.tCost

/-- Per-occurrence cost using crude estimates (no Premium required). -/
abbrev tax := s.fy ((s.v 230.48)⁻¹)

/-- Cost per non-wave. -/
abbrev expense := s.fy (s.v 211)

def gross : Weight → ℝ
  | .resHi => s.L * s.rCost
  | .soloR | .resLo => s.rCost
  | .soloT | .tanPort | .tanNode => s.tCost

/-- Net earnings. The thru number is an assignment (to be covered
by input wages), and venue is a dummy. -/
def salary : Token → ℝ
  | .wave w => gross s w - tax s
  | .pace e => sidePower s e - expense s
  | .reset => 2 * s.rCost - expense s
  | .needle => signal s - expense s
  | .shift => shiftWage s - overhead s
  | .thru => s.fy (s.v 231.65)
  | .venue => 2 * s.rCost - expense s

def wage (b : Book) : Wage b where
  strike i := salary s (.wave (b.weight i.2)) + rent s + s.volume
  pace e := salary s (.pace e) + overhead s
  reset := salary s .reset + overhead s
  needle := salary s .needle + overhead s
  thru := salary s .thru + overhead s

abbrev D := Degree Empty

def score (d : D) : ℝ :=
  d.grade.weight (salary s)

@[simp] theorem score_zero : score s 0 = 0 := by simp [score]

@[simp] theorem score_add (d d' : D) :
    score s (d + d') = score s d + score s d' := by simp [score]

@[simp] theorem score_one (t : Token) :
    score s (Degree.ofToken t) = salary s t := by simp [score]

@[simp] theorem score_nsmul (n : ℕ) (d : D) :
    score s (n • d) = n * score s d := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, score_add, ih, Nat.cast_succ, add_mul, one_mul]

variable {b : Book} {m m' : Ink b.Wave} {d d' : D}

/-! ## Billing identity

`score` converts the Wallet bound to a net earning, already paying
for summation in `m`. We check the formula first for a single
non-wave token, and then strip out the waves.
-/

private def Settled (d : D) (m : Ink b.Wave) :=
    score s d + m.card * s.volume =
      (wage s b).sum s d m - chargeFee (rent s) (overhead s) d m

private theorem settled_add (h : Settled s d m) (h' : Settled s d' m') :
    Settled s (d + d') (m + m') := by
  unfold Settled Wage.sum chargeFee at *
  rw [score_add, Multiset.card_add, MI.size_add, Nat.cast_add, Nat.cast_add,
    Degree.grade_add, MI.weight_add, Multiset.map_add, Multiset.sum_add]
  rw [add_mul, add_add_add_comm, h, h', add_mul, add_sub_add_comm (d.size : ℝ), add_mul,
    sub_add_sub_comm, add_add_add_comm, add_add_add_comm (_ * _) (_ * _)]

private theorem settled_letter (i : Atom b) :
    Settled s (Degree.ofToken (.wave (b.weight i.2))) ({i} : Ink b.Wave) := by
  unfold Settled Wage.sum chargeFee
  rw [score_one, Multiset.card_singleton, Degree.grade_ofToken, MI.weight_basis,
    Multiset.map_singleton, Multiset.sum_singleton]
  simp only [Wage.token, wage, Degree.ofToken, MI.size_basis, Nat.cast_one]
  rw [sub_self, zero_mul, add_zero, add_zero, one_mul, one_mul, add_right_comm,
    add_sub_cancel_right]

private theorem settled_other (b : Book) (t : Token) (hv : t ≠ .venue)
    (hw : ∀ w, t ≠ .wave w) :
    Settled s (Degree.ofToken t) (0 : Ink b.Wave) := by
  unfold Settled Wage.sum chargeFee
  rw [score_one, Degree.grade_ofToken, MI.weight_basis]
  simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero, Nat.cast_zero,
    Degree.ofToken, MI.size_basis, Nat.cast_one, zero_mul, add_zero, zero_add,
    sub_zero, one_mul]
  cases t with
  | venue => exact (hv rfl).elim
  | wave w => exact (hw _ rfl).elim
  | shift => rfl
  | _ => exact (add_sub_cancel_right _ _).symm

private theorem settled_zero :
    Settled s 0 (0 : Ink b.Wave) := by
  simp [Settled, Wage.sum, chargeFee]

private theorem settled_waves :
    Settled s (waves b m) m := by
  induction m using Multiset.induction with
  | empty => rw [waves_zero]; exact settled_zero s
  | cons i m ih =>
    rw [← Multiset.singleton_add, waves_add, waves_singleton]
    exact settled_add s (settled_letter s i) ih

private theorem settled_extra (hv : d.grade .venue = 0)
    (hw : ∀ w, d.grade (.wave w) = 0) :
    Settled s d (0 : Ink b.Wave) := by
  induction d using MI.induction with
  | zero => exact settled_zero s
  | step d i ih =>
    obtain t|e := i
    · change Degree.grade (d + Degree.ofToken t) .venue = 0 at hv
      change ∀ w, Degree.grade (d + Degree.ofToken t) (.wave w) = 0 at hw
      simp only [Degree.grade_add, Degree.grade_ofToken, Pi.add_apply,
        Nat.add_eq_zero_iff] at hv hw
      rw [← add_zero (0 : Ink b.Wave)]
      refine settled_add s (ih hv.1 (fun w => (hw w).1)) (settled_other s b t ?_ ?_)
      · rintro rfl
        simpa using hv.2
      · rintro w rfl
        simpa using (hw w).2
    · exact e.elim

theorem bill (hc : Count b d m) (hv : d.grade .venue = 0) :
    score s d + m.card * s.volume =
      (wage s b).sum s d m - chargeFee (rent s) (overhead s) d m := by
  let e := d - waves b m
  have he : Settled s e (0 : Ink b.Wave) := by
    apply settled_extra
    · exact tsub_eq_zero_of_le (hv.le.trans (Nat.zero_le _))
    · exact fun w => tsub_eq_zero_of_le (hc w).le
  have h := settled_add s he (settled_waves s (m := m))
  rwa [show e + waves b m = d from tsub_add_cancel_of_le hc.waves_le, zero_add] at h

/-! ## Lower bounds -/

theorem tax_pos : 0 < tax s := by stamp_calc s.weight_pos []

theorem tax_lt : tax s < s.rCost := by stamp_calc s.weight_pos []

theorem sideCost_ge (e : ℤˣ) : s.rCost ≤ sideCost s e := by
  rcases Int.units_eq_one_or e with rfl|rfl
  · rw [sideCost_pos_side]
    stamp_calc s.weight_pos []
  · exact le_rfl

theorem sideCost_gross (w : Weight) : sideCost s w.side ≤ gross s w := by
  cases w with
  | resHi => change s.rCost ≤ s.L * s.rCost; stamp_calc s.weight_pos []
  | _ => exact le_rfl

theorem sideCost_salary (w : Weight) :
    sideCost s w.side - tax s ≤ salary s (.wave w) :=
  sub_le_sub (sideCost_gross s w) le_rfl

theorem salary_reset : s.rCost ≤ 2 * s.rCost - expense s := by
  stamp_calc s.weight_pos []

theorem salary_ge (t : Token) : s.rCost - tax s ≤ salary s t := by
  cases t with
  | wave w =>
    refine le_trans ?_ (sideCost_salary s w)
    exact sub_le_sub (sideCost_ge s w.side) le_rfl
  | pace e =>
    refine ((sub_le_self _ (tax_pos s).le).trans (salary_reset s)).trans ?_
    exact sub_le_sub (mul_le_mul_of_nonneg_left (sideCost_ge s e) zero_le_two) le_rfl
  | reset | venue => exact (sub_le_self _ (tax_pos s).le).trans (salary_reset s)
  | shift | thru | needle => rw [salary]; stamp_calc s.weight_pos []

theorem salary_pos (t : Token) : 0 < salary s t :=
  (sub_pos.mpr (tax_lt s)).trans_le (salary_ge s t)

theorem score_size (d : D) :
    d.size * (s.rCost - tax s) ≤ score s d := by
  induction d using MI.induction with
  | zero => simp
  | step d i ih =>
    obtain t|e := i
    · rw [MI.size_add, MI.size_basis, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        score_add, show MI.basis _ = Degree.ofToken t from rfl, score_one]
      exact add_le_add ih (salary_ge s t)
    · exact e.elim

theorem score_of_size {n : ℕ} (h : n ≤ d.size) :
    n * (s.rCost - tax s) ≤ score s d :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sub_nonneg.mpr (tax_lt s).le)).trans
    (score_size s d)

theorem score_of_ne_zero (h : d ≠ 0) : s.rCost - tax s ≤ score s d := by
  simpa only [Nat.cast_one, one_mul] using
    score_of_size s (show 1 ≤ d.size from MI.size_pos.mpr h)

theorem score_nonneg (d : D) : 0 ≤ score s d := by
  simpa only [Nat.cast_zero, zero_mul] using score_of_size s (Nat.zero_le d.size)

theorem score_mono (h : d ≤ d') : score s d ≤ score s d' := by
  rw [← tsub_add_cancel_of_le h, score_add]
  exact le_add_of_nonneg_left (score_nonneg s _)

theorem score_surplus (h : d < d') :
    score s d + (s.rCost - tax s) ≤ score s d' := by
  rw [← add_tsub_cancel_of_le h.le, score_add]
  exact add_le_add le_rfl (score_of_ne_zero s (fun h' => h.not_ge (tsub_eq_zero_iff_le.mp h')))

theorem score_letter {t : Token} (h : 0 < d.grade t) : salary s t ≤ score s d := by
  rw [← score_one]
  exact score_mono s (MI.basis_le_iff.mpr h)

/-! ## Using occurrences as lower bounds -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem letter_le {t : Token} {k : ℕ} (h : k ≤ d.grade t) :
    k • Degree.ofToken t ≤ d := by
  intro j
  rw [Degree.ofToken, Pi.smul_apply]
  by_cases hj : j = .inl t
  · rw [hj, MI.basis_self, smul_eq_mul, mul_one]
    exact h
  · rw [MI.basis_ne hj, smul_zero]
    exact Nat.zero_le _

theorem score_count {t : Token} {k : ℕ} (h : k ≤ d.grade t) :
    k * salary s t ≤ score s d := by
  rw [← score_one, ← score_nsmul]
  exact score_mono s (letter_le h)

theorem score_counts {t t' : Token} {k k' : ℕ} (h : k ≤ d.grade t)
    (h' : k' ≤ d.grade t') (hne : t ≠ t') :
    k * salary s t + k' * salary s t' ≤ score s d := by
  rw [← score_one, ← score_nsmul, ← score_one s t', ← score_nsmul, ← score_add]
  apply score_mono
  intro j
  rw [Pi.add_apply]
  by_cases hj : j = .inl t
  · subst j
    have hne' : (Sum.inl t : Tag Empty) ≠ .inl t' := fun e => hne (Sum.inl.inj e)
    rw [Pi.smul_apply k', show Degree.ofToken t' _ = 0 from MI.basis_ne hne', smul_zero, add_zero]
    exact letter_le h _
  · rw [Pi.smul_apply k, Degree.ofToken, MI.basis_ne hj, smul_zero, zero_add]
    exact letter_le h' j

omit [Request] [Design] [Forecast] in
theorem waves_mono (h : m ≤ m') :
    waves (σ := Empty) b m ≤ waves b m' := by
  obtain ⟨n, rfl⟩ := exists_add_of_le h
  rw [waves_add]
  exact le_self_add

omit [Request] [Design] [Forecast] in
theorem waves_lt (h : m < m') :
    waves (σ := Empty) b m < waves b m' := by
  refine lt_of_le_of_ne (waves_mono h.le) (fun e => ?_)
  have he := congrArg MI.size e
  rw [waves_size, waves_size] at he
  exact (Multiset.card_lt_card h).ne he

theorem score_card_of {p : ℝ} (hm : ∀ i ∈ m, p ≤ salary s (.wave (b.weight i.2))) :
    m.card * p ≤ score s (waves b m) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih =>
    rw [← Multiset.singleton_add, waves_add, waves_singleton, Multiset.card_add,
      Multiset.card_singleton, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      score_add, score_one]
    refine add_le_add (hm i (Multiset.mem_cons_self _ _)) (ih ?_)
    exact fun j hj => hm j (Multiset.mem_cons_of_mem hj)

theorem score_side (hc : Count b d m) {e : ℤˣ} (hs : ∀ i ∈ m, b.side i.2 = e)
    {k : ℕ} (h : k ≤ m.card) :
    k * (sideCost s e - tax s) ≤ score s d := by
  apply le_trans _ (score_mono s hc.waves_le)
  have h₀ : 0 ≤ sideCost s e - tax s :=
    sub_nonneg.mpr ((tax_lt s).le.trans (sideCost_ge s e))
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) h₀) ?_
  apply score_card_of
  intro i hi
  rw [← hs i hi]
  exact sideCost_salary s (b.weight i.2)

theorem score_nonwave (hc : Count b d m) {t : Token}
    (ht : 0 < d.grade t) (hw : ∀ w, t ≠ .wave w) :
    salary s t + score s (waves b m) ≤ score s d := by
  rw [← score_one, ← score_add]
  apply score_mono
  intro j
  rw [Pi.add_apply]
  by_cases hj : j = .inl t
  · subst j
    rw [waves_support, add_zero, Degree.ofToken, MI.basis_self]
    · exact ht
    · exact fun w h => hw w (Sum.inl.inj h)
  · rw [Degree.ofToken, MI.basis_ne hj, zero_add]
    exact hc.waves_le j

/-! ## Sufficient wages -/

theorem wage_strike (i : Atom b) :
    (wage s b).strike i ≤ gross s (b.weight i.2) - s.ny (s.v 230.48) := by
  change _ - tax s + rent s + s.volume ≤ _
  stamp_calc s.weight_pos []

theorem wage_pace (e : ℤˣ) :
    (wage s b).pace e ≤ sidePower s e - s.fy (s.v 210.9) := by
  change sidePower s e - expense s + _ ≤ _
  stamp_calc s.weight_pos []

theorem wage_reset :
    (wage s b).reset ≤ 2 * s.rCost - s.fy (s.v 210.9) := by
  change 2 * s.rCost - expense s + _ ≤ _
  stamp_calc s.weight_pos []

theorem wage_needle :
    (wage s b).needle ≤ signal s - s.fy (s.v 210.9) := by
  change signal s - expense s + _ ≤ _
  stamp_calc s.weight_pos []

theorem wage_thru :
    (wage s b).thru ≤ s.fy (s.v 231.66) := by
  change s.fy (s.v 231.65) + _ ≤ _
  stamp_calc s.weight_pos []

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Duty
