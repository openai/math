module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Bridge
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split

/-!
# Local operations on taps

We bound the pressure with certain taps (held classical values, row variables,
products and sums) in terms of the pressure with just the taps needed
to produce them. We use the coefficient-level branching rule. In every
case except addition we can make deterministic requests. Addition branches
by binomial expansion.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

-- To reduce tap-index type projections
attribute [local implicit_reducible] addTap addTaps

variable {R K L X : Type} [CommRing R] [Field K]
  (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)

/-! ## Single-tap formulas -/

/-- Payload series: the coefficients at fixed tap degrees.
Ignores the row part of its argument. -/
private def payload (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * series P l (T.powers d.2)

private lemma entry_eq (l : L) (d : Deg X T.I) :
    T.entry P w l d = MvPowerSeries.coeff d.1 (T.payload P w l d) := rfl

section
variable (a : Pair) (z : Signal R L X)

private lemma payload_addTap (l : L) (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).payload P w l d =
      T.payload P w l (splitTap d).1 * series P l z ^ (splitTap d).2 := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  simp only [AddEquiv.apply_symm_apply, payload]
  rw [splitTap_symm]
  simp only [powers_addTap, map_mul, map_pow, mul_assoc]

lemma score_split (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).score t d = T.score t (splitTap d).1 + (splitTap d).2 * a.b / t := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  rw [score_addTap, AddEquiv.apply_symm_apply]

lemma seat_addTap [Finite X] {s : Plane} {d e : Deg X (T.I ⊕ Unit)} :
    (T.addTap a z).seat.rel s d e ↔
      T.seat.rel s (splitTap d).1 (splitTap e).1 ∧
        (s = a.site → (splitTap d).2 = (splitTap e).2) := by
  rw [seat_rel, seat_rel]
  constructor
  · exact fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro h
    refine ⟨h.1.1, ?_⟩
    rintro (i | _)
    · exact h.1.2 i
    · exact h.2

end

variable [Graded.Law] [Finite L] [Finite X]

/-! ## Held values -/

lemma press_addTap_C (a : Pair) {z : L → R} (hz : T.label.center.Has a.site z)
    (ha : a.b = 0 ∨ z = 0) :
    (T.addTap a (Signal.C z)).press P t w ≤ T.press P t w := by
  refine press_le_pull P t _ _ w w (fun e => (splitTap e).1)
    (fun l e => z l ^ (splitTap e).2) le_rfl ?_ ?_ ?_ ?_
  · intro s _ _ h
    exact ((T.seat_addTap _ _).mp h).1
  · apply View.Has.pure (s := a.site)
    intro x y h
    exact congrArg₂ (fun (r : R) (n : ℕ) => r ^ n)
      (hz h.1) (((T.seat_addTap _ _).mp h.2).2 rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_C, ← map_pow, MvPowerSeries.coeff_mul_C,
      entry_eq, map_pow P.map]
    rfl
  · intro l e h
    rw [score_split]
    rcases ha with ha | rfl
    · simp [ha]
    · by_cases hn : (splitTap e).2 = 0
      · rw [hn]; simp
      · rw [Pi.zero_apply, zero_pow hn, map_zero, mul_zero] at h
        exact (h rfl).elim

/-! ## Row variables -/

omit [Graded.Law] [Finite L] [Finite X] in
lemma score_row_single (x : X) (n : ℕ) :
    T.score t (Finsupp.single x n, 0) = -(n * (T.row x).b / t) := by
  simp [score, neg_div]

lemma press_addTap_row (x : X) :
    (T.addTap (T.row x) (Signal.var x)).press P t w ≤ T.press P t w := by
  classical
  -- Request the row degree less the tapped power; if negative, output zero.
  refine press_le_pull P t _ _ w w
    (fun e => (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2))
    (fun _ e => if (splitTap e).2 ≤ e.1 x then 1 else 0) le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    obtain ⟨⟨hr, ht⟩, hp⟩ := (T.seat_addTap _ _).mp h
    refine ⟨?_, ht⟩
    intro y hy
    have he : d.1 y = e.1 y := hr y hy
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, he]
    split
    · subst y
      rw [hp hy]
    · rfl
  · apply View.Has.pure (s := (T.row x).site)
    intro d e h
    exact congrArg₂ (fun n m : ℕ => if n ≤ m then 1 else (0 : R))
      (((T.seat_addTap _ _).mp h.2).2 rfl) (h.2.1 x rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_var, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_mul_monomial]
    simp only [Finsupp.single_le_iff]
    split
    · rw [map_one]
      rfl
    · rw [map_zero, mul_zero]
  · intro l e h
    split at h
    next hn =>
      have he : (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2) +
          ((Finsupp.single x (splitTap e).2, 0) : Deg X T.I) = (splitTap e).1 :=
        Prod.ext (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)) (add_zero _)
      rw [score_split, ← congrArg (T.score t) he, map_add, score_row_single,
        neg_add_cancel_right]
    · rw [map_zero, mul_zero] at h
      exact (h rfl).elim

/-! ## Products -/

variable (x y : Signal R L X)

lemma press_addTap_mul (s : Plane) (a b : ℝ) :
    (T.addTap ⟨s, a + b⟩ (x * y)).press P t w ≤
      ((T.addTap ⟨s, a⟩ x).addTap ⟨s, b⟩ y).press P t w := by
  refine press_le_copy P t _ _ w w
    (fun e => splitTap.symm (splitTap.symm ((splitTap e).1, (splitTap e).2), (splitTap e).2))
    le_rfl ?_ ?_ ?_
  · intro r d e h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hn⟩, hn⟩
  · intro l e
    simp only [entry_eq, payload_addTap, map_mul, AddEquiv.apply_symm_apply, mul_pow, mul_assoc]
    rfl
  · intro l e _
    rw [score_split, score_addTap, score_addTap]
    simp only [mul_add, add_div, add_assoc, le_refl]

/-! ## Sums -/

lemma press_addTap_add (a : Pair) :
    (T.addTap a (x + y)).press P t w ≤ ((T.addTap a x).addTap a y).press P t w := by
  -- Branch on the exponent chosen for x, using a binomial multiplier.
  have hk {n j : ℕ} {c : K} (h : c * P.map (n.choose j) ≠ 0) : j ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hj
    exact h (by simp [Nat.choose_eq_zero_of_lt hj])
  refine press_le_branch P t _ _ w w
    (fun e j => splitTap.symm (splitTap.symm ((splitTap e).1, j), (splitTap e).2 - j))
    (fun d => (splitTap (splitTap d).1).2)
    (fun _ e j => (splitTap e).2.choose j)
    le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro e j
    simp only [AddEquiv.apply_symm_apply]
  · intro s p q h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h.2
    have hx := ((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.1).1).2
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hx⟩, fun e => congrArg₂ _ (hn e) (hx e)⟩
  · apply View.Has.pure (s := a.site)
    intro p q h
    exact congrArg₂ (fun n j : ℕ => (n.choose j : R))
      (((T.seat_addTap _ _).mp h.2.2).2 rfl)
      (((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.2.1).1).2 rfl)
  · intro l e
    exact (Finset.finite_toSet _).subset fun _ h => hk h
  · intro l e
    rw [finsum_eq_sum_of_support_subset _ (fun _ h => hk h)]
    rw [entry_eq, payload_addTap, map_add, add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [entry_eq, payload_addTap, AddEquiv.apply_symm_apply, map_natCast, ← mul_assoc]
    rw [← map_natCast (MvPowerSeries.C (σ := X) (R := K)), MvPowerSeries.coeff_mul_C]
    rfl
  · intro l e j h
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk h))
    rw [score_split, score_addTap, score_addTap, Nat.cast_sub hj, add_assoc, ← add_div,
      ← add_mul, add_sub_cancel]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
