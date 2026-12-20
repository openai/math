module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Mer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Marks
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Complete

/-!
# The two axis sections on jets and bands

Our x,y,w are raw sections. The expansions of y and w are `axis`
(selected by side .Y or .W). Product yw expands to `prodAxis`.
Lemmas here for these jets themselves, including invertibility:
those three are units in Laurent jets, though not vertical units.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf


namespace Jet

open BFlag

variable {k S : Type} [Field k] {d n : ℕ} {w : Option ℕ}

@[simp]
lemma spot_lamp (s : Mark d) (b : Side) : spot s (lamp b : Jet k (Mark d) n w) =
    if s.1 = b then 1 else 0 := by
  rw [lamp, spot, reindex_cn]
  split <;> simp [*, ← Pi.one_def, ← Pi.zero_def]

@[simp] lemma spot_axis (s : Mark d) (b : Side) : spot s (axis b : Jet k (Mark d) n w) =
    if s.1 = b then t 1 else 1 - t 1 := by
  rw [axis, map_add, map_mul, map_mul, map_sub, spot_lamp]
  split <;> simp

lemma lamp_Y_add_W : (lamp .Y + lamp .W : Jet k (Mark d) n w) = 1 := by
  refine ext_spot fun s ↦ ?_
  rw [map_add, spot_lamp, spot_lamp, map_one]
  cases s.1 <;> simp

lemma axis_Y_add_W : (axis .Y + axis .W : Jet k (Mark d) n w) = 1 := by
  refine ext_spot fun s ↦ ?_
  rw [map_add, spot_axis, spot_axis, map_one]
  cases s.1 <;> simp

lemma lamp_idem (b : Side) : IsIdempotentElem (lamp b : Jet k (Mark d) n w) := by
  unfold IsIdempotentElem
  refine ext_spot fun s ↦ ?_
  rw [map_mul, spot_lamp]
  split <;> simp

lemma lamp_mul_eq_iff (b : Side) {z z' : Jet k (Mark d) n w} :
    lamp b * z = lamp b * z' ↔ ∀ s : Mark d, s.1 = b → spot s z = spot s z' := by
  constructor
  · intro h s hs
    simpa [hs] using congrArg (spot s) h
  · intro h
    refine ext_spot fun s ↦ ?_
    by_cases hs : s.1 = b
    · rw [map_mul, map_mul, h s hs]
    · simp [hs]

lemma lamp_mul_zero_iff (b : Side) {z : Jet k (Mark d) n w} :
    lamp b * z = 0 ↔ ∀ s : Mark d, s.1 = b → spot s z = 0 := by
  simpa using lamp_mul_eq_iff (z := z) (z' := 0) b

@[simp]
lemma reindex_prodAxis {S' : Type} (f : S' → S) :
    reindex f (prodAxis : Jet k S n w) = prodAxis := by simp [prodAxis]

lemma axis_mul_axis {b b' : Side} (h : b ≠ b') :
    (axis b * axis b' : Jet k (Mark d) n w) = prodAxis := by
  refine ext_spot fun s ↦ ?_
  rw [map_mul, spot_axis, spot_axis]
  cases b <;> cases b' <;> try contradiction
  all_goals cases s.1 <;> simp [prodAxis, mul_comm]

lemma prodAxis_isUnit : IsUnit (prodAxis : Jet k S n) :=
  (t_isUnit _).mul unit_one_sub_t

lemma axis_isUnit (b : Side) : IsUnit (axis b : Jet k (Mark d) n) := by
  have h : IsUnit (axis .Y * axis .W : Jet k (Mark d) n) := by
    rw [axis_mul_axis (by decide)]
    exact prodAxis_isUnit
  rw [IsUnit.mul_iff] at h
  cases b
  · exact h.1
  · exact h.2

lemma vert_prodAxis : Vert 1 (prodAxis : Jet k S n w) :=
  vert_t.mul_right (Bound.one.sub (vert_t.mono zero_le_one))

lemma hor_prodAxis : Hor 1 (prodAxis : Jet k S n w) := vert_prodAxis.toHor

lemma bound_lamp (b : Side) {D} : Bound D 0 (lamp b : Jet k (Mark d) n w) :=
  bound_cn _

lemma vert_axis (b : Side) : Vert 0 (axis b : Jet k (Mark d) n w) :=
  ((bound_lamp b).mul_right (vert_t.mono zero_le_one)).add
    ((Bound.one.sub (bound_lamp b)).mul_right (Bound.one.sub (vert_t.mono zero_le_one)))

lemma hor_axis (b : Side) : Hor 0 (axis b : Jet k (Mark d) n w) := (vert_axis b).toHor

lemma vert_prodAxis_pow_mul {m : ℤ} (r : ℕ) (z : Jet k S n) :
    (prodAxis ^ r * z).Vert m ↔ z.Vert (m-r) := by
  rw [prodAxis, mul_pow, t_pow_one, mul_assoc, vert_t_mul]
  exact bound_geom_mul vert_t r

lemma hor_prodAxis_pow_mul {m : ℤ} (r : ℕ) (z : Jet k S n) :
    (prodAxis ^ r * z).Hor m ↔ z.Hor (m-r) := by
  rw [prodAxis, mul_pow, t_pow_one, mul_assoc, hor_t_mul]
  exact bound_geom_mul vert_t r

@[simp] lemma cut_lamp {n'} (h : n' ≤ n) (b : Side) :
    cut h (lamp b : Jet k (Mark d) n w) = lamp b := by simp [lamp]

@[simp] lemma cut_axis {n'} (h : n' ≤ n) (b : Side) :
    cut h (axis b : Jet k (Mark d) n w) = axis b := by simp [axis]

@[simp] lemma cut_prodAxis {n'} (h : n' ≤ n) :
    cut h (prodAxis : Jet k S n w) = prodAxis := by simp [prodAxis]

@[simp] lemma paint_lamp (m : ℕ) (b : Side) :
    paint m (lamp b : Jet k (Mark d) n) = lamp b := paint_cn ..

@[simp] lemma paint_axis (m : ℕ) (b : Side) :
    paint m (axis b : Jet k (Mark d) n) = axis b := by
  unfold axis
  rw [map_add, paint_mul m (bound_lamp _) (hor_t.mono zero_le_one),
    paint_mul m (Bound.one.sub (bound_lamp _)) (Bound.one.sub (hor_t.mono zero_le_one))]
  simp

@[simp] lemma paint_prodAxis (m : ℕ) :
    paint m (prodAxis : Jet k S n) = prodAxis := by
  unfold prodAxis
  rw [paint_mul m (hor_t.mono zero_le_one) (Bound.one.sub (hor_t.mono zero_le_one))]
  simp

@[simp] lemma inflate_lamp (q : ℕ) [NeZero q] {n'} (h : n' ≤ q*n) (b : Side) :
    inflate q h (lamp b : Jet k (Mark d) n) = lamp b := inflate_cn ..

@[simp] lemma bandInflate_lamp (q : ℕ) [NeZero q] {n' m m'} (h : n' ≤ q*n) (hm : m' ≤ q*m)
    (b : Side) : bandInflate q h hm (lamp b : Band k (Mark d) n m) = lamp b :=
  bandInflate_cn ..

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
