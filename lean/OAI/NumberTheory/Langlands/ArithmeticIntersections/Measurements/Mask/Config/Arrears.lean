module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Tariff

/-!
# Arrears of remaining side upgrades

An arrear here is non-positive (current threshold relative to target,
capped at zero). On deleting a term of a family, the total arrears
except the worst improve by minus the arrear of that term *capped
in magnitude by the worst remaining*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Config

open Vertical Filter MeasureTheory

variable {I J W : Type} {r : Config I J W}
variable (r) (B : ℝ) (i : I) (s : Bool)

/-- Individual side arrear. -/
def due (j : J) (q : Plane) : ℝ := min 0 (r.F i s j q - B)

/-- Worst remaining arrear (head and side indices T). -/
def worst (T : Finset J) (q : Plane) : ℝ :=
  T.fold min (min 0 (r.head i q - B)) (fun j => r.due B i s j q)

@[simp] lemma worst_empty (q) : r.worst B i s ∅ q = min 0 (r.head i q - B) := by simp [worst]

lemma worst_insert [DecidableEq J] {T : Finset J} {j} (hj : j ∉ T) (q) :
    r.worst B i s (insert j T) q = min (r.due B i s j q) (r.worst B i s T q) := by
  simp [worst, Finset.fold_insert hj]

lemma le_worst {b T q} : b ≤ r.worst B i s T q ↔
    b ≤ 0 ∧ b ≤ r.head i q - B ∧ ∀ j ∈ T, b ≤ r.F i s j q - B := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert j T hj ih =>
    rw [worst_insert _ _ _ _ hj, due, le_min_iff, le_min_iff, ih, Finset.forall_mem_insert]
    tauto

lemma worst_spec (T q) :
    r.worst B i s T q ≤ 0 ∧
    r.worst B i s T q ≤ r.head i q - B ∧
    ∀ j ∈ T, r.worst B i s T q ≤ r.F i s j q - B :=
  (r.le_worst ..).mp le_rfl

lemma worst_univ [Fintype J] [Nonempty J] (q) :
    r.worst B i s Finset.univ q = min 0 (r.low i s q - B) := by
  refine eq_of_forall_le_iff fun b => ?_
  rw [le_worst, low]
  simp only [Finset.mem_univ, forall_true_left, le_min_iff, le_sub_iff_add_le]
  rw [le_ciInf_iff (Set.finite_range _).bddBelow]

/-- Potential: amount needed to settle all but worst. -/
def debt (T : Finset J) (q : Plane) : ℝ :=
  r.worst B i s T q - r.worst B i s ∅ q - ∑ j ∈ T, r.due B i s j q

@[simp] lemma debt_empty (q) : r.debt B i s ∅ q = 0 := by simp [debt]

lemma debt_insert [DecidableEq J] {T : Finset J} {j} (hj : j ∉ T) (q) :
    r.debt B i s (insert j T) q =
      (0 - max (r.due B i s j q) (r.worst B i s T q))⁺ + r.debt B i s T q := by
  rw [posPart_eq_self.mpr (sub_nonneg.mpr (max_le (show r.due B i s j q ≤ 0 from min_le_left ..) (r.worst_spec ..).1)),
    debt,debt,worst_insert _ _ _ _ hj,Finset.sum_insert hj]
  linarith [min_add_max (r.due B i s j q) (r.worst B i s T q)]

def balance (T : Finset J) : ℝ :=
  ∫ q in r.band s, r.debt B i s T q ∂(Λ Plane)

namespace Valid

variable [Fintype W] {r}

lemma tDue (hr : r.Valid) (B i s j) : r.Tariff s (r.due B i s j) :=
  (hr.tConst _).min ((hr.tF ..).sub (hr.tConst _))

lemma tWorst (hr : r.Valid) (B i s T) : r.Tariff s (r.worst B i s T) := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [funext (r.worst_empty _ _ _)]
    exact (hr.tConst _).min ((hr.tHead i).sub (hr.tConst _))
  | insert _ _ hj ih =>
    rw [funext (r.worst_insert _ _ _ hj)]
    exact (hr.tDue ..).min ih

lemma int_debt (hr : r.Valid) (B i s T) :
    IntegrableOn (r.debt B i s T) (r.band s) (Λ Plane) :=
  ((hr.tWorst ..).int.sub (hr.tWorst ..).int).sub
    (integrable_finsetSum _ (fun _ _ => (hr.tDue ..).int))

lemma balance_insert [DecidableEq J] (hr : r.Valid) (B i s) {T : Finset J} {j} (hj : j ∉ T) :
    r.balance B i s (insert j T) =
      r.jump s (fun _ => 0) (fun q => max (r.due B i s j q) (r.worst B i s T q)) +
        r.balance B i s T := by
  rw [balance,funext (r.debt_insert _ _ _ hj),integral_add]
  · rfl
  · exact ((hr.int_const ..).sub (((hr.tDue ..).max (hr.tWorst ..)).int)).pos_part
  · exact hr.int_debt ..

end Valid

end Config

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
