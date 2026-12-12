module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Bounds

/-!
# GrowthBounds norm helpers

Credits as throughout (`debit` also patterned on
`OAI.NumberTheory.Transcendence.Shared.TensorAnalysis.norm_mulVec_le_card`).
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

omit [DecidableEq n] in
lemma debit {R : Type} [NormedRing R] (x y : Matrix n n R) :
    ‖x * y‖ ≤ Fintype.card n * (‖x‖ * ‖y‖) := by
  refine (norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [mul_apply]
  exact (norm_sum_le_of_le _ fun k _ => (norm_mul_le ..).trans (mul_le_mul
    x.norm_entry_le_entrywise_sup_norm y.norm_entry_le_entrywise_sup_norm
    (norm_nonneg _) (norm_nonneg _))).trans (by simp)

lemma debit_one : ‖(1 : Matrix n n ℂ)‖ ≤ 1 :=
  (norm_le_iff zero_le_one).mpr fun i j => by simp [one_apply]; split <;> simp

lemma both_inv {R : Type} [NormedRing R] (x : GL n R) :
    both x⁻¹ = both x := by rw [both, both, inv_inv, max_comm]

lemma both_mul {R : Type} [NormedRing R] (x y : GL n R) :
    both (x * y) ≤ Fintype.card n * (both x * both y) := by
  have h (x y : GL n R) : ‖(x * y).val‖ ≤ Fintype.card n * (both x * both y) :=
    (debit _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left ..) (le_max_left ..)
      (norm_nonneg _) ((norm_nonneg _).trans (le_max_left ..))) (Nat.cast_nonneg _))
  refine max_le (h x y) ?_
  rw [_root_.mul_inv_rev, mul_comm (both x)]
  simpa only [both_inv] using h y⁻¹ x⁻¹

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

open Matrix HodgeMetric
open scoped Matrix.Norms.Elementwise

variable {m K : ℕ} {r : ThermalInput} {s t : GrowthTerm}
variable {n : Type} [Fintype n]
variable {x y : ℝ}

namespace WithinBound

lemma zup (h : WithinBound r x t) : x ≤ (r.scale : ℝ) ^ t.eval r.m :=
  (le_abs_self _).trans h.abs_le

lemma zmax (h : WithinBound r x s) (k : WithinBound r y t) : WithinBound r (Max.max x y) (s.join t) :=
  (le_total x y).elim (fun e => by rw [max_eq_right e]; exact k.of_right)
    (fun e => by rw [max_eq_left e]; exact h.of_left)

lemma znorm {A : Matrix n n ℂ} (h : WithinBound r A t) : WithinBound r ‖A‖ t := by
  change |_| ≤ _
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (norm_le_iff (pow_nonneg r.scale.nonneg _)).mpr h

lemma zbound {A : Matrix n n ℂ} (h : WithinBound r x t) (b : ‖A‖ ≤ x) :
    WithinBound r A t :=
  (norm_le_iff (pow_nonneg r.scale.nonneg _)).mp (b.trans h.zup)

lemma zboth [DecidableEq n] {D : GL n ℂ} (h : WithinBound r D t) :
    WithinBound r (both D) t := by
  change |_| ≤ _
  rw [both, abs_of_nonneg ((norm_nonneg _).trans (le_max_left ..))]
  exact max_le h.val.znorm.zup h.unitInv.val.znorm.zup

lemma zprice [DecidableEq n] {D : GL n ℂ} (h : WithinBound r x t) (b : both D ≤ x) :
    WithinBound r D t :=
  ⟨h.zbound ((le_max_left ..).trans b), h.zbound ((le_max_right ..).trans b)⟩

lemma zgl [DecidableEq n] {q} {x y : GL n ℂ} (hc : WithinBound r (Fintype.card n) q)
    (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x * y) ((dotBill.{0,0} ℂ q s t).join (dotBill.{0,0} ℂ q t s)) :=
  .unit (.matMul hc hx.val hy.val) (.matMul hc hy.unitInv.val hx.unitInv.val)

lemma zthaw {X : Type} [HeightBound X] {a : X} (h : WithinBound ⟨m,.two⟩ a t) (b : Scale) :
    WithinBound ⟨m,b⟩ a t := h.rescale _ b.two_le

lemma zceiling : BoundExists fun u => ∀ {m} {x : ℝ}, WithinBound ⟨m,.two⟩ x t →
    x ≤ (u.eval m : ℝ) := by
  start_ticket; intro m x h
  have hn : WithinBound ⟨m,.two⟩ (t.eval m) t := le_rfl
  have hp := (WithinBound.fixed (x := (2 : ℕ))).pow hn
  refine h.zup.trans ?_
  change (2:ℝ) ^ t.eval m ≤ _
  exact_mod_cast hp.le

lemma zexp : BoundExists fun u => ∀ {m} {x : ℝ}, WithinBound ⟨m,.two⟩ x t →
    WithinBound ⟨m,.two⟩ (Real.exp x) u := by
  start_ticket; intro m x h
  have hn : WithinBound ⟨m,.two⟩ ((zceiling (t := t)).bill.eval m) (zceiling (t := t)).bill := le_rfl
  apply ((WithinBound.fixed (x := Real.exp 1)).pow hn).of_le (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, mul_one]
  exact Real.exp_le_exp.mpr (zceiling.pay h)

lemma zpay {v} (h : WithinBound ⟨m,.two⟩ x t) (w : CostControl m K v)
    (s : Slot (zceiling (t := t)).bill v := by find_slot) :
    x ≤ K :=
  (zceiling.pay h).trans (Nat.cast_le.mpr (s w))

end WithinBound
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds
