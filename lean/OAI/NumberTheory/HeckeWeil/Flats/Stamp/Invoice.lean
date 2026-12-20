module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Emit

/-!
# Summing invoices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open scoped Classical

open Ribbon

namespace Engine

variable (E : Engine)

variable {d : E.M.A → ℕ}

/-- Pad payload stock. -/
def expand (v : Stock d) : E.BusMap :=
  fun a => padTo E.w (v a)

/-- Shuffle payload to leaves. -/
def allocate (t : E.Tag) :
    Stock (E.payload t) ≃ (∀ i, Stock (E.leaf i (t i)).width) :=
  (Equiv.piCongrRight (fun a => dynamic (E.slots t a) (n := E.payload t a) rfl)).trans
    (Equiv.piComm _)

lemma output_exp (t s x) (v : Stock (E.payload t)) :
    E.output s t x (E.expand v) =
      ∏ i, (E.leaf i (t i)).sign s (E.pins i x) (E.allocate t v i) := by
  unfold output cellSign
  dsimp only
  refine Finset.prod_congr rfl fun i _ => congrArg _ (funext fun a => ?_)
  exact gather_pad (E.slots t a) rfl
    ((Nat.le_add_left ..).trans (E.packed_le t a)) (v a) i

/-- Value of a tag. -/
def value (x : E.Input) (t : E.Tag) :=
  ∏ i, (E.leaf i (t i)).ticket (E.pins i x)

lemma output_sum (t x) :
    2 ^ (E.code t).exponent.val * (∑ v : Stock (E.payload t),
        ∏ s, (E.output s t x (E.expand v) : ℚ)) = E.value x t := by
  simp only [value, Leaf.ticket, Finset.prod_mul_distrib]
  congr 1
  · change 2 ^ (∑ i, (E.leaf i (t i)).exponent) = _
    induction Finset.univ (α := E.T.I) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]
  · unfold Term.core
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (E.allocate t) _ _ (fun v => ?_)
    simp only [output_exp, cast_sign_prod]
    exact Finset.prod_comm

variable {k : E.Code}

/-- Split load into header and remaining stock. -/
def partitionLoads (e : ∀ a, E.head a + d a = (k.width a).val) :
    Load k ≃ Stock E.head × Stock d :=
  (Equiv.piCongrRight (fun a => split (e a))).trans
    (Equiv.arrowProdEquivProdArrow ..)

lemma digit_partition (e : ∀ a, E.head a + d a = (k.width a).val)
    (x s) (y : Load k) :
    E.form.digit k x y s = E.emit s k x (E.partitionLoads e y).1
      (E.expand (E.partitionLoads e y).2) := by
  simp only [Form.digit, form]
  exact congrArg₂ _
    (funext fun a => take_pad (e a) (E.head_le a) (y a))
    (funext fun a => drop_pad (e a) (k.width a).is_le (y a))

/-- Each valid ticket realizes exactly the tags with that key. -/
lemma invoice (hk : E.valid k) (x) : E.form.ticket k x =
    ∑ t, if E.code t = k then E.value x t else 0 := by
  let d a := (k.width a).val - E.head a
  have e a : E.head a + d a = (k.width a).val := Nat.add_sub_of_le (hk.1 a)
  unfold Form.ticket
  rw [Fintype.sum_equiv (E.partitionLoads e) _
      (fun v => ∏ s, (E.emit s k x v.1 (E.expand v.2) : ℚ))
      (by simp [E.digit_partition e]), Fintype.sum_prod_type, Finset.sum_comm]
  simp only [emit_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases c : E.code t = k
  · simp only [ite_eq_left c]
    have dd : d = E.payload t := funext fun a =>
      Nat.add_left_cancel ((e a).trans (by rw [← c]; rfl))
    rw [dd, ← c, E.output_sum]
  · simp [c]

lemma transfer (x) (f : E.Code → ℚ) :
    (∑ k : E.form.Choice, E.form.ticket k.val x * f k.val) =
      ∑ t, E.value x t * f (E.code t) := by
  simp only [show ∀ k : E.form.Choice, E.form.ticket k.val x = _ from
    fun k => E.invoice (show E.valid k.val from k.prop) x,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single (⟨E.code t, E.valid_code t⟩ : E.form.Choice)]
  · simp
  · intro k ne; simp [show E.code t ≠ k.val from fun e => ne (Subtype.ext e.symm)]

lemma total (x) : ∑ k : E.form.Choice, E.form.ticket k.val x = ask x := by
  have eq := E.transfer x (fun _ => 1)
  simp only [mul_one, value] at eq
  rw [eq, ← Fintype.prod_sum (fun i t => (E.leaf i t).ticket (E.pins i x)), ← E.pins_ask]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← (E.runs.good i).total]
  simpa only [leaf, mul_one] using! (E.T.block i).read_sum
    (E.runs.good i).nonempty (E.pins i x) (fun _ _ => 1)

lemma balance (x) : Balance E.L E.H (E.N * E.r.mass)
    (fun k : E.form.Choice => k.val.lo.val)
    (fun k => k.val.hi.val) (fun k => E.form.ticket k.val x) := by
  have sub (i) : Balance E.L E.H (E.N * (E.T.req i).mass)
      (fun t => (E.leaf i t).lo) (fun t => (E.leaf i t).hi)
      (fun t => (E.leaf i t).ticket (E.pins i x)) :=
    ((E.runs.good i).balance (E.pins i x)).transfer ((E.T.block i).read_sum _ _)
  refine ((Balance.pi sub).mono (n := E.N * E.r.mass) (by
    rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ E.T.mass)).transfer (fun t => ?_)
  exact E.transfer x (fun k => t k.lo.val k.hi.val)

end Engine

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
