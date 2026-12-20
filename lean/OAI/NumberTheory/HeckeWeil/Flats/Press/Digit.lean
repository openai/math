module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Transfer
public import Mathlib.Algebra.BigOperators.Fin

/-! Signed digit extraction. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

lemma digits_exist (n : ℕ) (z : ℤ) :
    ∃ f : Fin n → ℤ, (∀ i, |f i| ≤ 1) ∧
      (|z| < 2 ^ n → z = ∑ i, 2 ^ i.val * f i) := by
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp
  | succ n ih =>
    let h := if z < 0 then (z + 1) / 2 else z / 2
    obtain ⟨f, hf, eq⟩ := ih h
    refine ⟨Fin.cons (z - 2 * h) f, ?_, fun hz => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, abs_le]; unfold h; split <;> omega
      | succ i => rw [Fin.cons_succ]; exact hf _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
      Fin.val_succ, pow_succ', mul_assoc, ← mul_sum]
    rw [← eq]
    · ring
    rw [pow_succ, abs_lt] at hz; rw [abs_lt]
    unfold h; split <;> omega

variable {n : ℕ}

/-- Take digit plane `i` through the gate. -/
def Gate.digit (g : Gate D J) (i : Fin n) : Gate D J where
  w := g.w
  sign e x := (digits_exist _ (g.sign e x)).choose i

/-- Take a digit plane per gate. -/
def Row.digit (r : Row D B Y J) (i : B × Y → Fin n) : Row D B Y J where
  graph := r.graph
  gate z := (r.gate z).digit (i z)

lemma Row.digit_small (r : Row D B Y J) (i : B × Y → Fin n) : (r.digit i).Small :=
  fun z e x => (digits_exist n ((r.gate z).sign e x)).choose_spec.1 _

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

/-- Expand by digit assignment, yielding ternary rows. -/
lemma Row.digits (r : Row D B Y J) (h : ∀ z e x, |(r.gate z).sign e x| < 2 ^ n) (e) :
    r.eval e = ∑ i ∈ grid (fun _ : B × Y => (univ : Finset (Fin n))),
      2 ^ (∑ z, (i z).val) * (r.digit i).eval e := by
  let sign (x) z (d : Fin n) :=
    ((r.gate z).digit d).sign (e z) (r.graph.feed x z)
  calc
    _ = ∑ x ∈ r.input, ∏ z, ∑ d : Fin n, 2 ^ d.val * sign x z d := by
      refine sum_congr rfl fun x _ => prod_congr rfl fun z _ =>
        (digits_exist n _).choose_spec.2 (h z _ _)
    _ = _ := by
      simp_rw [prod_sum_grid, prod_mul_distrib, prod_pow_eq_pow_sum]
      rw [sum_comm]; simp_rw [← mul_sum]; rfl

namespace Exchange

variable (x : Exchange g k D D' B Y J)

/-- Digit expansion after regrouping. -/
lemma next (ok : x.OK) (h : ∀ z, (x.batch z).pile * 2 < n) (e) :
    x.row.contract x.sheet e =
      ∑ i ∈ grid (fun _ : Cell g B Y => (univ : Finset (Fin n))),
        2 ^ (∑ z, (i z).val) * (x.raw.digit i).eval (x.nextExt e) := by
  rw [← x.exchange e ok]
  have hx := x.raw.digits (n := n) (fun z e y =>
    ((x.batch z).gate_bound (fun c => ok (x.plan.pullNode (z, c)).1) e y).trans_lt
      (pow_lt_pow_right₀ (by decide) (by simpa [mul_two] using h z))) (x.nextExt e)
  exact hx

end OAI.NumberTheory.HeckeWeil.Flats.Press.Exchange
