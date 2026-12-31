module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# A focus-slot lower bound by two capacity claims

A growing charge `χ w S` can propagate to the reduced quotient.
Its two losses are bounded by capacities on the kernel and negatively
shifted quotient. Used for the windows PP proof.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) [R.Coherent] {X Y Z : R.C}

/-- Propagate a charge across a quotient, paying out of the kernel. -/
theorem chi_claim {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (w : ℝ) {W} {i : Mor W Y} (hi : i.Monic) :
    R.chi w W ≤ R.capacity w X + R.chi w (i ≫ₐ g).range.obj := by
  -- As in capacity_exact
  let m := i ≫ₐ g
  have hz : (m.ker.incl ≫ₐ i) ≫ₐ g = 0 := by
    rw [Mor.seq_assoc]; exact m.exact_ker.seq_eq_zero
  have hi : (h.exact.lift h.monic _ hz).Monic :=
    Mor.Monic.of_seq (g := f) (by
      rw [h.exact.lift_seq]; exact m.ker.incl_monic.seq hi)
  rw [chi, R.deg_exact m.short_factor, R.rk_exact m.short_factor, mul_add, add_add_add_comm]
  exact add_le_add (R.monic_le_capacity w hi) le_rfl

namespace Place

variable {R} (v : R.Place)

theorem claim_window [IsBundle Z] {f : Mor X Y} {g : Mor Y Z} (h : ShortExactA f g)
    (w : ℝ) {d : ℝ} (hd : 0 ≤ d) (S : Sb Y) :
    R.chi w S.obj ≤ R.capacity w X + (R.capacity (w - v.weight * d) Z +
      R.deg (((v.reduce (-d) 0).map g).push ((v.reduce (-d) 0).sub S)).obj) := by
  have h₁ := R.chi_claim (v.shift_exact 0 h) w ((v.shift_exact 0).map_monic S.incl_monic)
  rw [chi_shift, capacity_shift, mul_zero, add_zero] at h₁
  refine h₁.trans (add_le_add le_rfl ?_)
  have h₂ := R.chi_claim (v.proj_short (neg_nonpos.mpr hd) Z) w
    (((v.shift 0).map S.incl ≫ₐ (v.shift 0).map g).range.incl_monic)
  rw [capacity_shift, mul_neg, ← sub_eq_add_neg,
    Mor.range_seq (Sb.incl _) _, Sb.range_incl, ← Mor.range_seq, Mor.seq_assoc, proj_nat,
    ← Mor.seq_assoc, proj_nat, Mor.seq_assoc, (v.proj_epic _ _ _).range_seq,
    Mor.range_seq _ ((v.reduce ..).map _)] at h₂
  simpa [chi, AF.sub] using h₂

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
