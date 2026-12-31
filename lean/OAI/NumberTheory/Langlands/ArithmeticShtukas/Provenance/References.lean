module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Reference times on a value of the cap

Let V be the reference volume of the chain; quotient Euler
readings by V and return a square root for a cap. This file
implements this rule at the end of a cap calculation, so:
the input value z is the reading in folded volume-one convention.
This changes units only (no motion of objects).
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F}


variable (g) (p : Nat.Primes) (f : Fold g.d.Leg) (r : g.d.Leg → ℝ)

/-- Reference volume of the chain (no auxiliaries). -/
def volume : ℝ :=
  ∏ j, (Real.exp (r j) * (p : ℝ) ^ (-f.turn j)) ^ g.clock.dim (.inl j)

/-- Cap in units of these references, for a middle reading z
calculated in volume-one units. -/
def capIn (z : ℂ) : ℂ :=
  Real.sqrt (volume g p f r) * (z / volume g p f r)

lemma volume_eq :
    volume g p f r = g.clock.vol (r - f.lag p) := by
  unfold volume ClockData.vol
  have h : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Pi.sub_apply,Fold.lag, Real.exp_sub, ← Real.log_zpow,
    Real.exp_log (zpow_pos h _), zpow_neg, div_eq_mul_inv]

lemma capIn_eq (z : ℂ) :
    capIn g p f r z = g.amp (r - f.lag p) * z := by
  rw [capIn, volume_eq, Config.amp, ← Real.sqrt_div_self, Complex.ofReal_div]
  ring

lemma capIn_shift (s : g.d.Leg → ℝ) (z : ℂ) :
    capIn g p f (r+s) z = g.amp s * capIn g p f r z := by
  rw [capIn_eq, capIn_eq, add_comm r s, add_sub_assoc, Config.amp_add, Complex.ofReal_mul, mul_assoc]

open scoped Classical in
lemma capIn_step (i : g.d.Leg) (t : ℝ) (z : ℂ) :
    capIn g p f (r + Pi.single i t) z =
      Real.exp (- (g.clock.dim (.inl i) : ℝ) * t / 2) * capIn g p f r z := by
  have e : (g.clock.dim (.inl i) : ℝ) = g.n - 1 :=
    Nat.cast_pred (by have := g.hn; omega)
  rw [capIn_shift, Config.amp_formula, e, div_mul_eq_mul_div]
  simp [Pi.single_apply]

lemma capIn_restored (z : ℂ) :
    capIn g p f (r + f.lag p) z = g.amp r * z := by
  rw [capIn_eq, add_sub_cancel_right]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
