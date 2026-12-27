module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex.Arc

/-!
# Two-variable direction on the unit group
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex
open PowerSeries Brand
open scoped PowerSeries.WithPiTopology
open Nat (Primes)


variable [Plate] (p : Primes)

abbrev order := Nat.card (GLabel p)
def mult := order p * rad p

theorem mult_ne : mult p ≠ 0 := mul_ne_zero Nat.card_pos.ne' (rad_pos p).ne'

theorem exists_read (u : (O p)ˣ) : ∃ z, enter p z = u ^ mult p := by
  apply enter_exists
  obtain ⟨a,ha⟩ := red_dvd p ((u ^ order p).val - 1) (by
    rw [map_sub, map_one, sub_eq_zero, ← val_redLabelOne, map_pow,
      show redLabelOne p u ^ order p = 1 from pow_card_eq_one', Units.val_one])
  rw [mult, pow_mul, Units.val_pow_eq_pow_val (u ^ order p), sub_eq_iff_eq_add.mp ha,
    q0, Nat.cast_mul, Brand.rad]
  split
  · rename_i h
    rw [show (p.val : O p) = (2 : ℕ) by exact_mod_cast h]
    exact ⟨a^2+a, by push_cast; ring⟩
  · exact ⟨a, by simp⟩

def digit (u : (O p)ˣ) := (exists_read p u).choose

theorem enter_digit (u) : enter p (digit p u) = u ^ mult p :=
  (exists_read p u).choose_spec

theorem continuous_digit : Continuous (digit p) := by
  apply ((continuous_enter p).isClosedEmbedding (enter_injective p)).isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, enter_digit]
  fun_prop

@[simp] theorem digit_enter (z : O p) : digit p (enter p z) = mult p * z :=
  enter_injective p (by rw [enter_digit, enter_nat])

theorem digit_mul (u v) : digit p (u*v) = digit p u + digit p v :=
  enter_injective p (by rw [enter_digit, enter_add, enter_digit, enter_digit, mul_pow])

theorem digit_pow (u) (n : ℕ) : digit p (u^n) = n * digit p u :=
  enter_injective p (by rw [enter_digit, enter_nat, enter_digit, pow_right_comm])

@[simp] theorem digit_one : digit p 1 = 0 :=
  enter_injective p (by rw [enter_digit, enter_zero, one_pow])

theorem digit_div (u v) : digit p (u/v) = digit p u - digit p v := by
  rw [eq_sub_iff_add_eq, ← digit_mul, div_mul_cancel]

theorem digit_torsion {u} {n : ℕ} (hn : n ≠ 0) (he : u^n = 1) : digit p u = 0 := by
  have : (n : ℤ_[p]) • digit p u = 0 := by
    rw [Algebra.smul_def, map_natCast, ← digit_pow, he, digit_one]
  exact (smul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hn)

omit [Plate] in
theorem q0_real : (q0 p : ℤ_[p]) = (p.val : ℤ_[p]) ^ rad p := by
  rw [q0, Nat.cast_mul, rad]
  split
  · rename_i h
    rw [sq]; congr 1
    exact_mod_cast h.symm
  · simp

theorem enter_real (x : ℤ_[p]) :
    enter p (algebraMap ℤ_[p] (O p) x) = plain (principal p (Multiplicative.ofAdd x)) := by
  induction x using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_enter p).comp continuous_scalar)
      (continuous_plain.comp (continuous_principal p))
  | ih n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, map_add, map_one, enter_add, ih, ofAdd_add,
        map_mul, map_mul, principal_one]
      congr 1
      apply Units.ext
      simp [enter, arc, groupLike_one, q0_real]

theorem digit_real (u : ℤ_[p]ˣ) :
    digit p (plain u) = mult p *
      algebraMap ℤ_[p] (O p) (Brand.index p u).toAdd := by
  conv_lhs => rw [← Brand.multiply p u]
  rw [map_mul, digit_mul, digit_torsion p (period_pos p).ne'
    (by rw [← map_pow, teich_period, map_one]), zero_add,
    ← digit_enter, enter_real]
  rfl

theorem digit_im (u : (O p)ˣ) :
    (digit p (star u)).im = -(digit p u).im := by
  have h : ((digit p u) + digit p (star u)).im = 0 := by
    rw [← digit_mul, ← show plain (gN u) = u * star u from Units.ext (gN_in _),
      digit_real]
    simp
  rw [QuadraticAlgebra.im_add] at h
  exact eq_neg_of_add_eq_zero_right h

open Classical in
/-- Unit scaling in all cases. Choose scaling to normalize substitution
at `q0` when possible (in particular for p good here away from a finite set). -/
def amp : ℤ_[p] :=
  if IsUnit (2 * mult p : ℤ_[p]) then Ring.inverse (2 * mult p) else 1

theorem amp_unit : IsUnit (amp p) := by
  unfold amp; split
  · rename_i h
    exact h.ringInverse
  · exact isUnit_one

def sailHalf (u : (O p)ˣ) := amp p • digit p u

def sail : (O p)ˣ →* (Gauss (Λ p))ˣ where
  toFun u := arc p (sailHalf p u) * star (arc p (sailHalf p (star u)))
  map_one' := by simp [sailHalf]
  map_mul' u v := by simp [sailHalf, digit_mul, arc_add]; ac_rfl

theorem sail_apply (u) :
    sail p u = arc p (sailHalf p u) * star (arc p (sailHalf p (star u))) := rfl

@[simp] theorem sail_star (u) : sail p (star u) = star (sail p u) := by simp [sail_apply]; exact mul_comm ..

theorem continuous_sail : Continuous (sail p) := by
  have h := (continuous_arc p).comp (continuous_const (y := amp p) |>.smul (continuous_digit p))
  exact h.mul (h.comp continuous_star).star

theorem constant_sail (u) : gUnits constantCoeff (sail p u) = 1 := by
  simp [sail_apply, arc_constant]

theorem sail_torsion {u} {n : ℕ} (hn : n ≠ 0) (h : u^n = 1) : sail p u = 1 := by
  simp [sail_apply, sailHalf, digit_torsion p hn h,
    digit_torsion (u := star u) p hn (by rw [← star_pow,h,star_one])]

local notation "Y" => algebraMap (Λ p) (Gauss (Λ p)) X

theorem sail_jet (u) :
    Y^2 ∣ (sail p u).val - (1 + Y *
      gMap C (sailHalf p u + star (sailHalf p (star u)))) := by
  rw [sail_apply, Units.val_mul, map_add, gMap_star]
  apply jet_mul (arc_jet p _)
  have h := map_dvd (starRingEnd _) (arc_jet p (sailHalf p (star u)))
  rw [map_pow, map_sub, map_add, map_one, map_mul] at h
  simp only [starRingEnd_apply, star_scalar] at h
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex
