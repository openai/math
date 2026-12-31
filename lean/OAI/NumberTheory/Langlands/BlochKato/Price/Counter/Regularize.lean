module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Root
public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Menu

/-!
# Growth regularization of a pregauge

The two-variable binomial bound on tariffs is by induction instead of
explicit multinomial expansion; otherwise as in the manuscript.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

variable {R : Type} [CommSemiring R]

def regularize (g : R → ℝ) (x : R) :=
  growth (fun n => g (x ^ n))

namespace Tariff

variable [Preorder R] {g : R → ℝ} (hg : Tariff g)
include hg

lemma powers (x : R) : Geometric (fun n => g (x ^ n)) where
  nn _ _ := hg.nn _
  times m n _ _ := by simpa only [pow_add] using hg.times (x^m) (x^n)

lemma reg_le (x : R) : regularize g x ≤ g x := by
  simpa [regularize] using (hg.powers x).pow_le 1 one_pos

open Filter Topology in
lemma reg_times (x y) :
    regularize g (x*y) ≤ regularize g x * regularize g y := by
  apply le_of_tendsto_of_tendsto' (hg.powers (x*y)).limits
    ((hg.powers x).limits.mul (hg.powers y).limits)
  intro n
  change g ((x*y)^n) ^ ((n : ℝ)⁻¹) ≤ g (x^n) ^ ((n : ℝ)⁻¹) * g (y^n) ^ ((n : ℝ)⁻¹)
  rw [← Real.mul_rpow (hg.nn _) (hg.nn _), mul_pow]
  exact Real.rpow_le_rpow (hg.nn _) (hg.times ..) (by positivity)

private lemma unfold_binom {x y : R} {W a b : ℝ}
    (h : ∀ i j : ℕ, g (x^i * y^j) ≤ W * a^i * b^j) (n : ℕ) :
    g ((x+y)^n) ≤ W * (a+b)^n := by
  suffices ∀ i j : ℕ, g (x^i * y^j * (x+y)^n) ≤ W * a^i * b^j * (a+b)^n by
    simpa using this 0 0
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, ← mul_assoc, mul_add]
    refine (hg.plus ..).trans ?_
    have hx : g (x^i * y^j * (x+y)^n * x) ≤ W * a^i * b^j * (a+b)^n * a := by
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using ih (i+1) j
    have hy : g (x^i * y^j * (x+y)^n * y) ≤ W * a^i * b^j * (a+b)^n * b := by
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using ih i (j+1)
    simpa only [← mul_add, ← mul_assoc] using add_le_add hx hy

lemma reg_plus (x y) :
    regularize g (x+y) ≤ regularize g x + regularize g y := by
  have h : ∀ a, regularize g x < a → ∀ b, regularize g y < b →
      regularize g (x+y) ≤ a + b := by
    intro a ha b hb
    have pa := (hg.powers x).nonneg.trans ha.le
    have pb := (hg.powers y).nonneg.trans hb.le
    obtain ⟨A,pA,hA⟩ := (hg.powers x).bound ha
    obtain ⟨B,_,hB⟩ := (hg.powers y).bound hb
    apply (hg.powers (x+y)).bound_growth (C := A*B) (add_nonneg pa pb)
    apply hg.unfold_binom
    intro i j
    rw [mul_right_comm A, mul_assoc (A * _)]
    exact (hg.times ..).trans
      (mul_le_mul (hA i) (hB j) (hg.nn _) (mul_nonneg pA (pow_nonneg pa i)))
  refine sub_le_iff_le_add.mp (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  rw [sub_le_iff_le_add, add_comm a]
  refine sub_le_iff_le_add.mp (le_of_forall_gt_imp_ge_of_dense fun b hb => ?_)
  rw [sub_le_iff_le_add, add_comm b]
  exact h a ha b hb

lemma reg_tariff (cm : Compatible R) : Tariff (regularize g) where
  nn x := (hg.powers x).nonneg
  mono {x y} h := (hg.powers y).le_growth (hg.powers x).nonneg
    (fun n hn => ((hg.powers x).pow_le n hn).trans (hg.mono (cm.pow n h)))
  zero := ((hg.reg_le 0).trans hg.zero.le).antisymm (hg.powers 0).nonneg
  one := by
    refine le_antisymm ((hg.reg_le 1).trans hg.one.le) ?_
    apply (hg.powers 1).le_growth zero_le_one
    simp [hg.one]
  times := hg.reg_times
  plus := hg.reg_plus

lemma reg_leaner (cm : Compatible R) : Leaner (regularize g) g := by
  refine ⟨hg.reg_tariff cm, hg.reg_le, ?_⟩
  rintro z c h x
  obtain rfl := hg.value h
  refine le_antisymm ((hg.reg_times z x).trans
    (mul_le_mul_of_nonneg_right (hg.reg_le z) (hg.powers x).nonneg)) ?_
  apply (hg.powers (z*x)).le_growth (mul_nonneg (hg.nn z) (hg.powers x).nonneg)
  intro n hn
  have ih (k : ℕ) (w) : g (z^k * w) = g z ^ k * g w := by
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ', mul_assoc, h, hk, pow_succ', mul_assoc]
  change _ ≤ g ((z*x)^n)
  rw [mul_pow, mul_pow, ih]
  exact mul_le_mul_of_nonneg_left ((hg.powers x).pow_le n hn) (pow_nonneg (hg.nn z) n)

lemma reg_pow (cm : Compatible R) (x) (k : ℕ) :
    regularize g (x^k) = regularize g x ^ k := by
  rcases k.eq_zero_or_pos with hk | hk
  · simp [hk, (hg.reg_tariff cm).one]
  refine ((hg.reg_tariff cm).power x k).antisymm ?_
  apply (hg.powers (x^k)).le_growth (pow_nonneg (hg.powers x).nonneg _)
  intro n hn

  rw [← pow_mul, ← pow_mul]
  exact (hg.powers x).pow_le _ (Nat.mul_pos hk hn)

end Tariff

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
