module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Growth.Transport
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.Rules
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemmas for `growth`

* `Tests` translates predicates in eventualities to predicates on germs.
* Equations expressing `val` of various operations. (Although often true definitionally,
  using lemmas helps kernel performance.)
* Estimates in the same language, for vector-valued operations.
* Power rules (last section).
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Growth

open Filter
open scoped Gauge

variable {ι : Type*}

section
open Asymptotics
variable {κ E F : Type*} [Norm E] [Norm F] {l : Filter ι} {c : ℝ}
  {f : ι → E} {g : ι → F}

@[growth_iff] theorem bigOWith_ultra :
    IsBigOWith c l f g ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      mag u f ≤ val u (fun _ => c) * mag u g :=
  isBigOWith_iff.trans eventually_ultra

@[growth_comp] theorem bigOWith_comp {p : κ → ι} {k : Filter κ} :
    IsBigOWith c l f g → Tendsto p k l → IsBigOWith c k (f ∘ p) (g ∘ p) :=
  fun h hp => h.comp_tendsto hp
end

@[growth_iff] theorem nat_top_ultra {l : Filter ι} {f : ι → ℕ} :
    Tendsto f l atTop ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      0 < val u (fun i => f i) ∧ 1 ≺⟦⊥⟧ val u (fun i => f i) :=
  tendsto_natCast_atTop_iff.symm.trans top_ultra

def Tests (u : Ultrafilter ι) (p : ι → Prop) (q : Prop) : Prop :=
  (∀ᶠ i in (u : Filter ι), p i) ↔ q

namespace Tests

theorem le (u : Ultrafilter ι) (f g : ι → ℝ) :
    Tests u (fun i => f i ≤ g i) (val u f ≤ val u g) := val_le.symm

theorem lt (u : Ultrafilter ι) (f g : ι → ℝ) :
    Tests u (fun i => f i < g i) (val u f < val u g) := val_lt.symm

theorem eq (u : Ultrafilter ι) (f g : ι → ℝ) :
    Tests u (fun i => f i = g i) (val u f = val u g) := val_eq.symm

theorem veq {E : Type*} [NormedAddCommGroup E] (u : Ultrafilter ι) (f g : ι → E) :
    Tests u (fun i => f i = g i) (mag u (fun i => f i - g i) = 0) := by
  simp only [Tests, mag_zero, norm_eq_zero, sub_eq_zero]

theorem veq_zero {E : Type*} [NormedAddCommGroup E] (u : Ultrafilter ι) (f : ι → E) :
    Tests u (fun i => f i = 0) (mag u f = 0) := by
  simp only [Tests, mag_zero, norm_eq_zero]

theorem yes (u : Ultrafilter ι) : Tests u (fun _ => True) True := by
  simp [Tests]

theorem no (u : Ultrafilter ι) : Tests u (fun _ => False) False := by
  exact ⟨fun h => h.exists.choose_spec, False.elim⟩

theorem nat_le (u : Ultrafilter ι) (f g : ι → ℕ) :
    Tests u (fun i => f i ≤ g i) (val u (fun i => f i) ≤ val u (fun i => g i)) := by
  simp only [Tests, val_le, Nat.cast_le]

theorem nat_lt (u : Ultrafilter ι) (f g : ι → ℕ) :
    Tests u (fun i => f i < g i) (val u (fun i => f i) < val u (fun i => g i)) := by
  simp only [Tests, val_lt, Nat.cast_lt]

theorem nat_eq (u : Ultrafilter ι) (f g : ι → ℕ) :
    Tests u (fun i => f i = g i) (val u (fun i => f i) = val u (fun i => g i)) := by
  simp only [Tests, val_eq, Nat.cast_inj]

section

variable {u : Ultrafilter ι} {p q : ι → Prop} {P Q : Prop}

theorem not (h : Tests u p P) : Tests u (fun i => ¬ p i) (¬ P) :=
  Ultrafilter.eventually_not.trans (not_congr h)

theorem and (h : Tests u p P) (k : Tests u q Q) : Tests u (fun i => p i ∧ q i) (P ∧ Q) :=
  eventually_and.trans (and_congr h k)

theorem or (h : Tests u p P) (k : Tests u q Q) : Tests u (fun i => p i ∨ q i) (P ∨ Q) :=
  Ultrafilter.eventually_or.trans (or_congr h k)

theorem imp (h : Tests u p P) (k : Tests u q Q) : Tests u (fun i => p i → q i) (P → Q) := by
  simp only [imp_iff_not_or]
  exact or (not h) k

theorem iffTest (h : Tests u p P) (k : Tests u q Q) : Tests u (fun i => p i ↔ q i) (P ↔ Q) := by
  simp only [iff_iff_implies_and_implies]
  exact and (imp h k) (imp k h)

end

theorem ultra {l : Filter ι} {p : ι → Prop} {P : Ultrafilter ι → Prop}
    (h : ∀ u, Tests u p (P u)) :
    (∀ᶠ i in l, p i) ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → P u :=
  eventually_ultra.trans (forall_congr' fun u => forall_congr' fun _ => h u)

@[growth_comp] theorem eventually_comp {κ : Type*} {l : Filter ι} {p : ι → Prop}
    {k : Filter κ} {f : κ → ι} :
    (∀ᶠ i in l, p i) → Tendsto f k l → (∀ᶠ x in k, p (f x)) :=
  fun h hf => hf.eventually h

end Tests

-- Helper for simultaneous substitutions (up to 3 at a time).
theorem replace1 {α : Type*} (x y : α) (h : x = y) (P : α → Prop) :
    P x → P y := h ▸ id

theorem replace2 {α : Type*} (x y : α) (h : x = y) (u v : α) (k : u = v)
    (P : α → α → Prop) : P x u → P y v := by subst y v; exact id

theorem replace3 {α : Type*} (x y : α) (h : x = y) (u v : α) (k : u = v)
    (a b : α) (e : a = b) (P : α → α → α → Prop) : P x u a → P y v b := by
  subst y v b
  exact id

/-! ### Real operations -/

section
variable (u : Ultrafilter ι) (f g : ι → ℝ)

theorem mag_real : mag u f = |val u f| := rfl

theorem val_add : val u (fun i => f i + g i) = val u f + val u g := rfl

theorem val_sub : val u (fun i => f i - g i) = val u f - val u g := rfl

theorem val_neg : val u (fun i => -f i) = -val u f := rfl

theorem val_inv : val u (fun i => (f i)⁻¹) = (val u f)⁻¹ := rfl

theorem val_div : val u (fun i => f i / g i) = val u f / val u g := rfl

theorem val_abs : val u (fun i => |f i|) = |val u f| := rfl

theorem val_max : val u (fun i => max (f i) (g i)) = max (val u f) (val u g) := rfl

theorem val_min : val u (fun i => min (f i) (g i)) = min (val u f) (val u g) := rfl

theorem val_pow (n : ℕ) : val u (fun i => f i ^ n) = val u f ^ n := rfl

theorem val_zpow_neg (n : ℕ) : val u (fun i => f i ^ (-(n : ℤ))) = (val u f ^ n)⁻¹ := by
  simp only [zpow_neg, zpow_natCast, val_inv, val_pow]

theorem val_zpow_pos (n : ℕ) : val u (fun i => f i ^ (n : ℤ)) = val u f ^ n := by
  simp only [zpow_natCast, val_pow]

theorem val_ofNat (n : ℕ) [n.AtLeastTwo] : val u (fun _ => ofNat(n)) = ofNat(n) := rfl

private theorem small_const (c : ℝ) : val u (fun _ => c) ≼⟦⊥⟧ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  rw [Gauge.le_one, Gauge.mem_bot]
  exact ⟨n, Germ.const_le_iff.mpr hn.le⟩

theorem val_const (c : ℝ) :
    val u (fun _ => c) = 0 ∨ val u (fun _ => c) ≍⟦⊥⟧ 1 := by
  by_cases hc : val u (fun _ => c) = 0
  · exact .inl hc
  right
  refine ⟨small_const u c, (Gauge.le_iff_div_mem hc).mpr ?_⟩
  rw [one_div, ← val_inv]
  exact Gauge.le_one.mp (small_const u _)

end

section
variable (u : Ultrafilter ι) (f g : ι → ℕ)

theorem nat_add :
    val u (fun i => ((f i + g i : ℕ) : ℝ)) =
      val u (fun i => f i) + val u (fun i => g i) := by
  simp only [Nat.cast_add, val_add]

theorem nat_mul :
    val u (fun i => ((f i * g i : ℕ) : ℝ)) =
      val u (fun i => f i) * val u (fun i => g i) := by
  simp only [Nat.cast_mul, val_mul]

theorem nat_succ :
    val u (fun i => (Nat.succ (f i) : ℝ)) = val u (fun i => f i) + 1 := by
  simp only [Nat.cast_succ, val_add, val_one]

theorem nat_pow (n : ℕ) :
    val u (fun i => ((f i ^ n : ℕ) : ℝ)) = val u (fun i => f i) ^ n := by
  simp only [Nat.cast_pow, val_pow]

theorem nat_nonneg :
    0 ≤ val u (fun i => f i) ∧
    (val u (fun i => f i) = 0 ∨ 1 ≤ val u (fun i => f i)) := by
  refine ⟨Eventually.of_forall fun i => Nat.cast_nonneg (f i), ?_⟩
  rw [← val_zero u, ← val_one u, val_eq, val_le, ← Ultrafilter.eventually_or]
  exact Eventually.of_forall fun i =>
    (Nat.eq_zero_or_pos (f i)).imp Nat.cast_eq_zero.mpr fun h =>
      Nat.one_le_cast.mpr h

theorem nat_zero : val u (fun _ => ((0 : ℕ) : ℝ)) = 0 := by simp [val_zero]
theorem nat_one : val u (fun _ => ((1 : ℕ) : ℝ)) = 1 := by simp [val_one]

theorem nat_ofNat (n : ℕ) [n.AtLeastTwo] : val u (fun _ => (n : ℝ)) = ofNat(n) := rfl

end

theorem sci_true (m d : ℕ) : (OfScientific.ofScientific m true d : ℝ) = m / ((10^d : ℕ) : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]

theorem sci_false (m d : ℕ) :
    (OfScientific.ofScientific m false d : ℝ) = ((m * 10^d : ℕ) : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true, NNRat.cast_natCast]

theorem val_sci_true (u : Ultrafilter ι) (m d : ℕ) :
    val u (fun _ => OfScientific.ofScientific m true d) =
      val u (fun _ => (m : ℝ)) / val u (fun _ => ((10^d : ℕ) : ℝ)) := by
  rw [sci_true, val_div]

theorem val_sci_false (u : Ultrafilter ι) (m d : ℕ) :
    val u (fun _ => OfScientific.ofScientific m false d) =
      val u (fun _ => ((m * 10^d : ℕ) : ℝ)) := by
  rw [sci_false]

/-! ### Vector operations -/

section
variable {E F : Type*}

theorem val_norm [Norm E] (u : Ultrafilter ι) (f : ι → E) :
    val u (fun i => ‖f i‖) = mag u f := rfl

theorem mag_const [Norm E] (u : Ultrafilter ι) (c : E) :
    mag u (fun _ => c) = 0 ∨ mag u (fun _ => c) ≍⟦⊥⟧ 1 := val_const u ‖c‖

section
variable [SeminormedAddCommGroup E] (u : Ultrafilter ι) (f g : ι → E)

theorem mag_zero_eq (E : Type*) [SeminormedAddCommGroup E] (u : Ultrafilter ι) :
    mag u (fun _ => (0 : E)) = 0 :=
  mag_zero.mpr (Eventually.of_forall fun _ => norm_zero)

theorem val_dist : val u (fun i => dist (f i) (g i)) = mag u (fun i => f i - g i) :=
  val_eq.mpr (Eventually.of_forall fun _ => dist_eq_norm _ _)

theorem mag_neg : mag u (fun i => -f i) = mag u f :=
  val_eq.mpr (Eventually.of_forall fun _ => norm_neg _)

theorem mag_add :
    Trop.Triangle (mag u (fun i => f i + g i)) (mag u f) (mag u g) := by
  refine ⟨⟨mag_nonneg .., mag_nonneg .., mag_nonneg ..⟩,
    Eventually.of_forall fun i => norm_add_le (f i) (g i), ?_,
    Eventually.of_forall fun i => ?_⟩
  · rw [add_comm]
    exact Eventually.of_forall fun i =>
      (congrArg norm (add_sub_cancel_right (f i) (g i))).symm.trans_le (norm_sub_le ..)
  · exact (congrArg norm (add_sub_cancel_left (f i) (g i))).symm.trans_le (norm_sub_le ..)

theorem mag_sub :
    Trop.Triangle (mag u (fun i => f i - g i)) (mag u f) (mag u g) := by
  simpa only [sub_eq_add_neg, mag_neg] using mag_add u f (fun i => -g i)

end

section
variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

theorem mag_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (u : Ultrafilter ι) (c : ι → 𝕜) (f : ι → E) :
    mag u (fun i => c i • f i) = mag u c * mag u f :=
  Germ.coe_eq.mpr (Eventually.of_forall fun _ => norm_smul ..)

theorem mag_pair (u : Ultrafilter ι) (f : ι → E) (g : ι → F) :
    mag u (fun i => (f i, g i)) = max (mag u f) (mag u g) := rfl

theorem mag_parts (u : Ultrafilter ι) (f : ι → E × F) :
    mag u f = max (mag u (fun i => (f i).1)) (mag u (fun i => (f i).2)) := rfl

theorem mag_diff (u : Ultrafilter ι) (f g : ι → E × F) :
    mag u (fun i => f i - g i) = max (mag u (fun i => (f i).1 - (g i).1))
      (mag u (fun i => (f i).2 - (g i).2)) := rfl

theorem mag_clm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (u : Ultrafilter ι)
    (f : ι → E →L[𝕜] F) (x : ι → E) :
    mag u (fun i => f i (x i)) ≤ mag u f * mag u x :=
  Eventually.of_forall fun i => (f i).le_opNorm (x i)

end

theorem mag_inner (𝕜 : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (u : Ultrafilter ι) (f g : ι → E) :
    mag u (fun i => inner 𝕜 (f i) (g i)) ≤ mag u f * mag u g :=
  Eventually.of_forall fun i => norm_inner_le_norm (𝕜 := 𝕜) (f i) (g i)

section
variable [NormedField E] (u : Ultrafilter ι) (f g : ι → E)

theorem mag_mul : mag u (fun i => f i * g i) = mag u f * mag u g :=
  Germ.coe_eq.mpr (Eventually.of_forall fun i => norm_mul (f i) (g i))

theorem mag_div : mag u (fun i => f i / g i) = mag u f / mag u g :=
  Germ.coe_eq.mpr (Eventually.of_forall fun i => norm_div (f i) (g i))

theorem mag_inv : mag u (fun i => (f i)⁻¹) = (mag u f)⁻¹ :=
  Germ.coe_eq.mpr (Eventually.of_forall fun i => norm_inv (f i))

theorem mag_pow (n : ℕ) : mag u (fun i => f i ^ n) = mag u f ^ n :=
  Germ.coe_eq.mpr (Eventually.of_forall fun i => norm_pow (f i) n)

end

theorem mag_one (E : Type*) [NormedField E] (u : Ultrafilter ι) :
    mag u (fun _ => (1 : E)) = 1 :=
  Germ.coe_eq.mpr (Eventually.of_forall fun _ => norm_one)

theorem mag_mul_le [NonUnitalSeminormedRing E] (u : Ultrafilter ι) (f g : ι → E) :
    mag u (fun i => f i * g i) ≤ mag u f * mag u g :=
  Eventually.of_forall fun i => norm_mul_le (f i) (g i)

theorem mag_ofReal (u : Ultrafilter ι) (f : ι → ℝ) :
    mag u (fun i => (f i : ℂ)) = mag u f :=
  Germ.coe_eq.mpr (Eventually.of_forall fun _ => Complex.norm_real _)

theorem mag_re (u : Ultrafilter ι) (f : ι → ℂ) :
    mag u (fun i => (f i).re) ≤ mag u f :=
  Eventually.of_forall fun i => Complex.abs_re_le_norm (f i)

theorem mag_im (u : Ultrafilter ι) (f : ι → ℂ) :
    mag u (fun i => (f i).im) ≤ mag u f :=
  Eventually.of_forall fun i => Complex.abs_im_le_norm (f i)

end
end OAI.MathematicalPhysics.NewtonianGravity.Growth

/-!
## Rules for powers in `growth`

Literal powers are encoded algebraically. For symbolic real exponents the tactic
can reason e.g. with many powers of the same base, the exponents linked by rational
linear combinations and order hypotheses. We include support for logs and the
estimate that logs grow slower than positive powers.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Growth
open Filter Asymptotics
open scoped Gauge

variable {ι : Type*}

/-- Certificate for evaluating rational exponents. -/
def Num (x : ℝ) (q : ℚ) : Prop := x = (q : ℝ)

namespace Num

theorem zero : Num 0 0 := (Rat.cast_zero (α := ℝ)).symm
theorem one : Num 1 1 := Rat.cast_one.symm
theorem nat (n : ℕ) : Num n n := (Rat.cast_natCast n).symm

theorem neg (a : ℝ) (q : ℚ) (h : Num a q) : Num (-a) (-q) := by
  subst a
  exact (Rat.cast_neg _).symm

theorem inv (a : ℝ) (q : ℚ) (h : Num a q) : Num a⁻¹ q⁻¹ := by
  subst a
  exact (Rat.cast_inv _).symm

theorem add (a : ℝ) (q : ℚ) (h : Num a q) (b : ℝ) (r : ℚ) (k : Num b r) :
    Num (a + b) (q + r) := by
  subst a b
  exact (Rat.cast_add _ _).symm

theorem sub (a : ℝ) (q : ℚ) (h : Num a q) (b : ℝ) (r : ℚ) (k : Num b r) :
    Num (a - b) (q - r) := by
  subst a b
  exact (Rat.cast_sub _ _).symm

theorem mul (a : ℝ) (q : ℚ) (h : Num a q) (b : ℝ) (r : ℚ) (k : Num b r) :
    Num (a * b) (q * r) := by
  subst a b
  exact (Rat.cast_mul _ _).symm

theorem div (a : ℝ) (q : ℚ) (h : Num a q) (b : ℝ) (r : ℚ) (k : Num b r) :
    Num (a / b) (q / r) := by
  subst a b
  exact (Rat.cast_div _ _).symm

theorem sci (m : ℕ) (b : Bool) (d : ℕ) :
    Num (OfScientific.ofScientific m b d)
      (if b then (m : ℚ) / ((10^d : ℕ) : ℚ) else ((m * 10^d : ℕ) : ℚ)) := by
  cases b
  · rw [sci_false, ite_eq_right Bool.false_ne_true]
    exact nat _
  · rw [sci_true, ite_eq_left rfl]
    exact div _ _ (nat _) _ _ (nat _)

end Num

theorem mul_num_pos (a : ℝ) (q : ℚ) (h : Num a q) (d n : ℕ)
    (e : q * d = n) : a * d = n := by
  subst a
  simpa only [Rat.cast_mul, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) e

theorem mul_num_neg (a : ℝ) (q : ℚ) (h : Num a q) (d n : ℕ)
    (e : q * d = -(n : ℚ)) : a * d = -(n : ℝ) := by
  subst a
  simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_neg] using congrArg ((↑) : ℚ → ℝ) e

theorem val_rpow (u : Ultrafilter ι) (f g : ι → ℝ) :
    val u (fun i => Real.rpow (f i) (g i)) = val u (fun i => f i ^ g i) := rfl

section powers
variable (u : Ultrafilter ι) (f : ι → ℝ)

theorem sqrt_spec : 0 ≤ val u (fun i => √(f i)) ∧
    val u (fun i => √(f i)) ^ 2 = max (val u f) 0 :=
  ⟨Eventually.of_forall fun i => Real.sqrt_nonneg (f i),
    Germ.coe_eq.mpr (Eventually.of_forall fun _ => Real.sq_sqrt')⟩

private theorem rat_spec (a : ℝ) (d : ℕ) (g : ι → ℝ)
    (h : ∀ i, (|f i| ^ a)^d = g i) :
    |val u (fun i => f i ^ a)| ^ d ≤ val u g ∧
    (0 ≤ val u f → 0 ≤ val u (fun i => f i ^ a) ∧
      val u (fun i => f i ^ a) ^ d = val u g) := by
  constructor
  · exact Eventually.of_forall fun i =>
      (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_rpow_le_abs_rpow (f i) a) d).trans_eq (h i)
  intro hp
  have hev : ∀ᶠ i in (u : Filter ι), 0 ≤ f i := hp
  refine ⟨hev.mono (fun _ hi => Real.rpow_nonneg hi a), ?_⟩
  rw [← val_pow, val_eq]
  exact hev.mono fun i hi => (by rw [← h, abs_of_nonneg hi])

theorem rpow_pos (a : ℝ) (d n : ℕ) (ha : a * d = n) :
    |val u (fun i => f i ^ a)| ^ d ≤ |val u f| ^ n ∧
    (0 ≤ val u f → 0 ≤ val u (fun i => f i ^ a) ∧
      val u (fun i => f i ^ a) ^ d = |val u f| ^ n) := by
  rw [← val_abs u f, ← val_pow]
  apply rat_spec
  intro i
  rw [← Real.rpow_mul_natCast (abs_nonneg _), ha, Real.rpow_natCast]

theorem rpow_neg (a : ℝ) (d n : ℕ) (ha : a * d = -(n : ℝ)) :
    |val u (fun i => f i ^ a)| ^ d ≤ (|val u f| ^ n)⁻¹ ∧
    (0 ≤ val u f → 0 ≤ val u (fun i => f i ^ a) ∧
      val u (fun i => f i ^ a) ^ d = (|val u f| ^ n)⁻¹) := by
  rw [← val_abs u f, ← val_pow, ← val_inv]
  apply rat_spec
  intro i
  rw [← Real.rpow_mul_natCast (abs_nonneg _), ha, Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]

end powers

/-!
For a log-exp pair (possibly with positive constant changing the base),
we use monotonicity, boundedness and that powers of the log grow more slowly.
The tactic picks a fixed (large) power K.
-/

local notation "UnitInfo(" x "," y ")" =>
  (0 < y ∧ (x ≼⟦⊥⟧ 1 → y ≍⟦⊥⟧ 1) ∧ (x = 0 → y = 1))

local notation "GapInfo(" k "," x "," y ")" =>
  ((0 < x → 1 < y ∧ (1 ≺⟦⊥⟧ x → |x| ^ k ≺⟦⊥⟧ y)) ∧
   (x < 0 → y < 1 ∧ (1 ≺⟦⊥⟧ x → |x| ^ k ≺⟦⊥⟧ (y)⁻¹)))

local notation "ExpInfo(" k "," x "," y ")" => (UnitInfo(x, y) ∧ GapInfo(k, x, y))

variable {u : Ultrafilter ι}

private theorem mag_lt {f g : ι → ℝ} (ho : f =o[(u : Filter ι)] g)
    (hg : 0 < val u g) : mag u f ≺⟦⊥⟧ val u g := by
  have h := littleO_ultra.mp ho u le_rfl
  rw [mag_real u g, abs_of_pos hg] at h
  exact h.elim id fun h0 hc => Gauge.LE.ne_zero hc (ne_of_gt hg) h0

private theorem exp_big (k : ℕ) (f : ι → ℝ) {b : ℝ} (hb : 0 < b)
    (hp : 0 < val u f) (h : 1 ≺⟦⊥⟧ val u f) :
    |val u f| ^ k ≺⟦⊥⟧ val u (fun i => Real.exp (b * f i)) := by
  have hf : Tendsto f (u : Filter ι) atTop := by
    refine top_ultra.mpr fun v hv => ?_
    cases Ultrafilter.coe_le_coe.mp hv
    exact ⟨hp, h⟩
  rw [← abs_pow, ← val_pow, ← mag_real]
  refine mag_lt ((isLittleO_pow_exp_pos_mul_atTop k hb).comp_tendsto hf) ?_
  rw [← val_zero u, val_lt]
  exact Eventually.of_forall fun _ => Real.exp_pos _

private theorem exp_bounded (f : ι → ℝ) (b : ℝ)
    (h : val u f ≼⟦⊥⟧ 1) : val u (fun i => Real.exp (b * f i)) ≼⟦⊥⟧ 1 := by
  obtain ⟨n, hn⟩ := Gauge.mem_bot.mp (Gauge.le_one.mp h)
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (|b| * n))
  apply Gauge.le_one.mpr
  refine Gauge.mem_bot.mpr ⟨m, ?_⟩
  rw [← val_abs, ← val_natCast, val_le]
  rw [← val_abs, ← val_natCast, val_le] at hn
  refine hn.mono fun i hi => ?_
  rw [abs_of_pos (Real.exp_pos _)]
  refine (Real.exp_le_exp.mpr <| (le_abs_self _).trans ?_).trans hm.le
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

private theorem exp_unit (f : ι → ℝ) (b : ℝ) :
    UnitInfo(val u f, val u (fun i => Real.exp (b * f i))) := by
  let y := val u (fun i => Real.exp (b * f i))
  have hp : 0 < y := by
    unfold y
    rw [← val_zero u, val_lt]
    exact Eventually.of_forall fun _ => Real.exp_pos _
  refine ⟨hp, fun h => ⟨exp_bounded _ _ h, ?_⟩, fun h => ?_⟩
  · have hi : y⁻¹ = val u (fun i => Real.exp (-b * f i)) := by
      simp only [neg_mul, Real.exp_neg, val_inv]; rfl
    apply (Gauge.le_iff_div_mem hp.ne').mpr
    rw [one_div, hi, ← Gauge.le_one]
    exact exp_bounded _ _ h
  · rw [← val_zero u, val_eq] at h
    rw [← val_one u, val_eq]
    exact h.mono fun i hi => by rw [hi, mul_zero, Real.exp_zero]

private theorem exp_gap (k : ℕ) (f : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    GapInfo(k, val u f, val u (fun i => Real.exp (b * f i))) := by
  refine ⟨fun h => ⟨?_, exp_big _ _ hb h⟩, fun h => ⟨?_, fun hbig => ?_⟩⟩
  · rw [← val_zero u, val_lt] at h
    rw [← val_one u, val_lt]
    exact h.mono fun _ hi => Real.one_lt_exp_iff.mpr (mul_pos hb hi)
  · rw [← val_zero u, val_lt] at h
    rw [← val_one u, val_lt]
    exact h.mono fun _ hi => Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hb hi)
  · have hi : (val u (fun i => Real.exp (b * f i)))⁻¹ =
        val u (fun i => Real.exp (b * -f i)) := by
      simp only [mul_neg, Real.exp_neg, val_inv]
    rw [← abs_neg (val u f), ← val_neg, hi]
    refine exp_big _ _ hb (neg_pos.mpr h) fun h' => hbig ?_
    simpa only [val_neg, Gauge.LE, abs_neg] using h'

theorem exp_spec (u : Ultrafilter ι) (k : ℕ) (f : ι → ℝ) :
    ExpInfo(k, val u f, val u (fun i => Real.exp (f i))) := by
  have h := And.intro (exp_unit (u := u) f 1) (exp_gap (u := u) k f one_pos)
  simpa only [one_mul] using h

/-!
Formal monomials `factor u f a` encode scale powers. The tactic:
* relates powers occurring in the problem to these factors (`power_spec`);
* uses the homomorphism laws to let the tropical LP reason with affine combinations
  of exponents;
* uses input exponent inequalities to generate `GapInfo` on factor quotients,
  with base `|f|`.
At zeros of `f`, we use log-base `1` (not `0`), letting the exact layer of
the tropical LP detect nonzero exponents (`factor ≠ 1`) as necessary.
-/

def ellRaw (x : ℝ) := if x = 0 then 1 else Real.log x

section
variable (u : Ultrafilter ι) (f : ι → ℝ)

def ell : K u := val u (fun i => ellRaw (f i))

def factor (a : ℝ) : K u := val u (fun i => Real.exp (ellRaw (f i) * a))

theorem factor_pos (a : ℝ) : 0 < factor u f a := by
  rw [← val_zero u, factor, val_lt]
  exact Eventually.of_forall fun _ => Real.exp_pos _

theorem factor_add (a b : ℝ) : factor u f (a + b) = factor u f a * factor u f b := by
  simp only [factor, mul_add, Real.exp_add, val_mul]

theorem factor_zero : factor u f 0 = 1 := by
  simp only [factor, mul_zero, Real.exp_zero, val_one]

theorem factor_neg (a : ℝ) : factor u f (-a) = (factor u f a)⁻¹ := by
  simp only [factor, mul_neg, Real.exp_neg, val_inv]

theorem factor_sub (a b : ℝ) : factor u f (a - b) = factor u f a / factor u f b := by
  rw [sub_eq_add_neg, factor_add, factor_neg, div_eq_mul_inv]

private theorem factor_scale (a : ℝ) (n : ℕ) :
    factor u f (a * n) = factor u f a ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, mul_zero, factor_zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, factor_add, ih, pow_succ]

theorem factor_scale_pos (x b a : ℝ) (d n : ℕ) (h : a * d = n) (e : x = b * a) :
    factor u f x ^ d = factor u f b ^ n := by
  rw [← factor_scale, e, mul_assoc, h, factor_scale]

theorem factor_scale_neg (x b a : ℝ) (d n : ℕ) (h : a * d = -(n : ℝ)) (e : x = b * a) :
    factor u f x ^ d = (factor u f b ^ n)⁻¹ := by
  rw [← factor_scale, e, mul_assoc, h, mul_neg, factor_neg, factor_scale]

theorem coeff_const (a : ℝ) : a = 1 * a := (one_mul a).symm
theorem coeff_comm (a b : ℝ) : a * b = b * a := mul_comm a b
theorem coeff_mul (a b : ℝ) : a * b = a * b := rfl
theorem coeff_div (a b : ℝ) : a / b = a * b⁻¹ := div_eq_mul_inv a b

private theorem power_abs (x a : ℝ) (hx : x ≠ 0) :
    |x| ^ a = Real.exp (ellRaw x * a) := by
  rw [ellRaw, ite_eq_right hx, Real.rpow_def_of_pos (abs_pos.mpr hx), Real.log_abs]

theorem power_spec (a : ℝ) :
    (val u f = 0 →
      (factor u f a = 1 ∧ val u (fun i => f i ^ a) = 1) ∨
      (factor u f a ≠ 1 ∧ val u (fun i => f i ^ a) = 0)) ∧
    (val u f ≠ 0 → |val u (fun i => f i ^ a)| ≤ factor u f a) ∧
    (0 < val u f → val u (fun i => f i ^ a) = factor u f a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← val_zero u, val_eq] at h
    by_cases ha : a = 0
    · left
      rw [ha, factor_zero]
      exact ⟨rfl, by simp only [Real.rpow_zero, val_one]⟩
    · right
      constructor
      · rw [factor, Ne, ← val_one u, val_eq, ← Ultrafilter.eventually_not]
        exact h.mono fun i hi => by
          simp only [hi, ellRaw, ↓reduceIte, one_mul, Real.exp_eq_one_iff, ha, not_false_eq_true]
      · rw [← val_zero u, val_eq]
        exact h.mono fun i hi => by rw [hi, Real.zero_rpow ha]
  · rw [← val_abs, factor, val_le]
    rw [Ne, ← val_zero u, val_eq, ← Ultrafilter.eventually_not] at h
    exact h.mono fun _ hi => (Real.abs_rpow_le_abs_rpow ..).trans_eq (power_abs _ _ hi)
  · rw [← val_zero u, val_lt] at h
    rw [factor, val_eq]
    exact h.mono fun _ hi => by rw [← power_abs _ _ hi.ne', abs_of_pos hi]

theorem factor_one_info (k : ℕ) :
    ExpInfo(k, ell u f, factor u f 1) ∧
    (val u f = 0 → ell u f = 1) ∧
    (val u f ≠ 0 → factor u f 1 = |val u f|) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · simpa only [factor, ell, mul_one] using exp_spec u k (fun i => ellRaw (f i))
  · rw [← val_zero u, val_eq] at h
    rw [ell, ← val_one u, val_eq]
    exact h.mono fun _ hi => by rw [ellRaw, ite_eq_left hi]
  · rw [Ne, ← val_zero u, val_eq, ← Ultrafilter.eventually_not] at h
    rw [factor, ← val_abs, val_eq]
    exact h.mono fun _ hi => by rw [← power_abs _ _ hi, Real.rpow_one]

theorem factor_gap (k : ℕ) (a b : ℝ) (h : a < b) :
    GapInfo(k, ell u f, factor u f b / factor u f a) := by
  rw [← factor_sub]
  have hfact : factor u f (b - a) =
      val u (fun i => Real.exp ((b-a) * ellRaw (f i))) := by
    rw [factor, val_eq]
    exact Eventually.of_forall fun i => congrArg _ (mul_comm _ _)
  rw [hfact]
  exact exp_gap k _ (sub_pos.mpr h)

theorem factor_gap_le (k : ℕ) (a b : ℝ) (h : a ≤ b) :
    GapInfo(k, ell u f, factor u f b / factor u f a) ∨ factor u f b = factor u f a :=
  h.eq_or_lt.symm.imp (factor_gap u f k a b) (fun h => by rw [h])

theorem factor_eq (a b : ℝ) (h : a = b) : factor u f a = factor u f b := h ▸ rfl

theorem factor_atom (a : ℝ) : UnitInfo(ell u f, factor u f a) := by
  simpa only [ell, factor, mul_comm a] using exp_unit (u := u) (fun i => ellRaw (f i)) a

theorem val_log :
    val u (fun i => Real.log (f i)) = ell u f * (val u f / val u f) := by
  rw [ell, ← val_div, ← val_mul, val_eq]
  refine Eventually.of_forall fun i => ?_
  by_cases h : f i = 0
  · rw [h, div_zero, mul_zero, Real.log_zero]
  · rw [ellRaw, ite_eq_right h, div_self h, mul_one]

end

end OAI.MathematicalPhysics.NewtonianGravity.Growth
