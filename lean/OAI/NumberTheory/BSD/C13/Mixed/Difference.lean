module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C13.Mixed

variable {V : Type*} [AddCommGroup V]

/-- Second mixed difference. -/
@[expose] public def diff (f : V → ℝ) (a b x : V) : ℝ :=
  f (x+a+b) - f (x+a) - f (x+b) + f x

theorem diff_comm (f : V → ℝ) (a b : V) : diff f a b = diff f b a := by
  funext x
  dsimp only [diff]
  rw [add_right_comm x a b]
  ring

theorem diff_add (f : V → ℝ) (a b c x : V) :
    diff f (a+b) c x = diff f a c x + diff f b c (x+a) := by
  simp only [diff, ← add_assoc]
  ring

theorem diff_add' (f : V → ℝ) (a b c x : V) :
    diff f a (b+c) x = diff f a b x + diff f a c (x+b) := by
  rw [diff_comm f a (b+c), diff_add, diff_comm f a b, diff_comm f a c]

theorem shift (f : V → ℝ) (a b c x : V) :
    diff f a b (x+c) - diff f a b x = diff f a c (x+b) - diff f a c x := by
  have h := diff_add' f a c b x
  rw [add_comm c b, diff_add'] at h
  linear_combination -h

theorem le_of_nat (x y z : ℝ) (h : ∀ n : ℕ, (n:ℝ)*x ≤ (n:ℝ)*y + z) : x ≤ y := by
  by_contra! bad
  obtain ⟨n, hn⟩ := Archimedean.arch (z+1) (sub_pos.mpr bad)
  rw [nsmul_eq_mul] at hn
  have : (1:ℝ) ≤ 0 := by linear_combination hn + h n
  exact (not_le.mpr zero_lt_one) this

theorem le_shift_of_concave (f : V → ℝ) (a : V) (C : ℝ)
    (lb : ∀ x, C ≤ f x)
    (d : ∀ x, diff f a a x ≤ 0) (x : V) : f x ≤ f (x+a) := by
  have step (n : ℕ) (y : V) : C ≤ f y + (n:ℝ) * (f (y+a) - f y) := by
    induction n generalizing y with
    | zero => simpa using lb y
    | succ n ih =>
      rw [Nat.cast_succ]
      have dy := d y
      unfold diff at dy
      linear_combination ih (y+a) + (n:ℝ) * dy
  apply le_of_nat _ _ (f x - C)
  intro n
  linear_combination step n x

public theorem shift_eq_of_concave (f : V → ℝ) (a : V) (C : ℝ)
    (lb : ∀ x, C ≤ f x)
    (d : ∀ x, diff f a a x ≤ 0) (x : V) : f (x+a) = f x := by
  refine le_antisymm ?_ (le_shift_of_concave f a C lb d x)
  have d' (y) : diff f (-a) (-a) y ≤ 0 := by
    have h := d (y + -a + -a)
    unfold diff at *
    rw [neg_add_cancel_right, neg_add_cancel_right] at h
    linear_combination h
  simpa only [add_neg_cancel_right] using le_shift_of_concave f (-a) C lb d' (x+a)

/-- Arbitrarily small quadratic error along each integer line. -/
@[expose] public def QuadLower (f : V → ℝ) : Prop :=
  ∀ a x : V, ∃ k : ℝ, ∀ t : ℚ, 0 < t →
    ∃ c : ℝ, ∀ n : ℤ, c ≤ f (x + n • a) + t * k * (n:ℝ)^2

public theorem second_nonneg (f : V → ℝ) (lb : QuadLower f) (a : V)
    (h : ∀ x, diff f a a (x+a) = diff f a a x) (x : V) :
    0 ≤ diff f a a x := by
  have step (n : ℤ) : diff f a a (x + n • a) = diff f a a x := by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => rw [add_smul, one_smul, ← add_assoc, h, ih]
    | pred i ih =>
      rw [← h (x + _), sub_eq_add_neg, add_smul, neg_smul (1:ℤ), one_smul,
          ← add_assoc x, neg_add_cancel_right, ih]
  obtain ⟨k, hk⟩ := lb a x
  by_contra! bad
  have pk : 0 < 2 * |k| + 1 := by positivity
  obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (div_pos (neg_pos.mpr bad) pk)
  obtain ⟨c, hc⟩ := hk t (by exact_mod_cast ht)
  let g (n : ℤ) := f (x + n • a) + t * k * (n:ℝ)^2
  have neg (n : ℤ) : diff g 1 1 n < 0 := by
    dsimp only [diff, g]
    rw [add_smul, add_smul, one_smul, ← add_assoc x, ← add_assoc x]
    rw [Int.cast_add, Int.cast_add, Int.cast_one]
    replace ht' := (lt_div_iff₀ pk).mp ht'
    refine lt_of_le_of_lt ?_ (show diff f a a x + t * (2 * |k| + 1) < 0
      by rw [← zero_add (-(diff f a a x)), ← sub_eq_add_neg] at ht'; exact (lt_sub_iff_add_lt').mp ht')
    rw [← step n]
    unfold diff
    linear_combination 2*(t:ℝ)*le_abs_self k + ht.le
  have eq := shift_eq_of_concave g 1 c hc fun n => (neg n).le
  have : diff g 1 1 0 = 0 := by rw [diff, eq, eq]; ring
  exact (neg 0).ne this

/-- Additive generation, expressed as the induction principle used below. -/
@[expose] public def Generates (S : V → Prop) : Prop :=
  ∀ P : V → Prop, P 0 → (∀ a b, P a → P b → P (a+b)) → (∀ a, S a → P a) → ∀ a, P a

public theorem const_of_gen (g : V → ℝ) {S : V → Prop} (gen : Generates S)
    (h : ∀ a, S a → ∀ x, g (x+a) = g x) (x y : V) : g x = g y := by
  have ht := gen (fun a => ∀ z, g (z+a) = g z) (by simp)
    (fun a b ha hb z => by rw [← add_assoc, hb, ha]) h (x - y) y
  rwa [add_comm y, sub_add_cancel] at ht

theorem period (f : V → ℝ) (a b : V)
    (ha : ∀ x y, diff f a a x = diff f a a y)
    (x) : diff f a b (x+a) = diff f a b x := by
  have h := shift f a b a x
  rw [ha (x+b) x, sub_self, sub_eq_zero] at h
  exact h

theorem affine (f : V → ℝ) (a b c : V)
    (hc : ∀ x y, diff f c c x = diff f c c y)
    (x) : diff (diff f a b) c c x = 0 := by
  have h := shift f a b c x
  have k := shift f a b c (x+c)
  rw [diff_comm f a c] at h k
  rw [period f c a hc, add_right_comm x c b, period f c a hc] at k
  rw [diff]
  linear_combination k - h

theorem diff_diag_add (f : V → ℝ) (a b : V)
    (ha : ∀ x y, diff f a a x = diff f a a y)
    (hb : ∀ x y, diff f b b x = diff f b b y) (x) :
    diff f (a+b) (a+b) x = diff f a a 0 + 2 * diff f a b x + diff f b b 0 := by
  rw [diff_add, diff_add', diff_add', diff_comm f b a]
  have h := shift f a b a x
  rw [ha (x+b) x, sub_self, sub_eq_zero] at h
  rw [h, ha x 0, hb (x+a+a) 0]
  ring

theorem all_cross (f : V → ℝ) (lb : QuadLower f) {S : V → Prop} (gen : Generates S)
    (h : ∀ a, S a → ∀ x y, diff f a a x = diff f a a y) :
    ∀ a b x y, diff f a b x = diff f a b y := by
  have all_diag : ∀ a x y, diff f a a x = diff f a a y := by
    refine gen (fun a => ∀ x y, diff f a a x = diff f a a y) ?_ ?_ h
    · intro x y; simp only [diff, add_zero]; ring
    · intro a b ha hb
      have inv (x) : diff f (a+b) (a+b) (x+(a+b)) = diff f (a+b) (a+b) x := by
        rw [diff_diag_add f a b ha hb, diff_diag_add f a b ha hb, add_comm a b,
            ← add_assoc, period f a b ha, diff_comm f a b, period f b a hb]
      have nn := second_nonneg f lb (a+b) inv
      exact const_of_gen _ gen fun c hc =>
        shift_eq_of_concave _ c 0 nn (fun x => (affine _ _ _ _ (h c hc) x).le)
  intro a b x y
  have d := all_diag (a+b) x y
  rw [diff_diag_add f a b (all_diag a) (all_diag b),
      diff_diag_add f a b (all_diag a) (all_diag b)] at d
  linear_combination d/2

variable [Module ℚ V]

theorem rat_smul (g : V → ℝ) (add : ∀ a b, g (a+b) = g a + g b) (q : ℚ) (a : V) :
    g (q • a) = q • g a :=
  map_rat_smul (AddMonoidHom.mk' g add) q a

/-- With constant second differences on generators and the lower bound
`QuadLower`, a function has a linear plus positive quadratic expansion. -/
public theorem linear_quadratic (f : V → ℝ) (lb : QuadLower f)
    {S : V → Prop} (gen : Generates S)
    (h : ∀ a, S a → ∀ x y, diff f a a x = diff f a a y) :
    ∃ (l : V →ₗ[ℚ] ℝ) (Q : V →ₗ[ℚ] V →ₗ[ℚ] ℝ),
      (∀ a b, Q a b = Q b a) ∧
      (∀ a, 0 ≤ Q a a) ∧
      (∀ a b x, diff f a b x = 2 * Q a b) ∧
      (∀ x, f x = f 0 + l x + Q x x) := by
  have const := all_cross f lb gen h
  let q (a b) := diff f a b 0 / 2
  have addl (a b c) : q (a+b) c = q a c + q b c := by
    dsimp only [q]; rw [diff_add, const b c (0+a) 0, add_div]
  have sym (a b) : q a b = q b a := by dsimp only [q]; rw [diff_comm]
  have addr (a b c) : q a (b+c) = q a b + q a c := by
    rw [sym, addl, sym b, sym c]
  let Q := LinearMap.mk₂ ℚ q addl
    (fun t a b => rat_smul (fun x => q x b) (fun _ _ => addl _ _ b) t a)
    addr (fun t a b => rat_smul (q a) (addr a) t b)
  let L (a) := f a - f 0 - q a a
  have add (a b) : L (a+b) = L a + L b := by
    dsimp only [L]
    rw [addl, addr, addr, sym b a]
    dsimp only [q, diff]
    rw [zero_add a, zero_add b]
    ring
  let l : V →ₗ[ℚ] ℝ := ⟨⟨L, add⟩, rat_smul L add⟩
  refine ⟨l, Q, sym, ?_, ?_, ?_⟩
  · intro a
    exact div_nonneg (second_nonneg f lb a (fun _ => const a a _ _) 0) (by norm_num)
  · intro a b x
    change _ = 2 * (diff f a b 0 / 2)
    rw [const a b x 0]; ring
  · intro x
    change _ = _ + (f x - f 0 - q x x) + q x x
    ring

end OAI.NumberTheory.BSD.C13.Mixed

namespace OAI.NumberTheory.BSD.C13.Mixed.Dyadic

open Filter Topology

@[expose] public def h (n : ℕ) : ℚ := (1/2)^n
@[expose] public def u (n : ℕ) : ℝ := (3/2)^n

public theorem h_pos (n : ℕ) : 0 < h n := by unfold h; positivity

theorem double (n : ℕ) : h (n+1) + h (n+1) = h n := by
  unfold h; rw [pow_succ]; ring

public theorem h_lim : Tendsto h atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

public theorem u_lim : Tendsto u atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

public theorem hcast_lim : Tendsto (fun n => (h n : ℝ)) atTop (𝓝 0) := by
  unfold h; push_cast
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

public theorem hu_lim : Tendsto (fun n => (h n : ℝ) * u n) atTop (𝓝 0) := by
  unfold h u; push_cast; simp_rw [← mul_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

@[expose] public def sec (g : ℚ → ℝ) (n : ℕ) : ℝ := 2^n * (g 0 - g (- h n))
@[expose] public def der (g : ℚ → ℝ) := limUnder atTop (sec g)

/-- Shape constraint, midpoint convexity wherever valid on a ray about zero. -/
@[expose] public def Shape (g : ℚ → ℝ) : Prop :=
  ∃ OK : ℚ → Prop, (∀ t, 0 ≤ t → OK t) ∧ (∀ᶠ n in atTop, OK (- h n)) ∧
    ∀ t s : ℚ, OK t → 0 < s → 0 ≤ diff g s s t

theorem sec_bdd {g : ℚ → ℝ} (conv : Shape g) :
    ∀ᶠ n in atTop, sec g n ≤ g 1 - g 0 ∧ sec g n ≤ sec g (n+1) := by
  obtain ⟨OK, nn, ev, d⟩ := conv
  have fwd (n : ℕ) : 2^n * (g (h n) - g 0) ≤ g 1 - g 0 := by
    induction n with
    | zero => simp [h]
    | succ n ih =>
      have k := d 0 _ (nn 0 le_rfl) (h_pos (n+1))
      rw [diff, zero_add, double] at k; rw [pow_succ]
      linear_combination ih + (2:ℝ)^n * k
  filter_upwards [ev] with n ok
  constructor
  · have k := d _ _ ok (h_pos n)
    rw [diff, neg_add_cancel, zero_add] at k
    unfold sec
    linear_combination fwd n + (2:ℝ)^n * k
  · have k := d _ _ ok (h_pos (n+1))
    have e : -h n + h (n+1) = -h (n+1) := by rw [← double]; ring
    rw [diff, e, neg_add_cancel] at k
    unfold sec; rw [pow_succ]
    linear_combination (2:ℝ)^n * k

public theorem sec_lim {g : ℚ → ℝ} (conv : Shape g) :
    Tendsto (sec g) atTop (𝓝 (der g)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (sec_bdd conv)
  have mono : Monotone (fun n => sec g (n+N)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Nat.add_right_comm n 1 N]
    exact (hN (n+N) (Nat.le_add_left ..)).2
  have bdd : BddAbove (Set.range fun n => sec g (n+N)) := by
    refine ⟨g 1 - g 0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hN (n+N) (Nat.le_add_left ..)).1
  have lt := (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup mono bdd)
  rw [der, lt.limUnder_eq]
  exact lt

public theorem der_aff {g : ℚ → ℝ} (conv : Shape g) (conc : Shape fun t => -g t) :
    der g = g 1 - g 0 := by
  apply tendsto_nhds_unique (sec_lim conv)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [sec_bdd conv, sec_bdd conc] with n bn bm
  apply le_antisymm _ bn.1
  have hb := bm.1
  unfold sec at *
  linear_combination hb

public theorem expand {g : ℚ → ℝ} (conv : Shape g)
    {a : ℚ} (ha : a = 0 ∨ ∃ k : ℕ, a = 2^k) :
    Tendsto (fun n => 2^n * (g 0 - g (-(a * h n)))) atTop
      (𝓝 (a * der g)) := by
  rcases ha with rfl | ⟨k,rfl⟩
  · simp
  push_cast
  apply (tendsto_add_atTop_iff_nat k).mp
  have e (n : ℕ) : 2^k * h (n+k) = h n := by
    unfold h
    rw [add_comm, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  simp_rw [e, pow_add, mul_comm ((2:ℝ)^_) ((2:ℝ)^k), mul_assoc]
  exact (sec_lim conv).const_mul _

public theorem small {g : ℚ → ℝ} (conv : Shape g)
    {a : ℚ} (ha : a = 0 ∨ ∃ k : ℕ, a = 2^k) (v : ℕ → ℝ)
    (hv : Tendsto (fun n => (h n : ℝ) * v n) atTop (𝓝 0)) :
    Tendsto (fun n => v n * (g (-(a * h n)) - g 0)) atTop (𝓝 0) := by
  have lt := hv.neg.mul (expand conv ha)
  rw [neg_zero, zero_mul] at lt
  refine lt.congr (fun n => ?_)
  have e : (h n : ℝ) * 2 ^ n = 1 := by
    unfold h; push_cast; rw [← mul_pow]; norm_num
  linear_combination v n * (g (-(a * h n)) - g 0) * e

end OAI.NumberTheory.BSD.C13.Mixed.Dyadic

namespace OAI.NumberTheory.BSD.C13.Mixed

open Filter Topology

variable {V : Type*} [AddCommGroup V]

/-- Second difference ending at target `x`. -/
@[expose] public def d2 (f : V → ℝ) (a x : V) := f x - 2*f (x-a) + f (x-a-a)

/-- The defect inequality at a configuration of three steps: two pure
steps `u v` and the mixed step `z` through which the pair of rows factors. -/
@[expose] public def Swap (f : V → ℝ) (x z u v : V) : Prop :=
  0 ≤ d2 f z x ∧ d2 f z x ≤ d2 f v x + 2 * d2 f u (x-v)

private theorem d2_lim (f : ℕ → V → ℝ) (z x : ℕ → V)
    (A B : ℕ → ℝ) (a b c r s t : ℝ) (arith : a - 2*b + c = 0)
    (h₀ : Tendsto (fun n => f n (x n) - A n - a * B n) atTop (𝓝 r))
    (h₁ : Tendsto (fun n => f n (x n - z n) - A n - b * B n) atTop (𝓝 s))
    (h₂ : Tendsto (fun n => f n (x n - z n - z n) - A n - c * B n) atTop (𝓝 t)) :
    Tendsto (fun n => d2 (f n) (z n) (x n)) atTop (𝓝 (r - 2*s + t)) := by
  apply ((h₀.sub (h₁.const_mul _)).add h₂).congr
  intro n
  unfold d2
  linear_combination -B n * arith

public theorem stencil [Module ℚ V] (f : ℕ → V → ℝ) (p v : ℕ → V) (b x : V)
    (A B : ℕ → ℝ) (d : V → ℝ) (r : ℝ)
    (expansion : ∀ α β γ : ℚ, (α = 0 ∨ ∃ k : ℕ, α = 2^k) → 0 ≤ γ →
       Tendsto (fun n => f n (x + β • b - α • p n + γ • v n) - A n - γ * B n)
         atTop (𝓝 (d (x + β • b) - α * γ * r)))
    (swap : ∀ᶠ n in atTop, Swap (f n) (x + (2:ℚ) • b + (16:ℚ) • v n)
      (p n + b + v n) ((8:ℚ) • p n) ((8:ℚ) • v n)) :
    diff d b b x = -2*r := by
  let P (α β γ : ℚ) (n : ℕ) := x + β • b - α • p n + γ • v n
  let D (α β γ : ℚ) := d (x + β • b) - α * γ * r
  let T (n) := x + (2:ℚ) • b + (16:ℚ) • v n
  let U (n) := (8:ℚ) • p n
  let W (n) := (8:ℚ) • v n
  let Z (n) := p n + b + v n
  have exp (a b c : ℚ) (ha : a = 0 ∨ ∃ k : ℕ, a = 2^k) (hc : 0 ≤ c)
      (s : ℕ → V) (e : ∀ n, s n = P a b c n) :
      Tendsto (fun n => f n (s n) - A n - c * B n) atTop (𝓝 (D a b c)) := by
    rw [funext e]
    exact expansion _ _ _ ha hc
  have t := exp 0 2 16 (.inl rfl) (by norm_num) T (by intro n; dsimp [T,P]; module)
  have m : Tendsto (fun n => d2 (f n) (Z n) (T n)) atTop
      (𝓝 (D 0 2 16 - 2 * D 1 1 15 + D 2 0 14)) := by
    apply d2_lim f Z T A B ((16:ℚ):ℝ) ((15:ℚ):ℝ) ((14:ℚ):ℝ) _ _ _ (by norm_num) t
    · exact exp 1 1 15 (.inr ⟨0, by norm_num⟩) (by norm_num) _
        (by intro n; dsimp [T,P,Z]; module)
    · exact exp 2 0 14 (.inr ⟨1, by norm_num⟩) (by norm_num) _
        (by intro n; dsimp [T,P,Z]; module)
  have w := exp 0 2 8 (.inl rfl) (by norm_num) (fun n => T n - W n)
    (by intro n; dsimp [T,P,W]; module)
  have Vv := d2_lim f W T A B ((16:ℚ):ℝ) ((8:ℚ):ℝ) ((0:ℚ):ℝ) _ _ _
    (by norm_num) t w (exp 0 2 0 (.inl rfl) le_rfl _ (by intro n; dsimp [T,P,W]; module))
  have Vu := d2_lim f U (fun n => T n - W n) A B ((8:ℚ):ℝ) ((8:ℚ):ℝ) ((8:ℚ):ℝ)
    _ _ _ (by norm_num) w
    (exp 8 2 8 (.inr ⟨3, by norm_num⟩) (by norm_num) _ (by intro n; dsimp [T,P,W,U]; module))
    (exp 16 2 8 (.inr ⟨4, by norm_num⟩) (by norm_num) _ (by intro n; dsimp [T,P,W,U]; module))
  have left := ge_of_tendsto m (swap.mono fun _ h => h.1)
  have right := le_of_tendsto_of_tendsto m (Vv.add (Vu.const_mul 2))
    (swap.mono fun _ h => h.2)
  dsimp only [D] at left right
  push_cast at left right
  simp only [two_smul, one_smul, zero_smul, add_zero, ← add_assoc] at left right
  unfold diff
  apply le_antisymm
  · linear_combination right
  · linear_combination left

end OAI.NumberTheory.BSD.C13.Mixed
