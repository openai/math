module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Radial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Radial integral certification: binomial moments

The three integral conditions in `Orbit` reduce to a few moments of `1 / S^3`.
To certify the sign we only need low precision. Expand by the binomial formula
with positive terms up to a controlled remainder, and integrate polynomials
exactly by the beta recurrence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Cert

open scoped SmoothBranching.RealArith SmoothBranching.RealLinear

set_option autoImplicit false

noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

/-! A small integration API. -/

def I := Icc (0:ℝ) (1/2)

def Area (f : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ x ∈ I, HasDerivAt F (f x) x) ∧ F (1/2) - F 0 = v

namespace Area

variable {f g : ℝ → ℝ} {v w : ℝ}

lemma std (hf : Continuous f) : Area f (prim f (1/2)) :=
  ⟨_, fun x _ => prim_deriv hf x, by rw [prim_zero, sub_zero]⟩

lemma cong (h : Area f v) (e : ∀ x ∈ I, f x = g x) : Area g v := by
  obtain ⟨F, h, a⟩ := h
  exact ⟨F, fun x hx => (h x hx).congr_deriv (e x hx), a⟩

lemma mul (h : Area f v) (c : ℝ) : Area (fun x => c * f x) (c * v) := by
  obtain ⟨F, h, a⟩ := h
  exact ⟨_, fun x hx => (h x hx).const_mul c, by rw [← mul_sub, a]⟩

lemma add (h : Area f v) (k : Area g w) : Area (fun x => f x + g x) (v + w) := by
  obtain ⟨F, h, a⟩ := h
  obtain ⟨G, k, b⟩ := k
  exact ⟨_, fun x hx => (h x hx).fun_add (k x hx), by rarith [a, b]⟩

lemma growth {y : ℝ} (hy : 0 ≤ y) (h : ∀ x ∈ Icc 0 y, HasDerivAt f (g x) x)
    (p : ∀ x ∈ Icc 0 y, 0 ≤ g x) : f 0 ≤ f y :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => p x (interior_subset hx))
    (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy

lemma le (h : Area f v) (k : Area g w) (e : ∀ x ∈ I, f x ≤ g x) : v ≤ w := by
  obtain ⟨F, h, a⟩ := h
  obtain ⟨G, k, b⟩ := k
  have t := growth (y := 1/2) (g := fun x => g x - f x) (by rarith)
    (fun x hx => (k x hx).fun_sub (h x hx)) (fun x hx => sub_nonneg.mpr (e x hx))
  rarith [a, b, t]

lemma eq (h : Area f v) (k : Area g w) (e : ∀ x ∈ I, f x = g x) : v = w :=
  le_antisymm (h.le k fun x hx => (e x hx).le) (k.le h fun x hx => (e x hx).ge)

end Area

/-! ## Binomial remainder -/

def c : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*n + 3) * c n / (2*n + 2)

lemma c_nonneg (n : ℕ) : 0 ≤ c n := by
  induction n <;> rw [c] <;> positivity

lemma c_step (n : ℕ) :
    c (n+1) * (2*n + 2) = (2*n + 3) * c n := by
  rw [c]
  exact div_mul_cancel₀ _ (by positivity)

def P : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => P n x + c n * x^n

def remn (n : ℕ) (x : ℝ) : ℝ :=
  1 - P n x * √(1 - x) ^ 3

lemma rem_zero (n : ℕ) : remn (n+1) 0 = 0 := by
  have : P (n+1) 0 = 1 := by
    induction n with
    | zero => simp [P, c]
    | succ n ih => rw [P, ih, pow_succ, mul_zero, mul_zero, add_zero]
  simp [remn, this]

lemma dpow (n : ℕ) (x : ℝ) : HasDerivAt (fun y => y^(n+1)) ((n+1)*x^n) x :=
  (hasDerivAt_pow (n+1) x).congr_deriv (by rw [Nat.cast_add_one, Nat.add_sub_cancel])

lemma rem_deriv (n : ℕ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (remn (n+1)) (c (n+1) * ((n+1) * x^n) * √(1-x)) x := by
  have ht := sub_pos.mpr hx
  have h : HasDerivAt (fun y => √(1-y) ^ 3) (-3/2 * √(1-x)) x := by
    apply ((((hasDerivAt_id' x).const_sub 1).sqrt ht.ne').fun_pow 3).congr_deriv
    have hs : 2 * √(1-x) ≠ 0 := by positivity
    rw [Nat.cast_ofNat, show (3:ℕ) - 1 = 2 from rfl]
    rarith [div_mul_cancel₀ (-1) hs * √(1-x)]
  induction n with
  | zero =>
    have e : remn (0+1) = fun y => 1 - √(1-y) ^ 3 := by
      funext y
      simp [remn, P, c]
    rw [e]
    apply (h.const_sub 1).congr_deriv
    simp only [c, Nat.cast_zero, pow_zero]
    rarith
  | succ n ih =>
    have e : remn (n+1+1) =
        fun y => remn (n+1) y - c (n+1) * y^(n+1) * √(1-y) ^ 3 := by
      funext y
      unfold remn
      rw [P]
      rarith
    rw [e]
    apply (ih.fun_sub (((dpow n x).const_mul (c (n+1))).fun_mul h)).congr_deriv
    have hc := c_step (n+1)
    rw [Nat.cast_add_one] at hc
    rw [Nat.cast_succ, pow_succ x n]
    rarith [sq_sqrt ht.le * (√(1-x) * c (n+1) * ((n:ℝ) + 1) * x^n),
      hc * (x^n * x * √(1-x))]

lemma rem_bounds (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    0 ≤ remn (n+1) y ∧ remn (n+1) y ≤ c (n+1) * y^(n+1) := by
  have hd := fun x (hx : x ∈ Icc 0 y) => rem_deriv n (hx.2.trans_lt hy')
  have hp (x : ℝ) (hx : x ∈ Icc 0 y) : 0 ≤ c (n+1) * ((n+1)*x^n) :=
    mul_nonneg (c_nonneg _) (mul_nonneg (by positivity) (pow_nonneg hx.1 _))
  constructor
  · rw [← rem_zero n]
    exact Area.growth hy hd fun x hx => mul_nonneg (hp x hx) (sqrt_nonneg _)
  · have h (x : ℝ) (hx : x ∈ Icc 0 y) : √(1-x) ≤ 1 :=
      (sqrt_le_sqrt (by rlinear [hx] : 1-x ≤ 1)).trans_eq sqrt_one
    have t := Area.growth hy
      (fun x hx => ((dpow n x).const_mul (c (n+1))).fun_sub (hd x hx))
      (fun x hx => by rarith [hp x hx * h x hx])
    rw [rem_zero, zero_pow (Nat.succ_ne_zero _)] at t
    rarith [t]

lemma B_nonneg (x : ℝ) (hx : x ∈ I) : 0 ≤ B x :=
  mul_nonneg (sq_nonneg x) (by rarith [hx.2])

lemma sandwich (n : ℕ) {b : ℝ} (hb : b ∈ Ico 4 (9/2))
    (x : ℝ) (hx : x ∈ I) :
    P (n+1) (b^2 * B x) ≤ (root b x ^ 3)⁻¹ ∧
    (root b x ^ 3)⁻¹ ≤ P (n+1) (b^2 * B x) + 8 * c (n+1) * (b^2 * B x)^(n+1) := by
  have hd := disc_gt hb (show -1/10 ≤ x by rarith [hx.1])
  rw [root, max_eq_left hd.le]
  have hy := mul_nonneg (sq_nonneg b) (B_nonneg x hx)
  generalize b^2 * B x = y at *
  have h := rem_bounds n hy (by rarith [hd])
  unfold remn at h
  have hs : 1/2 ≤ √(1-y) := le_sqrt_of_sq_le (by rarith [hd])
  have hs3 := pow_le_pow_left₀ (by rarith) hs 3
  have hp : 0 < √(1-y) ^ 3 := by rarith [hs3]
  rw [← one_div]
  constructor
  · exact (le_div_iff₀ hp).mpr (sub_nonneg.mp h.1)
  · rw [div_le_iff₀ hp]
    rarith [h.2, hs3 * c_nonneg (n+1) * pow_nonneg hy (n+1)]

/-! ## Beta recurrence -/

def beta (m n : ℕ) : ℝ :=
  prim (fun x => x^m * (1 - 2*x)^n) (1/2)

lemma beta_area (m n : ℕ) :
    Area (fun x => x^m * (1 - 2*x)^n) (beta m n) :=
  Area.std (by fun_prop)

lemma beta_zero (m : ℕ) :
    ((m+1) * beta m 0) * 2^(m+1) = 1 := by
  have h : Area (fun x => (m+1)*x^m) ((1/2)^(m+1)) :=
    ⟨_, fun x _ => dpow m x,
      by rw [zero_pow (Nat.succ_ne_zero _), sub_zero]⟩
  have e := ((beta_area m 0).mul (m+1)).eq h (fun x _ => by rw [pow_zero, mul_one])
  rw [e, ← mul_pow, show (1/2 : ℝ)*2 = 1 by rarith, one_pow]

lemma beta_step (m n : ℕ) :
    2 * (m+n+2) * beta (m+1) n = (m+1) * beta m n ∧
    (m+n+2) * beta m (n+1) = (n+1) * beta m n := by
  have h : Area (fun x => (m+1) * (x^m * (1 - 2*x)^(n+1)) +
      (-2*(n+1)) * (x^(m+1) * (1 - 2*x)^n)) 0 := by
    refine ⟨(fun x => x^(m+1) * (1 - 2*x)^(n+1)), fun x _ => ?_, ?_⟩
    · have d := ((hasDerivAt_id' x).const_mul 2).const_sub 1
      apply ((dpow m x).fun_mul (d.fun_pow (n+1))).congr_deriv
      rw [Nat.cast_add_one, Nat.add_sub_cancel]
      rarith
    · dsimp only
      rw [show (1:ℝ) - 2*(1/2) = 0 by rarith, zero_pow (Nat.succ_ne_zero _),
        zero_pow (Nat.succ_ne_zero _)]
      rarith
  have d := (((beta_area m (n+1)).mul (m+1)).add
    ((beta_area (m+1) n).mul (-2*(n+1)))).eq h (fun _ _ => rfl)
  have s := ((beta_area m (n+1)).add ((beta_area (m+1) n).mul 2)).eq (beta_area m n)
    (fun x _ => by rw [pow_succ, pow_succ x]; rarith)
  constructor
  · rarith [d, s * ((m:ℝ)+1)]
  · rarith [d, s * ((n:ℝ)+1)]

/-- Integrated `n`th term in the moment expansion. -/
def term (b : ℝ) (j n : ℕ) : ℝ :=
  c n * ((b^2)^n * beta (j + 2*n) n)

lemma term_area (b : ℝ) (j n : ℕ) :
    Area (fun x => x^j * (c n * (b^2 * B x)^n)) (term b j n) :=
  (((beta_area (j+2*n) n).mul ((b^2)^n)).mul (c n)).cong fun x _ => by
    rw [B, pow_add, pow_mul, mul_pow (b^2), mul_pow (x^2)]
    rarith

lemma term_zero (b : ℝ) (j : ℕ) : term b j 0 * ((j+1) * 2^(j+1)) = 1 := by
  rw [term, c, pow_zero, Nat.mul_zero, Nat.add_zero]
  rarith [beta_zero j]

def factorNum (j n : ℕ) : ℕ :=
  let m := j + 2*n
  (2*n + 3) * (m+1) * (m+1+1)

def factorDen (j n : ℕ) : ℕ :=
  let m := j + 2*n
  8 * (m+n+2) * (m+1+n+2) * (m+1+1+n+2)

lemma chain {c c' r s p q u v w A B C D t z : ℝ}
    (h₀ : c' * (2*r) = s * c)
    (h₁ : 2 * u * B = p * A)
    (h₂ : 2 * v * C = q * B)
    (h₃ : w * D = r * C) :
    c' * ((t*z)*D) * (8*u*v*w) = c * (t*A) * z * (s*p*q) := by
  rarith [h₃ * (c'*t*z*u*v), h₂ * (c'*t*z*r*u),
    h₁ * (c'*t*z*r*q), h₀ * (t*z*p*q*A)]

lemma term_step (b : ℝ) (j n : ℕ) :
    term b j (n+1) * factorDen j n = term b j n * b^2 * factorNum j n := by
  unfold term
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, pow_succ _ n]
  dsimp only [factorDen, factorNum]
  generalize j + 2*n = m
  have h₂ := (beta_step (m+1) n).1
  have h₃ := (beta_step (m+1+1) n).2
  push_cast at h₂ h₃ ⊢
  exact chain (by rarith [c_step n]) (beta_step m n).1 h₂ h₃

def partialSum (b : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => partialSum b j n + term b j n

lemma sum_area (b : ℝ) (j n : ℕ) :
    Area (fun x => x^j * P n (b^2 * B x)) (partialSum b j n) := by
  induction n with
  | zero =>
    refine ⟨(fun _ => 0), fun x _ => ?_, by rw [partialSum, sub_self]⟩
    dsimp only
    rw [P, mul_zero]
    exact hasDerivAt_const x 0
  | succ n ih =>
    rw [partialSum]
    exact (ih.add (term_area b j n)).cong fun x _ => by rw [P, mul_add]

/-! ## Moment bracket -/

def moment (b : ℝ) (j : ℕ) : ℝ :=
  prim (fun x => x^j / root b x ^ 3) (1/2)

lemma moment_area (b : ℝ) (j : ℕ) :
    Area (fun x => x^j / root b x ^ 3) (moment b j) :=
  Area.std ((continuous_id.pow j).div ((root_cont b).pow 3)
    (fun x => (pow_pos (root_pos b x) _).ne'))

lemma bracket {b : ℝ} (hb : b ∈ Ico 4 (9/2)) (j n : ℕ) :
    partialSum b j (n+1) ≤ moment b j ∧
    moment b j ≤ partialSum b j (n+1) + 8 * term b j (n+1) :=
  ⟨(sum_area b j (n+1)).le (moment_area b j) fun x hx => by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sandwich n hb x hx).1 (pow_nonneg hx.1 j),
   (moment_area b j).le ((sum_area b j (n+1)).add ((term_area b j (n+1)).mul 8))
     fun x hx => by
       rw [div_eq_mul_inv]
       rarith [pow_nonneg hx.1 j * (sandwich n hb x hx).2]⟩

lemma moment_mono {b b' : ℝ} (hb : 0 ≤ b) (he : b ≤ b') (j : ℕ) :
    moment b j ≤ moment b' j :=
  (moment_area b j).le (moment_area b' j) fun x hx => by
    have r : root b' x ≤ root b x :=
      sqrt_le_sqrt (max_le_max (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb he _) (B_nonneg x hx)) _) le_rfl)
    exact div_le_div_of_nonneg_left (pow_nonneg hx.1 _) (pow_pos (root_pos _ _) _)
      (pow_le_pow_left₀ (root_pos _ _).le r _)

end

/-!
# Certification of the radial constants

Evaluate moments by exact arithmetic at two rational impact parameters.
They bracket the angle `π` and the moment bounds with monotonicity are already
precise enough to sign the reduced split coefficient on this bracket.
-/

noncomputable section

open Filter Set Real
open scoped Matrix ContDiff Topology

/-! ## Kernel evaluation of moments

`table u j n` computes moment `j` at parameter `u / 1000`. More precisely,
it computes the partial sum with `n` terms and the first omitted term. The
terms are positive; we accumulate over a common denominator, no reduction needed.
-/

structure Row where
  den : ℕ
  sum : ℕ
  next : ℕ

def step (u j n : ℕ) (r : Row) : Row :=
  let d := 1000000 * factorDen j n
  ⟨r.den * d, (r.sum + r.next) * d, r.next * u^2 * factorNum j n⟩

def table (u j n : ℕ) : Row :=
  Nat.rec (motive := fun _ => Row) ⟨(j+1)*2^(j+1), 0, 1⟩ (step u j) n

def millis (u : ℕ) : ℝ := u / (1000:ℝ)

lemma table_ok (u j n : ℕ) :
    let r := table u j n
    (0:ℝ) < r.den ∧
    partialSum (millis u) j n * r.den = r.sum ∧
    term (millis u) j n * r.den = r.next := by
  induction n with
  | zero =>
    rw [partialSum]
    rw [show table u j 0 = ⟨(j+1)*2^(j+1), 0, 1⟩ from rfl]
    dsimp only
    push_cast
    exact ⟨by positivity, zero_mul _, term_zero _ _⟩
  | succ n ih =>
    rw [show table u j (n+1) = step u j n (table u j n) from rfl, partialSum]
    dsimp only [step]
    push_cast
    obtain ⟨p, s, t⟩ := ih
    have d : (0:ℝ) < factorDen j n := by
      dsimp only [factorDen]
      positivity
    refine ⟨by positivity, ?_, ?_⟩
    · rw [← s, ← t]
      rarith
    · rw [← t]
      have h := term_step (millis u) j n
      unfold millis at *
      rarith [h * ((table u j n).den:ℝ)]

lemma cell (u j k : ℕ) (hb : millis u ∈ Ico 4 (9/2))
    (cert : let r := table u j 61
            k * r.den ≤ r.sum * 1000000 ∧
            (r.sum + 8*r.next) * 1000000 ≤ (k+1)*r.den) :
    1000000 * moment (millis u) j ∈ Icc (k:ℝ) (k+1) := by
  have ⟨p, s, t⟩ := table_ok u j 61
  have c₁ := (Nat.cast_le (α := ℝ)).mpr cert.1
  have c₂ := (Nat.cast_le (α := ℝ)).mpr cert.2
  push_cast at c₁ c₂
  have ⟨l, r⟩ := bracket hb j 60
  constructor
  · exact le_of_mul_le_mul_right (by rarith [c₁, l * p, s]) p
  · exact le_of_mul_le_mul_right (by rarith [c₂, r * p, s, t]) p

/-! ## Integral conditions in terms of moments -/

def angle (b : ℝ) : ℝ := prim (turn b) (1/2)

lemma angle_eq {b : ℝ} (hb : b ∈ Ico 4 (9/2)) :
    angle b = b * moment b 0 + (-(b*b*b)) * moment b 2 + (2*b*b*b) * moment b 3 := by
  apply (Area.std (turn_cont b)).eq
    ((((moment_area b 0).mul b).add ((moment_area b 2).mul _)).add ((moment_area b 3).mul _))
  intro x hx
  have h := root_sq hb (show -1/10 ≤ x by rarith [hx.1])
  unfold B at h
  have r : b / root b x = b * root b x ^ 2 / root b x ^ 3 := by
    rw [div_eq_div_iff (root_pos _ _).ne' (pow_pos (root_pos _ _) _).ne']
    rarith
  unfold turn
  rarith [r, h * (b / root b x ^ 3)]

lemma correction (b k : ℝ) :
    prim (turn₁ b k) (1/2) = k * moment b 0 + (2*b) * moment b 3 :=
  (Area.std (turn₁_cont b k)).eq
    (((moment_area b 0).mul k).add ((moment_area b 3).mul (2*b))) fun x _ => by
      unfold turn₁; rarith

lemma reduced (b k : ℝ) :
    2 * prim (splitTerm b k) (1/2) =
      k * prim (turn₁ b k) (1/2) + (2*b*k - 2) * moment b 3 +
      b^2 * moment b 4 + (-1) * moment b 2 + (2*b^3)⁻¹ * angle b := by
  have h := ((Area.std (turn₁_cont b k)).mul k).add ((moment_area b 3).mul (2*b*k - 2))
  have s := (h.add ((moment_area b 4).mul (b^2))).add ((moment_area b 2).mul (-1))
  exact ((Area.std (splitTerm_cont b k)).mul 2).eq
    (s.add ((Area.std (turn_cont b)).mul (2*b^3)⁻¹)) fun x _ => by
      unfold splitTerm turn₁
      rarith

lemma angle_cont : Continuous angle :=
  prim_param (f := turn) (continuous_fst.div (root_map continuous_fst continuous_snd)
    (fun _ => (root_pos _ _).ne')) (1/2)

/-! ## Certified bracket -/

local notation "lo" => (4457/1000 : ℝ)
local notation "hi" => (4458/1000 : ℝ)

lemma lower_end :
    angle lo ≤ π ∧
    1625/1000 ≤ moment lo 0 ∧ 0 ≤ moment lo 3 ∧ 21/1000 ≤ moment lo 4 := by
  have hb : lo ∈ Ico 4 (9/2) := by rlinear
  have h₀ := cell 4457 0 1626304 hb (by decide +kernel)
  have h₂ := cell 4457 2 159787 hb (by decide +kernel)
  have h₃ := cell 4457 3 56698 hb (by decide +kernel)
  have h₄ := cell 4457 4 21021 hb (by decide +kernel)
  unfold millis at *
  push_cast at h₀ h₂ h₃ h₄
  rw [angle_eq hb]
  rlinear [pi_gt_d4, h₀, h₂, h₃, h₄]

lemma upper_end :
    π ≤ angle hi ∧ moment hi 2 ≤ 16/100 ∧ moment hi 3 ≤ 568/10000 := by
  have hb : hi ∈ Ico 4 (9/2) := by rlinear
  have h₀ := cell 4458 0 1628183 hb (by decide +kernel)
  have h₂ := cell 4458 2 159988 hb (by decide +kernel)
  have h₃ := cell 4458 3 56767 hb (by decide +kernel)
  unfold millis at *
  push_cast at h₀ h₂ h₃
  rw [angle_eq hb]
  rlinear [pi_lt_d4, h₀, h₂, h₃]

public lemma orbit_exists : Nonempty Orbit := by
  obtain ⟨l, l₀, l₃, l₄⟩ := lower_end
  obtain ⟨r, r₂, r₃⟩ := upper_end
  obtain ⟨b, hb, t⟩ := intermediate_value_Icc (show lo ≤ hi by rlinear)
    angle_cont.continuousOn ⟨l, r⟩
  have bp : 0 < b := by rlinear [hb]
  have left := moment_mono (by rlinear) hb.1
  have right := moment_mono bp.le hb.2
  have m₀ := l₀.trans (left 0)
  have m₂ := (right 2).trans r₂
  have p₃ := l₃.trans (left 3)
  have m₃ := (right 3).trans r₃
  have m₄ := l₄.trans (left 4)

  let J := 2*b * moment b 3
  have jp : 0 ≤ J := mul_nonneg (by rarith [bp]) p₃
  have jm : J ≤ 507/1000 := by
    unfold J
    rarith [hb.2 * p₃, m₃]
  have p₀ : 0 < moment b 0 := by rarith [m₀]
  let k := -J / moment b 0
  have z : prim (turn₁ b k) (1/2) = 0 := by
    rw [correction]
    change (-J / _)*_ + J = 0
    rw [div_mul_cancel₀ _ p₀.ne', neg_add_cancel]

  refine ⟨⟨b, k, by rlinear [hb], t, z, ?_⟩⟩
  have km : -313/1000 ≤ k :=
    (le_div_iff₀ p₀).mpr (by rarith [jm, m₀])
  have kj : -159/1000 ≤ k * J := by rarith [km * jp, jm]
  have last : 16/1000 ≤ π / (2*b^3) :=
    (le_div_iff₀ (by positivity)).mpr (by
      rarith [pi_gt_three, pow_le_pow_left₀ bp.le hb.2 3])
  have b₂ := pow_le_pow_left₀ (by rarith) hb.1 2
  have red := reduced b k
  rw [z, t] at red
  unfold J at kj
  rarith [red, kj, last, m₂, m₃, b₂, sq_nonneg b * m₄]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Split.Cert
