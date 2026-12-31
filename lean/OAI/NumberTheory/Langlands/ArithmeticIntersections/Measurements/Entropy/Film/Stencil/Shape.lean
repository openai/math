module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Frame.Width
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Token recursion: width envelope and costs

At slot count k we resolve with parameter x = g*√k. A single parent can
involve exponentially many resolution terms (and polynomially many score triples).
We spend total width excess O(x) in the exponent for this node. To make this summable up
the tree, use an envelope linear in k minus a multiple of √k. Strict slack at each fork
comes from balance. Additionally we enforce exponential decay for each missing score
unit, to allow trimming low-score terms at the root.

In costs, we can reuse nodes for each k; the cost across the whole recursion is ≤ exp(-g).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film
namespace Stencil

open Real (exp)

open Real (log)
variable {O : Type} [CommRing O]

def extra (P : Params O) := P.box.factor+10

structure Shape (P : Params O) where
  g : ℝ
  gmin : 100 ≤ g
  C : ℝ
  cmin : 1 ≤ C
  A : ℝ
  roomy : 2*(extra P)+10 + C*(C+10) + (C+4) ≤ A/25
  D : ℕ
  huge : 4*A*slotCount*g ≤ D*log 2

variable {P : Params O}

namespace Shape
variable (s : Shape P) {k j : ℕ}

/-- Log size parameter of resolution. -/
def x (k : ℕ) := s.g * √k

def toll (k : ℕ) := (s.C+10) * s.x k

/-- log max term count. -/
def bulk (k : ℕ) := (s.C+3) * s.x k

def budget (k : ℕ) := (1-1/((k:ℝ)+1)) * exp (-s.g)

def beam (k : ℕ) : ℕ := 2^(s.D*k)

def length (k : ℕ) := (k:ℝ)*(s.D*log 2)

/-- Log width envelope at score j. -/

def width (k j : ℕ) :=
  s.length k + extra P + s.A*s.g*(k-√k) - 4*s.A*s.g*((k:ℝ)-j)


lemma extra_ge (P : Params O) : 10 ≤ extra P := by
  unfold extra; linarith [P.box.one_le_factor]

lemma gpos : 0 < s.g := by linarith [s.gmin]
lemma cpos : 0 < s.C := by linarith [s.cmin]

lemma A_extra : extra P ≤ s.A := by
  have h : 0 ≤ s.C*(s.C+10) := by have := s.cpos; positivity
  linarith [s.roomy, s.cpos, extra_ge P]

lemma A_big : 10 ≤ s.A := (extra_ge _).trans s.A_extra
lemma Apos : 0 < s.A := by linarith [s.A_big]

lemma exp_length (k) : exp (s.length k) = (s.beam k : ℝ) := by
  have h : s.length k = (↑(s.D*k):ℝ) * log 2 := by unfold length; push_cast; ring
  rw [h, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  simp [beam]

lemma width_mono {i} (h : i ≤ j) : s.width k i ≤ s.width k j := by
  unfold width
  have := s.Apos
  have := s.gpos
  gcongr

lemma sqrt_le (k : ℕ) : √k ≤ k := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simp
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith

lemma top_ge (k) : s.length k + extra P ≤ s.width k k := by
  unfold width
  have h := mul_nonneg (mul_pos s.Apos s.gpos).le (sub_nonneg.mpr (sqrt_le k))
  linarith

lemma leaf_ge (hk : k+1 ≤ slotCount) :
    s.length k + extra P ≤ s.width (k+1) 0 := by
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hk)
    (mul_pos s.Apos s.gpos).le
  have h' := s.top_ge (k+1)
  unfold width length at *
  push_cast at *
  linarith [s.huge]

lemma x_ge (hk : 0 < k) : s.g ≤ s.x k :=
  le_mul_of_one_le_right s.gpos.le (by rw [Real.one_le_sqrt]; exact_mod_cast hk)

lemma xmin (hk : 0 < k) : 100 ≤ s.x k := s.gmin.trans (s.x_ge hk)

lemma toll_ge (hk : 0 < k) : s.x k ≤ s.toll k :=
  le_mul_of_one_le_left (by linarith [s.xmin hk]) (by linarith [s.cpos])

lemma count (k : ℕ) : (k:ℝ)+1 ≤ exp (s.x k) := by
  have hs := Real.add_one_le_exp (√k)
  have h0 := Real.sqrt_nonneg (k:ℝ)
  calc
    _ ≤ (√k+1)*(√k+1) := by linarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ exp (√k)*exp (√k) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, x, ← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [s.gmin]) h0

lemma precision (k : ℕ) : (k:ℝ)*exp (-s.x k) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [s.count k]

lemma bulk_exp (k) :
    exp (s.C * s.x k) * ((k:ℝ)+1)^3 ≤ exp (s.bulk k) := by

  have e : s.bulk k = s.C * s.x k + (↑(3:ℕ):ℝ)*s.x k := by unfold bulk; push_cast; ring
  rw [e, Real.exp_add, Real.exp_nat_mul]
  gcongr
  exact s.count k

lemma budget_bound (k) : s.budget k ≤ exp (-s.g) :=
  mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))

lemma budget_step (k) :
    exp (s.bulk (k+1)) * exp (-s.toll (k+1)) ≤ s.budget (k+1) - s.budget k := by
  have h := s.count (k+1)
  push_cast at h
  rw [← Real.exp_add]
  have e : s.budget (k+1) - s.budget k =
      exp (-s.g) / (((k:ℝ)+1+1)*((k:ℝ)+1)) := by
    unfold budget; push_cast; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (s.bulk (k+1)+-s.toll (k+1)) * (exp (s.x (k+1))*exp (s.x (k+1))) := by
      gcongr; linarith
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      unfold bulk toll
      linarith [s.gmin, s.x_ge (Nat.succ_pos k)]


lemma trimmed (h : 2*j < k) :
    s.width k j ≤ s.length k - s.x k := by
  have ag := mul_pos s.Apos s.gpos
  have low : extra P ≤ s.A*s.g*k := calc
    _ ≤ s.A := s.A_extra
    _ ≤ s.A*s.g := le_mul_of_one_le_right s.Apos.le (by linarith [s.gmin])
    _ ≤ _ := le_mul_of_one_le_right ag.le (by exact_mod_cast (by omega : 1 ≤ k))
  have hj : (2:ℝ)*j ≤ k := by exact_mod_cast h.le
  have n := mul_le_mul_of_nonneg_left hj ag.le
  have sq := mul_le_mul_of_nonneg_right
    (show s.g ≤ s.A*s.g from le_mul_of_one_le_left s.gpos.le (by linarith [s.A_big]))
    (Real.sqrt_nonneg (k:ℝ))
  unfold width x; linarith

private lemma sqrt_gain {ℓ k : ℝ} (hk : 0 ≤ k) (hℓ : 0 ≤ ℓ) (h : ℓ ≤ 0.9*k) :
    1.04*ℓ ≤ √ℓ*√k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (√ℓ), Real.sq_sqrt hℓ, Real.sq_sqrt hk]
  have h' : (1.04)^2*ℓ ≤ k := by linarith
  linarith [mul_le_mul_of_nonneg_left h' hℓ]

private lemma gain (hk : 0 < k) {ε L} (F : Fork k ε L) :
    1.04*√k ≤ √F.r + √F.s + √F.t := by
  have h : 0 < (k:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos h)

  have add : (F.r:ℝ)+F.s+F.t = k := by exact_mod_cast F.add
  linarith [Real.sq_sqrt h.le,
    sqrt_gain h.le (by positivity) F.first.balance,
    sqrt_gain h.le (by positivity) F.second.balance,
    sqrt_gain h.le (by positivity) F.third.balance]

/-- The key envelope estimate. The extra +5 allows linear modification in
the third input. Even after summing over all terms we have room to spare. -/
lemma envelope (hk : 0 < k) {ε L} (F : Fork k ε L) (a b c) :
    s.width F.r a + s.width F.s b + (s.width F.t c + 5) + s.C*s.toll k ≤
    s.width k (a+b+c) - 3 - s.bulk k := by
  have g1 := mul_le_mul_of_nonneg_left (gain hk F) (mul_pos s.Apos s.gpos).le
  have hx : 1 ≤ s.x k := by linarith [s.xmin hk]
  have cap := mul_le_mul_of_nonneg_right s.roomy (zero_le_one.trans hx)
  have cap' : 2*(extra P)+10 ≤ (2*(extra P)+10)*s.x k :=
    le_mul_of_one_le_right (by linarith [extra_ge P]) hx
  have add : (F.r:ℝ)+F.s+F.t = k := by exact_mod_cast F.add
  have eq1 := congrArg (fun n => s.A*s.g*n) add
  have eq2 := congrArg (fun n => n*(s.D*log 2)) add
  unfold width length toll bulk
  push_cast
  unfold x at *
  linarith only [g1,hx,cap,cap',eq1,eq2]

lemma reserve (k) :
    (s.beam k : ℝ) * P.box.factor ≤ exp (s.length k + extra P - 3) := by
  rw [← exp_length, add_sub_assoc, Real.exp_add]
  gcongr
  unfold extra
  linarith [Real.add_one_le_exp (P.box.factor+10-3)]

lemma beam_top (k) :
    (s.beam k : ℝ) * P.box.factor ≤ exp (s.width k k - 3) := by
  apply (s.reserve k).trans
  gcongr; exact s.top_ge k

lemma beam_leaf (hk : k+1 ≤ slotCount) (j) :
    (s.beam k : ℝ) * P.box.factor ≤ exp (s.width (k+1) j - 3) := by
  apply (s.reserve k).trans
  exact Real.exp_le_exp.mpr (by linarith [s.leaf_ge hk, s.width_mono (k := k+1) j.zero_le])

lemma beam_succ (k) : s.beam (k+1) = s.beam k * 2^s.D := by
  unfold beam; rw [Nat.mul_add,Nat.mul_one,pow_add]

lemma beam_fork {ε L} (F : Fork k ε L) :
    s.beam F.r * s.beam F.s * s.beam F.t = s.beam k := by
  unfold beam
  rw [← pow_add, ← pow_add, ← Nat.mul_add, ← Nat.mul_add, F.add]

lemma beam_zero : s.beam 0 = 1 := by simp [beam]

end Shape

lemma triple (x : ℝ) : exp (x-3) + exp (x-3) + exp (x-3) ≤ exp x := by
  rw [Real.exp_sub, ← add_div, ← add_div, div_le_iff₀ (Real.exp_pos _)]
  have w : (3:ℝ) ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  linarith [mul_le_mul_of_nonneg_left w (Real.exp_pos x).le]


lemma setup (P : Params O) (C : ℝ) (hc : 1 ≤ C) :
    ∃ C' : ℝ, P.box.factor + 1 ≤ C' ∧ ∀ {g : ℝ}, 100 ≤ g → ∀ {D : ℕ}, C'*g ≤ D →
      ∃ s : Shape P, s.C = C ∧ s.g = g ∧ s.D = D := by
  let A := 25*(2*(extra P)+10 + C*(C+10) + (C+4))
  let C' := max (P.box.factor + 1) (4*A*slotCount/log 2)
  refine ⟨C', le_max_left .., ?_⟩
  intro g hg D hD
  have h := mul_le_mul_of_nonneg_right
    (show 4*A*slotCount/log 2 ≤ C' from le_max_right ..)
    (show 0 ≤ g by linarith)
  rw [div_mul_eq_mul_div] at h
  have huge := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (h.trans hD)
  exact ⟨⟨g,hg,C,hc,A,by unfold A; linarith, D,huge⟩, rfl,rfl,rfl⟩

end Stencil

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
