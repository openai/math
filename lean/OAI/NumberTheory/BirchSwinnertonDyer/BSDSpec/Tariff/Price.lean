module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Feed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Recognition


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-! ## Product conclusion at T -/

section
variable (T : Finset (FinitePrime K))

open scoped Classical in
def off (f : FinitePrime K → ℝ) (v : FinitePrime K) : ℝ :=
  if v ∈ T then 1 else f v

def subtotal (δ : FinitePrime K → ℝ) (y : ℝ) : ℝ :=
  ∏ᶠ v, if (q v : ℝ) ≤ Real.exp y then off T δ v else 1

def Exponential (f : ℝ → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ f =O[atTop] fun y => Real.exp (-η * y)

variable (δ : FinitePrime K → ℝ) (A : Points K) (m : ℤ) (C : ℝ)

def centered (y : ℝ) : ℝ :=
  subtotal T δ y / (C * y ^ ((A.rank : ℤ) - m))

def fluctuation (y : ℝ) : ℝ :=
  y * log (centered T δ A m C y)

/-- The sharp product, together with resulting limiting law and tails
as in `Sonar.Sharp`. -/
structure Asymptotic : Prop where
  positive : 0 < C
  product_pos (y) : 0 < subtotal T δ y
  cutoff : Exponential fun y =>
    centered T δ A m C y / Real.exp (Sonar.error A y / y) - 1
  logs : Exponential fun y =>
    log (subtotal T δ y) - log (product A y) -
      (log C - log (scale A) + (-(m:ℝ)) * log y)
  all_iff :
    Tendsto (centered T δ A m C) atTop (𝓝 1) ↔ Tendsto (ratio A) atTop (𝓝 1)
  zero_case : A.dim = 0 → Exponential (fun y => centered T δ A m C y - 1)
  thin : ∃ s : Set ℝ, volume s ≠ ⊤ ∧
    Tendsto (centered T δ A m C) (atTop ⊓ 𝓟 sᶜ) (𝓝 1)
  tail :
    ∃ c D : ℝ, 0 < c ∧ ∀ Y V : ℝ, 1 ≤ Y → 0 ≤ V →
      volume {y | y ∈ Set.Icc Y (Y+1) ∧ V < |fluctuation T δ A m C y|}
        ≤ .ofReal (D * Real.exp (-c * Real.sqrt V))
  law (μ) : Marks A.euler μ → Samples (fluctuation T δ A m C) (Z μ)

end

/-! ## The explicit constant -/

section
variable (F : Frame K)

def geometric (v : FinitePrime K) : Galois K :=
  (F.frob (F.index.symm v))⁻¹

def euler (V : Rho (Galois K)) (z : ℝ) (v : FinitePrime K) : ℂ :=
  ((V.roots (geometric F v)).map fun x : ℂ =>
    (1 - x * (((q v:ℝ) ^ (-(2+z))) : ℝ))⁻¹).prod

variable (W : Invoice K)

/-- Euler factor at 2+z. Each `euler` will be positive real. -/
def factor (z : ℝ) (v : FinitePrime K) : ℝ :=
  (euler F (W .alb) z v).re / (euler F (W .variety) z v).re /
    ((euler F (W .chargeY) z v).re / (euler F (W .chargeZ) z v).re)

variable (T : Finset (FinitePrime K))

def abel (z : ℝ) : ℝ := ∏' v, off T (factor F W z) v

structure Absolute (f : FinitePrime K → ℝ) : Prop where
  summable : Summable fun v => |f v - 1|
  multipliable : Multipliable f
  positive : 0 < ∏' v, f v

/-- Mertens formula with explicit constant H. -/
structure Mertens (m : ℤ) (H : ℝ) : Prop where
  positive : 0 < H
  local_pos (z) (hz : 0 ≤ z) (v) (hv : v ∉ T) (i) :
    (euler F (W i) z v).im = 0 ∧ 0 < (euler F (W i) z v).re
  abs (z) : 0 < z → Absolute (off T (factor F W z))
  limit : Tendsto (fun z => z ^ m * abel F W T z) (𝓝[>] 0) (𝓝 H)
  formula : Exponential fun y =>
    log (subtotal T (factor F W 0) y) -
      (m * (log y + Real.eulerMascheroniConstant) + log H)

variable (δ : FinitePrime K → ℝ) (A : Points K)

def cost : FinitePrime K → ℝ :=
  off T fun v => δ v * factor F W 0 v / A.normalized v 1

def constant (m : ℤ) (H : ℝ) : ℝ :=
  scale A * Real.exp (-(m:ℝ) * Real.eulerMascheroniConstant) /
    (H * ∏ v ∈ T, A.normalized v 1) *
    ∏' v, cost F W T δ A v

end

/-! ## Recognition and conclusions -/

structure Reads (f : FinitePrime K → ℂ) (z : ℂ) : Prop where
  bounded : ∃ C, ∀ᶠ v in cofinite, ‖f v‖ ≤ C
  limit (s) (hs : s ∈ cofinite) :
    Tendsto (fun X => Recognition.average f (Recognition.sample q s (Set.Iic X))) atTop (𝓝 z)

def gap (δ : FinitePrime K → ℝ) (B : Points K) (v : FinitePrime K) : ℝ :=
  q v * (δ v - B.normalized v 1)^2

def shift (δ : FinitePrime K → ℝ) (B : Points K) (v : FinitePrime K) : ℝ :=
  q v * (B.normalized v 1 - δ v)

structure Bill (F : Frame K) (d : ℕ) (δ : FinitePrime K → ℝ) (A : Points K)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W : Invoice K) : Prop where
  distance (B : Points K) (hB : B.IsAV) : Reads (fun v => gap δ B v) (Moment.distSq A B)
  recovery (B : Points K) (hB : B.IsAV) (h : A.Isogenous B) :
    Reads (fun v => shift δ B v) (multiplicity W ℓ)
  alt : 2 * (tateDim (W .alb) ℓ 1 : ℤ) = A.homDim A + A.tau
  curve : d = 1 → tateDim (W .variety) ℓ 1 = 1
  positive : ∀ᶠ v in cofinite, 0 < δ v
  product (T) (hT : ∀ v ∉ T, 0 < δ v) :
    ∃ C, Asymptotic T δ A (multiplicity W ℓ) C
  explicit : ∀ᶠ T in atTop,
    ∃ H, Mertens F W T (multiplicity W ℓ) H ∧ Absolute (cost F W T δ A) ∧
      Asymptotic T δ A (multiplicity W ℓ) (constant F W T δ A (multiplicity W ℓ) H)

def mark (F : Frame K) (V : Rho (Galois K)) (v : FinitePrime K) : ℂ :=
  V.char (geometric F v) / q v

structure Result (F : Frame K) : Prop where
  trace (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K))
      (hv : IsPure F ℓ ⊥ 2 V.dual) :
    Reads (mark F V) (tateDim V ℓ 1)
  isogeny (A B : Points K) (hA : A.IsAV) (hB : B.IsAV) (h : A.Isogenous B) :
    A.euler = B.euler ∧ product A = product B ∧ A.rank = B.rank ∧ scale A = scale B
  zero (A : Points K) (hA : A.IsAV) (h : A.dim = 0) :
    product A = 1 ∧ A.rank = 0 ∧ scale A = 1
  main (d : ℕ) (δ : FinitePrime K → ℝ) (A : Points K)
      (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W : Invoice K)
      (feed : Feed F d δ A ℓ W) :
    Bill F d δ A ℓ W

end BSDSpec.Tariff.Price

namespace BSDSpec.Tariff

def Price (F : Trace.Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Price.Result (F K)

end BSDSpec.Tariff

end OAI.NumberTheory.BirchSwinnertonDyer
