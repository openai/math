module

public import OAI.NumberTheory.Langlands.Digit.Physical

/-!
Interface for a single-row pair of warmed shells.

At duration `T`, traverse a prescribed profile of lattice steps;
heat the hot steps at temperature `T`, the cold steps at temperature `0`,
and perturb by some offsets. Also do the same at duration `B`, with the
*same* offsets, obtaining `upper`, `lower` respectively. Record the total
offset on hot steps as `moment`.

No framed geometry in this file: just the two shells, moment and numeric
predicates used for precision bookkeeping. Units of a single row at
unit physical rate (both moment and duration measured in temperature).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Digit

set_option autoImplicit false

@[ext] structure Warm (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] where
  upper : DShell p D
  lower : DShell p D
  moment : ℝ

namespace Warm

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D]

local notation "W" => Warm p D
local notation "g" => physical p D

/-- Numeric calibrations. Here `rate` is the **heating rate**: total size
of hot steps. Parameter `G` generously bounds total offsets and Euclidean
length of the offset vector. `z` is the ordinary shell at duration `T`. -/
structure Ready (x : W) (rate G T B : ℝ) (z : DShell p D) : Prop where
  upper : (g).Window 0 T x.upper
  lower : (g).Window 0 B x.lower
  moment : |x.moment| ≤ G
  cost_upper : |(g).cost x.upper - rate*T| ≤ G
  cost_lower : |(g).cost x.lower - rate*B| ≤ G
  norm_diff :
    (g).dSq x.upper (g).std - (g).dSq x.lower (g).std =
      rate*(T^2-B^2) + 2*x.moment*(T-B)
  norm_lower : |(g).dSq x.lower (g).std - (rate*B^2 + 2*x.moment*B)| ≤ G^2
  dist_eq : (g).dSq x.upper x.lower = rate*(T-B)^2
  error : (g).dSq x.upper z ≤ G^2

lemma Ready.mono {x : W} {rate G G' T B : ℝ} {z : DShell p D}
    (h : x.Ready rate G T B z) (hG : G ≤ G') : x.Ready rate G' T B z :=
  have hG₂ := pow_le_pow_left₀ ((abs_nonneg _).trans h.moment) hG 2
  { h with
    moment := h.moment.trans hG
    cost_upper := h.cost_upper.trans hG
    cost_lower := h.cost_lower.trans hG
    norm_lower := h.norm_lower.trans hG₂
    error := h.error.trans hG₂ }

/-- Lipschitz-control data for a potentially very tiny move. Here `G` can
be large (on scale of upper duration times a bound for number of
nonzero offsets). -/
structure Tiny (x y : W) (G ε : ℝ) : Prop where
  upper : (g).dSq x.upper y.upper ≤ (G*ε)^2
  lower : (g).dSq x.lower y.lower ≤ (G*ε)^2
  moment : |x.moment - y.moment| ≤ G*ε
  cost_upper : |(g).cost x.upper - (g).cost y.upper| ≤ G*ε
  cost_lower : |(g).cost x.lower - (g).cost y.lower| ≤ G*ε
  norm_upper : |(g).dSq x.upper (g).std - (g).dSq y.upper (g).std| ≤ G^2*ε
  norm_lower : |(g).dSq x.lower (g).std - (g).dSq y.lower (g).std| ≤ G^2*ε

lemma Tiny.mono {x y : W} {G G' ε ε' : ℝ} (h : x.Tiny y G ε)
    (hG : 0 ≤ G) (hε : 0 ≤ ε) (hG' : G ≤ G') (hε' : ε ≤ ε') : x.Tiny y G' ε' :=
  have h1 := mul_le_mul hG' hε' hε (hG.trans hG')
  have h2 := pow_le_pow_left₀ (mul_nonneg hG hε) h1 2
  have h3 := mul_le_mul (pow_le_pow_left₀ hG hG' 2) hε' hε (sq_nonneg _)
  ⟨h.upper.trans h2, h.lower.trans h2, h.moment.trans h1,
    h.cost_upper.trans h1, h.cost_lower.trans h1,
    h.norm_upper.trans h3, h.norm_lower.trans h3⟩

/-- Affine-motion certificate for an interior perturbation of offsets. -/
structure Affine (x : ℝ → W) (s : Set ℝ) : Prop where
  upper : ∃ a : ℝ, ∀ t ∈ s, ∀ u ∈ s, (g).dSq (x t).upper (x u).upper = a*(t-u)^2
  lower : ∃ a : ℝ, ∀ t ∈ s, ∀ u ∈ s, (g).dSq (x t).lower (x u).lower = a*(t-u)^2
  moment : ∃ a b : ℝ, ∀ t ∈ s, (x t).moment = a*t + b

end Warm
end OAI.NumberTheory.Langlands.Digit
