module

public import OAI.NumberTheory.EllipticRank.Housing.MCash
public import OAI.NumberTheory.EllipticRank.Geo.Envelope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- Parameters for the finite Geo construction: primary size `n` (also
`Stage.N` in the reals), auxiliary `L` much larger, and number `half` of
phase positions. At instantiation `n` corresponds to `Geo.N0` (not `Geo.n`). -/
structure Stage where
  n : ℕ
  L : ℝ
  half : ℕ
  lower : 2^40 ≤ (n : ℝ)
  dyadic : ∃ i : ℕ, n = 2^i
  gap : (((n : ℝ)^500)^10000) ≤ L
  compact : L ≤ Real.exp n
  half_pos : 1 ≤ (half : ℝ)
  half_le : (half : ℝ) ≤ L

namespace Stage

variable (p : Stage)

def e : Housing.Env := envelope p.n p.L

def A : ℕ := p.n ^ 500
def w : ℕ := p.n ^ 100
def marker : ℕ := p.n ^ 120
def spec : ℕ := p.n ^ 140
def cat : ℕ := p.n ^ 90

/-- Cast alias. -/
def N : ℝ := p.n

attribute [scoped lcash_rule] lower half_pos

@[scoped lcash_rule lhs] theorem cast_N : p.N = (p.n : ℝ) := rfl

@[scoped lcash_rule lhs] theorem cast_d : (p.e.d : ℝ) = p.N ^ 200 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_A : (p.A : ℝ) = p.N ^ 500 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_w : (p.w : ℝ) = p.N ^ 100 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_marker : (p.marker : ℝ) = p.N ^ 120 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_spec : (p.spec : ℝ) = p.N ^ 140 := Nat.cast_pow _ _

@[scoped lcash_rule lhs] theorem cast_cat : (p.cat : ℝ) = p.N ^ 90 := Nat.cast_pow _ _

@[scoped lcash_rule] theorem gap_A : (p.A : ℝ)^10000 ≤ p.L := by rw [cast_A]; exact p.gap

attribute [scoped lcash_rule lhs] half_le

theorem N_pos : 0 < p.N := by mcash only
theorem L_pos : 0 < p.L := by mcash only
theorem A_pos : 0 < p.A := by mcash only
theorem A_pos' : 0 < (p.A : ℝ) := by mcash only

/-- Also positivity in variable exponent rules. -/
@[scoped lcash_rule] theorem power_sign (x : ℝ) (m : ℕ) :
    x ^ m = x ^ m ∧ (x ≤ 0 ∨ 0 < x^m) := by
  exact ⟨rfl,(le_or_gt x 0).imp_right (fun h => pow_pos h m)⟩

open Lean.Parser.Tactic
/-- Scale arithmetic, uses scoped lcash rules (Stage). -/
syntax &"grows" optConfig (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")? : tactic
macro_rules
| `(tactic| grows $c:optConfig $[[$ts,*]]? $[unfold [$ds,*]]?) =>
  `(tactic| mcash $c:optConfig only $[[$ts,*]]? $[unfold [$ds,*]]?)

end Stage
end OAI.NumberTheory.EllipticRank.Geo
