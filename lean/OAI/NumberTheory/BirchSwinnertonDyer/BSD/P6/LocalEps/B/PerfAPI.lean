module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Perf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Generate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.Point

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B

variable {I J : Band}

theorem continuous_gal : ContinuousSMul (Gp p) (B p J) := by
  exact continuous_gal_impl

instance : ContinuousSMul (Gp p) (B p J) := continuous_gal

lemma res_injective (h : J ≤ I) : Function.Injective (res (p:=p) h) := by
  exact res_injective_impl h

lemma phi_bijective (p : Nat.Primes) (J : Band) :
    Function.Bijective (phi (le_refl (J.shift p))) := by
  exact phi_bijective_impl p J

lemma X_gal (g : Gp p) (k : ℕ) (h : chiQp p g = k) (J : Band) (n : ℕ) :
    g • (1 + X p J n) = (1 + X p J n) ^ k := by
  exact X_gal_impl g k h J n

lemma isUnit_X (n : ℕ) (h : valX p J.hi n < 1) : IsUnit (X p J n) := by
  exact isUnit_X_impl n h

lemma norm_X (s : Rad) (n : ℕ) (h : valX p s n < 1) :
    ‖X p (Band.pt s) n‖ = radX p s n := by
  exact norm_X_impl s n h

lemma gauss_X (s : Rad) (n : ℕ) (h : valX p s n < 1)
    (u : (B p (Band.pt s))ˣ) (hu : u.val = X p (Band.pt s) n)
    (S : Finset ℤ) (a : ℤ → ℚ_[p]) (r : ℝ) :
    ‖∑ i ∈ S, a i • (u ^ i).val‖ ≤ r ↔
      0 ≤ r ∧ ∀ i ∈ S, ‖a i‖ * radX p s n ^ i ≤ r := by
  exact gauss_X_impl s n h u hu S a r

lemma invariant_dense (x : B p J) (hx : ∀ g : Gp p, chiQp p g = 1 → g • x = x)
    (U : Submodule ℚ_[p] (B p J)) (hU : IsClosed (U : Set (B p J)))
    (base : ∀ᶠ n in Filter.atTop, ∀ (u : (B p J)ˣ), u.val = X p J n →
      ∀ i : ℤ, (u ^ i).val ∈ U) : x ∈ U := by
  exact invariant_dense_impl x hx U hU base

lemma t_ne_zero (p : Nat.Primes) : t p (Band.core p) ≠ 0 := by
  exact t_ne_zero_impl p

lemma t_gal (g : Gp p) : g • t p (Band.core p) = chiQp p g • t p (Band.core p) := by
  exact t_gal_impl g

lemma res_t (h : J ≤ Band.core p) : res h (t p (Band.core p)) = t p J := by
  exact res_t_impl h

lemma phi_t (h : J.shift p ≤ Band.core p) :
    phi h (t p (Band.core p)) = p.val * t p J := by
  exact phi_t_impl h

lemma unit_t (s : Rad) (h : Band.pt s ≤ Band.core p) (hs : s.val < 1) :
    IsUnit (t p (Band.pt s)) := by
  exact unit_t_impl s h hs

lemma norm_t (s : Rad) (h : Band.pt s ≤ Band.core p) (hs : s.val < 1) :
    ‖t p (Band.pt s)‖ = (p.val : ℝ)^(-(s.val * depth p)) := by
  exact norm_t_impl s h hs

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
