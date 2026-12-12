module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.Kernel
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.ZMod.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittInterpolation

/-!
# The marginal interpolation

We construct the kernels from t:marginal. We use selector polynomials
instead of taking moments then inverting Vandermonde, and implement
degree arguments by naturality in the coefficient ring.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open WittPacking
open Polynomial hiding map

variable {I J A F : Type} {q e n : ℕ} [Fact q.Prime] [Field F]

local notation "W" => TruncatedWittVector q e F
local notation "G" => ZMod (q ^ e)
local notation "τ" => teich q e

/-- Selector for an added signal after substitution. -/
private def slope (n : ℕ) (u x z : W) : Polynomial F :=
  sel n (τ X * map C u + map C x - map C z)

private theorem eval_slope (u x z : W) (t : F) :
    (slope n u x z).eval t = sel n (τ t * u + x - z) := by
  have spec (w : W) : map (evalRingHom t) (map C w) = w := by ext; simp
  change evalRingHom t (sel n _) = _
  rw [map_sel, map_sub, map_add, map_mul, map_teich, spec, spec, spec]
  simp

/-- The central substitution, with degeneration parameter t. -/
private def point (g : Grid q e n F) (t : F) (x u : Fin n → A → G) (a : A) : W :=
  g.vec u a + τ t⁻¹ * g.vec x a

variable [Fintype A]

private theorem pack (g : Grid q e n F)
    {L : (A → G) → G} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (x : Fin n → A → G) :
    ∑ a, l a • g.vec x a = g.enc (L ∘ x) := by
  have : L ∘ x = ∑ a, l a • (fun i => x i a) := by
    funext i
    rw [Finset.sum_apply]
    exact h _
  rw [this, map_sum]
  simp only [map_zsmul, Grid.vec]

private theorem at_point (g : Grid q e n F)
    {L : (A → G) → G} {l : A → ℤ} (h : ∀ v, L v = ∑ a, l a • v a)
    (t : F) (x u : Fin n → A → G) :
    ∑ a, l a • point g t x u a = g.enc (L ∘ u) + τ t⁻¹ * g.enc (L ∘ x) := by
  simp only [point, smul_add, Finset.sum_add_distrib]
  rw [← pack g h, ← pack g h, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm ..).symm

variable [DecidableEq A] [Fintype I] [Fintype J]
variable (F) [IsAlgClosed F] [CharP F q]

/-- Marginal interpolation kernels for integer signals. The excess number
of fresh inputs can be chosen constant. -/
public theorem kernels (L : I → (A → G) → G) (M : J → (A → G) → G)
    (hL : ∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a)
    (hM : ∀ j, ∃ c : A → ℤ, ∀ v, M j v = ∑ a, c a • v a) :
    ∃ c, ∀ n, n ≠ 0 → Nonempty (Kernel F L M n (n + c)) := by
  choose l hl using hL
  choose m hm using hM
  obtain ⟨c, hc⟩ := interpolation q e F (Sum.elim l m)
  refine ⟨c, fun n hn => ?_⟩
  obtain ⟨g⟩ := grid_nonempty q e F hn
  obtain ⟨g'⟩ := grid_nonempty q e F (show n + c ≠ 0 by omega)
  choose k hk using hc n g'
  refine ⟨{
    center t x y u := k (point g t x u) y
    old t lx ly o := sel n (g'.enc ly - (τ t⁻¹ * g.enc lx + g.enc o))
    added t my p := sel n (τ t * g'.enc my - g.enc p)
    poly x u o p :=
      (∏ i, C (sel n (g.enc (L i ∘ u) - g.enc (o i)))) *
        (∏ j, slope n (g.enc (M j ∘ u)) (g.enc (M j ∘ x)) (g.enc (p j)))
    eval := ?_
    at_zero := ?_
  }⟩
  · intro x u o p t ht
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    have h := hk (point g t x u) (Sum.elim (fun _ => 1) (fun _ => τ t))
      (Sum.elim (fun i => τ t⁻¹ * g.enc (L i ∘ x) + g.enc (o i)) (fun j => g.enc (p j)))
    -- On the big grid, both factors can locally use their signal of y.
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      fun i => pack g' (hl i), fun j => pack g' (hm j)] at h
    rw [h]
    apply congrArg₂ (· * ·)
    · -- Old signal: the divergent contribution cancels.
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [at_point g (hl i), ← sub_sub, add_sub_cancel_right]
    · -- Added signal: the growing term gives x, the other is scaled by [t].
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [at_point g (hm j), mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one,
        one_mul]
  · intro x u o p
    simp only [eval_mul, eval_prod, eval_C, eval_slope]
    simp [sel_sub_enc hn, Finset.prod_boole, ← ite_and, and_comm]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
