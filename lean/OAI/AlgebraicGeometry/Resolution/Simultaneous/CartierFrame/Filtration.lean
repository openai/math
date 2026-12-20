module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.DegreeFiltration
public import Mathlib.FieldTheory.Perfect

/-!
# Filtrations lowered by Cartier operators

Given a p-basis and denominator `d`, we construct increasing finite-dimensional
subspaces of the fraction field. Level `n` contains every ring element
of degree at most `p^n`. Applying a Cartier operator lowers the level by one,
down to level zero where `d^3` clears all denominators.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}

namespace IsDenominator

variable [PerfectField k] [hp : Fact (Nat.Prime (ringChar k))] [CharP K (ringChar k)]
variable {ι : Type*} [Finite ι] {x : ι → K} {hx : IsPBasis (ringChar k) x} {d : K}

/-- A cleared Cartier coefficient has degree at most `n / p + C` for input degree `n`. -/
theorem exists_degree_bound (hc : IsDenominator A hx d) (G : Generators A) :
    ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃f⦄, f ∈ G.level n → ∀ i, d * hx.coeff f i ∈ G.level (n / ringChar k + C) := by
  refine G.exists_degree_bound_of_frobenius hp.out.pos (surjective_frobenius k (ringChar k))
    (fun i f => d * hx.coeff f i)
    (fun i y z => ?_) (fun i y z => ?_) (fun i y hy => hc hy i)
  · rw [hx.coeff_add, Pi.add_apply, mul_add]
  · rw [hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Cartier operators preserve the square denominator and take degree
`n` to at most `n / p + C`. -/
theorem exists_sq_degree_bound (hc : IsDenominator A hx d) (G : Generators A) (hd : d ∈ A) :
    ∃ C : ℕ, ∀ ⦃n : ℕ⦄ ⦃f⦄, d ^ 2 * f ∈ G.level n →
      ∀ i, d ^ 2 * hx.coeff f i ∈ G.level (n / ringChar k + C) := by
  by_cases h : d = 0
  · subst d
    refine ⟨0, fun {n f} _ i => ?_⟩
    simp
  have hd' : d ^ 2 ≠ 0 := pow_ne_zero 2 h
  obtain ⟨C, hC⟩ := G.exists_degree_bound_of_frobenius hp.out.pos (surjective_frobenius k (ringChar k))
    (fun i f => d ^ 2 * hx.coeff (f / d ^ 2) i)
    (fun i y z => by rw [add_div, hx.coeff_add, Pi.add_apply, mul_add])
    (fun i y z => by
      rw [mul_div_assoc, hx.coeff_pow_mul, Pi.smul_apply, smul_eq_mul, mul_left_comm])
    (fun i y hy => hc.sq_mul_coeff_mem hd (by simpa only [mul_div_cancel₀ _ hd'] using hy) i)
  exact ⟨C, fun {n f} hf i => by simpa only [mul_div_cancel_left₀ _ hd'] using hC hf i⟩

/-- If the denominator is one, each Cartier operator eventually lowers degree. -/
theorem eventually_coeff_mem_level (hc : IsDenominator A hx 1) (G : Generators A) :
    ∃ D : ℕ, ∀ n ≥ D, ∀ ⦃f⦄, f ∈ G.level (n + 1) →
      ∀ i, hx.coeff f i ∈ G.level n := by
  obtain ⟨C, hC⟩ := hc.exists_degree_bound G
  refine ⟨2 * C + 1, fun n hn f hf i => G.level_mono (?_ : (n + 1) / ringChar k + C ≤ n) ?_⟩
  · have : (n + 1) / ringChar k ≤ (n + 1) / 2 := Nat.div_le_div_left hp.out.two_le (by decide)
    omega
  · simpa only [one_mul] using hC hf i

end IsDenominator

variable {ι : Type*} [Finite ι] {x : ι → K}

/-- Finite-dimensional spaces containing the degree filtration at powers of `p`. -/
structure Filtration (hx : IsPBasis (ringChar k) x) (d : K) (G : Generators A) where
  space : ℕ → Submodule k K
  finite (n : ℕ) : Module.Finite k (space n)
  mono : Monotone space
  covers (n : ℕ) : G.level (ringChar k ^ n) ≤ space n
  coeff_mem : ∀ {n : ℕ} {f}, f ∈ space (n + 1) → ∀ i, hx.coeff f i ∈ space n
  cube_mul_mem : ∀ {f}, f ∈ space 0 → d ^ 3 * f ∈ A

attribute [instance] Filtration.finite

variable [PerfectField k] [hp : Fact (ringChar k).Prime] [CharP K (ringChar k)]

/-- The initial space can include any finite set whose denominators divide `d^2`. -/
theorem IsDenominator.exists_filtration {hx : IsPBasis (ringChar k) x} {d : K}
    (hc : IsDenominator A hx d) (hd : d ∈ A) (hne : d ≠ 0) (G : Generators A)
    {s : Set K} (hs : s.Finite) (hm : ∀ f ∈ s, d ^ 2 * f ∈ A) :
    ∃ S : Filtration hx d G, s ⊆ S.space 0 := by
  obtain ⟨C, hC⟩ := hc.exists_sq_degree_bound G hd
  obtain ⟨D, hD⟩ := G.exists_level (pow_mem hd 2)
  obtain ⟨E, hE⟩ := G.exists_level_subset (hs.image (d ^ 2 * ·))
    (Set.image_subset_iff.mpr fun _ hf => hm _ hf)
  let B := 2 * C + D + E
  let T := LinearMap.mulLeft k (d ^ 2)
  refine ⟨{
    space := fun n => Submodule.comap T (G.level (B + ringChar k ^ n))
    finite := ?_
    mono := ?_
    covers := ?_
    coeff_mem := ?_
    cube_mul_mem := ?_
  }, ?_⟩
  · intro n
    apply Module.Finite.of_injective (T.restrict (q := G.level _) fun _ hf => hf)
    intro f g h
    exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 hne) (congrArg Subtype.val h))
  · intro i j hij
    exact Submodule.comap_mono (G.level_mono (Nat.add_le_add_left
      (Nat.pow_le_pow_right hp.out.pos hij) _))
  · intro n f hf
    exact G.mem_level_mono (by omega) (G.mul_mem_level hD hf)
  · intro n f hf i
    have h : (B + ringChar k ^ (n + 1)) / ringChar k + C ≤ B + ringChar k ^ n := by
      rw [pow_succ, Nat.add_mul_div_right _ _ hp.out.pos]
      have : B / ringChar k ≤ B / 2 := Nat.div_le_div_left hp.out.two_le (by decide)
      omega
    exact G.mem_level_mono h (hC hf i)
  · intro f hf
    rw [Submodule.mem_comap] at hf
    rw [pow_succ', mul_assoc]
    exact mul_mem hd (G.level_le (B + ringChar k ^ 0) hf)
  · intro f hf
    exact G.mem_level_mono (show E ≤ B + ringChar k ^ 0 by omega) (hE (Set.mem_image_of_mem _ hf))

end OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame
