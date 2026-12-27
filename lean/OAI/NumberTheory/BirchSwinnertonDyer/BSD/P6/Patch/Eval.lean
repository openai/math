module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Vanish
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
Evaluations in the extra formal variable. We use `Y` in prose; ring
`PowerSeries R`, where `R` can itself be a series ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Function IsLocalRing PowerSeries
open scoped PowerSeries.WithPiTopology

variable (p : Primes) (n : Option ℕ)
    (R : Type) [CommRing R] [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]

/-- Test points in the extra variable: $0$ and $p^{n+1}$. -/
def dotY (p : Primes) (n : Option ℕ) : ℕ :=
  n.elim 0 (fun k => p.val ^ (k + 1))

theorem dotY_mem : (dotY p n : R) ∈ maximalIdeal R := by
  cases n with
  | none => simp [dotY]
  | some k =>
    simp only [dotY, Option.elim_some, Nat.cast_mul, pow_succ]
    exact Ideal.mul_mem_left _ _ (Tight.prime_mem R p.val)

theorem exists_evalY :
    ∃ e : PowerSeries R →+* R, (∀ x, e (C x) = x) ∧ e X = dotY p n := by
  let := IsTopologicalAddGroup.rightUniformSpace R
  have := Tight.linear R
  have ha : HasEval (dotY p n : R) := by
    apply (Tight.basis R).tendsto_right_iff.mpr
    intro i _
    filter_upwards [Filter.eventually_ge_atTop i] with j hj
    exact Ideal.pow_le_pow_right hj (Ideal.pow_mem_pow (dotY_mem p n R) j)
  exact ⟨eval₂Hom (Tight.continuous (RingHom.id R)) ha, by simp [coe_eval₂Hom]⟩

/-- Evaluate at a test point (none: zero; some n: positive p-power). -/
def evalY : PowerSeries R →+* R := (exists_evalY p n R).choose

theorem continuous_evalY : Continuous (evalY p n R) :=
  Tight.continuous _

theorem evalY_C (x : R) : evalY p n R (C x) = x :=
  (exists_evalY p n R).choose_spec.1 x

theorem evalY_X : evalY p n R X = dotY p n :=
  (exists_evalY p n R).choose_spec.2

theorem evalY_algebraMap (x : ℤ_[p]) :
    evalY p n R (algebraMap ℤ_[p] (PowerSeries R) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ R]
  exact evalY_C p n R _

theorem evalY_surjective : Surjective (evalY p n R) :=
  fun x => ⟨_, evalY_C p n R x⟩

theorem dvd_sub_evalY (f : PowerSeries R) :
    X - (dotY p n : PowerSeries R) ∣ f - C (evalY p n R f) := by
  simpa only [evalY_X, map_natCast] using dvd_sub_eval (evalY p n R) (evalY_C p n R) f

theorem eq_of_dvd_sub {f : PowerSeries R} {x : R}
    (h : X - (dotY p n : PowerSeries R) ∣ f - C x) : evalY p n R f = x := by
  simpa [evalY_X, evalY_C, sub_eq_zero] using map_dvd (evalY p n R) h

theorem evalY_none : evalY p none R = constantCoeff := by
  ext f
  apply eq_of_dvd_sub
  simp [dotY, X_dvd_iff]

variable {R}

theorem map_evalY {A : Type} [CommRing A] [TopologicalSpace A] [Tight A] [Algebra ℤ_[p] A]
    (φ : R →+* A) (f : PowerSeries R) :
    φ (evalY p n R f) = evalY p n A (map φ f) := by
  refine (eq_of_dvd_sub p n A ?_).symm
  simpa using map_dvd (map φ) (dvd_sub_evalY p n R f)

open Filter Topology

theorem evalY_close (k : ℕ) (f : PowerSeries R) :
    (p.val : R) ^ (k+1) ∣ evalY p (some k) R f - constantCoeff f := by
  simpa [evalY_C, evalY_X, evalY_none, dotY] using
    map_dvd (evalY p (some k) R) (dvd_sub_evalY p none R f)

theorem tendsto_evalY (f : PowerSeries R) :
    Tendsto (fun k => evalY p (some k) R f) atTop (𝓝 (constantCoeff f)) := by
  rw [← tendsto_sub_nhds_zero_iff, (Tight.basis R).tendsto_right_iff]
  intro i _
  filter_upwards [eventually_ge_atTop i] with k hk
  exact Ideal.pow_le_pow_right (Nat.le_succ_of_le hk)
    (Ideal.mem_of_dvd _ (evalY_close p k f) (Ideal.pow_mem_pow (Tight.prime_mem R p.val) _))

variable [IsDomain R]

theorem evalY_ext (hp : (p.val : R) ≠ 0) {f g : PowerSeries R}
    (h : ∀ᶠ k : ℕ in atTop, evalY p (some k) R f = evalY p (some k) R g) : f = g := by
  refine sub_eq_zero.mp (constantCoeff_divXPowOrder_eq_zero_iff.mp
    (tendsto_nhds_unique_of_eventuallyEq (tendsto_evalY p _) tendsto_const_nhds ?_))
  filter_upwards [h] with k hk
  have hv : evalY p (some k) R (f - g) = 0 := by simp [hk]
  rw [← X_pow_order_mul_divXPowOrder (f := f - g), map_mul, map_pow, evalY_X] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by simp [dotY, hp])

theorem continuous_of_evalY (hp : (p.val : R) ≠ 0)
    {A : Type*} [TopologicalSpace A] (f : A → PowerSeries R)
    (h : ∀ᶠ k : ℕ in atTop, Continuous (evalY p (some k) R ∘ f)) : Continuous f := by
  let I := {k : ℕ // Continuous (evalY p (some k) R ∘ f)}
  have e : IsClosedEmbedding (fun g (i : I) => evalY p (some i.val) R g) :=
    (continuous_pi (fun _ => continuous_evalY ..)).isClosedEmbedding
      (fun _ _ E => evalY_ext p hp (h.mono fun k hk => congrFun E ⟨k, hk⟩))
  exact e.continuous_iff.mpr (continuous_pi (fun i => i.property))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
