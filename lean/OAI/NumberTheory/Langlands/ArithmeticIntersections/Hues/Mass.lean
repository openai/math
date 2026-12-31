module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.KerGap
public import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals

/-!
# Total lengths.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Combinatorics.Langlands

open Filter Submodule
open scoped ENNReal

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
variable {p : ℕ} {v : R → ℝ≥0∞}

open Function
variable [Module R N]

def mass (v : R → ℝ≥0∞) (M : Type) [AddCommGroup M] [Module R M] :=
  valGap v (⊤ : Submodule R M) ⊥

lemma mass_lift (v : R → ℝ≥0∞) (f : M →ₗ[R] N) (hf : Surjective f) :
    mass v N = valGap v ⊤ f.ker := by
  rw [← gap_range, LinearMap.range_eq_top.mpr hf]
  rfl

lemma mass_congr (v : R → ℝ≥0∞) (e : M ≃ₗ[R] N) :
    mass v M = mass v N := by
  rw [mass_lift v (e : M →ₗ[R] N) e.surjective, LinearMap.ker_eq_bot.mpr e.injective]
  rfl

lemma mass_quotient (v : R → ℝ≥0∞) (X : Submodule R M) :
    mass v (M ⧸ X) = valGap v ⊤ X := by
  rw [mass_lift v X.mkQ X.mkQ_surjective, ker_mkQ]

namespace Grav

open ArithmeticGeometry.Langlands

variable (h : Grav p v)
variable {P : Type} [AddCommGroup P] [Module R P]
include h

lemma mass_exact (f : M →ₗ[R] N) (g : N →ₗ[R] P) (he : Exact f g) (hg : Surjective g) :
    mass v N = valGap v ⊤ f.ker + mass v P := by
  rw [mass_lift _ g hg, ← gap_range, LinearMap.exact_iff.mp he, add_comm]
  exact (h.add bot_le le_top).symm

lemma mass_short (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    mass v N = mass v M + mass v P := by
  rw [h.mass_exact f g he hg, LinearMap.ker_eq_bot.mpr hf]
  rfl

lemma mass_pair (b : R) : mass v (R ⧸ boxPair (p : R) b) = v b := by
  rw [mass_quotient, h.residue _ (boxPair_left _ _)]
  refine le_antisymm (iInf₂_le b (boxPair_right _ _)) (le_iInf₂ fun x hx ↦ ?_)
  obtain ⟨y,z,rfl⟩ := mem_boxPair.mp hx
  rw [h.compat (a := y * p + z*b) (b := z*b) (by simp), h.mul]
  exact le_add_self

lemma mass_rect {b : R} (hb : BoxRegularMod (p : R) b) (n : ℕ) :
    mass v (R ⧸ boxPair ((p : R)^n) b) = n * v b := by
  induction n with
  | zero => rw [mass_quotient, pow_zero, boxPair_one_left, h.zero le_rfl, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ', h.mass_short _ _ (hb.inj _) (boxPair_exact _ _ _) (factor_surjective _),
      ih, h.mass_pair, Nat.cast_succ, add_mul, one_mul]

lemma mass_prod : mass v (M × N) = mass v M + mass v N :=
  h.mass_short (LinearMap.inl _ _ _) (LinearMap.snd _ _ _) LinearMap.inl_injective
    (LinearMap.exact_iff.mpr (LinearMap.ker_snd _ _ _)) LinearMap.snd_surjective

lemma mass_fin (k : ℕ) : mass v (Fin k → M) = k * mass v M := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact h.zero (fun x _ ↦ by rw [Subsingleton.elim x 0]; exact zero_mem _)
  | succ k ih =>
    rw [← mass_congr v (Fin.consLinearEquiv R (fun _ : Fin (k+1) ↦ M)),
      h.mass_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
