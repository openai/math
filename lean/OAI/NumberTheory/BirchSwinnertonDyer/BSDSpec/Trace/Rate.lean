module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TransferAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate

/-!
# Mixed input for the number-field estimate

Also half-integral weights and the estimates with the scaling undone.
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open BSD Filter Transfer Sums
open scoped Abelian BigOperators

variable {K : Type} [Field K] [NumberField K] [Places K]
  {V : Rho (GalAbs K)}
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {E : IntermediateField ℚ ℂ} {α : ℝ} {w : ℕ}

local notation "Pure" => IsPure (standard K)
local notation "Mixed" => IsMixed (standard K)

lemma IsMixed.ss (h : Mixed ℓ E α V) : Mixed ℓ E α V.ss :=
  h.of_char V.char_ss_fun V.ker_le_ss

lemma IsPure.ss (h : Pure ℓ E w V) : Pure ℓ E w V.ss :=
  h.of_char V.char_ss_fun V.ker_le_ss

namespace Transfer

lemma two_mul_m (h : Active ((w : ℝ)/2)) : 2 * m ((w : ℝ)/2) = w := by
  have h₁ := m_le (show 0 ≤ (w : ℝ)/2 by positivity)
  have h₂ := h.lt
  let n := m ((w : ℝ)/2)
  change 2 * n = w
  have : 2 * n ≤ w := by exact_mod_cast (show 2 * (n : ℝ) ≤ w by dsimp [n]; linarith)
  have : w < 2 * n + 1 := by exact_mod_cast (show (w : ℝ) < 2 * n + 1 by dsimp [n]; linarith)
  omega

lemma active_half_iff (w : ℕ) : Active ((w : ℝ)/2) ↔ Even w := by
  refine ⟨fun h ↦ ⟨_, (two_mul_m h).symm.trans (two_mul _)⟩, ?_⟩
  rintro ⟨k, rfl⟩
  rw [show (↑(k+k) : ℝ)/2 = k by push_cast; ring]
  exact active_nat k

local notation "a" => (w : ℝ)/2

private lemma normalize {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {Z : ℝ} {M : ℂ}
    (h : Rate (aggregate q (fun v ↦ (↑((q v : ℝ)^a) : ℂ) * c v)) a (m a) M Z)
    (hM : ¬ Active a → M = 0) :
    Rate (aggregate q c) 0 0 M Z := by
  have h₀ : Rate (aggregate q (fun v ↦ (↑((q v : ℝ)^a) : ℂ) * c v)) a a M Z := by
    by_cases ha : Active a
    · have he : 2 * (m a : ℝ) = w := by exact_mod_cast two_mul_m ha
      rwa [show (m a : ℝ) = a by linarith] at h
    · rw [hM ha] at h ⊢
      exact h.zero_mean (by positivity) le_rfl
  have h₁ := h₀.rpow (-a) (by simp)
  rw [add_neg_cancel] at h₁
  apply h₁.congr
  intro n hn
  rw [aggregate_twist c (fun k ↦ (↑((k : ℝ)^a) : ℂ))]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  simp

variable {D : Type} [Group D] [Fintype D]
  (π : GalAbs K →* D) (hπ : Function.Surjective π)
  (ho : IsOpen (π.ker : Set (GalAbs K)))
  {b : D → ℂ} {c : FPlace K → ℂ} {B : ℕ}

include ho in
lemma Quality.normalized_rate_class_ss (h : Quality (standard K) ℓ E a V) (hs : V.Semisimple)
    (hb : ClassFn b) (hB : Budget E b B)
    (hc : ∀ᶠ v : FPlace K in cofinite, (↑((v.q : ℝ)^a) : ℂ) * c v =
      V.char v.arithFrob * b (π v.arithFrob)) :
    Rate (aggregate FPlace.q c) 0 0 (𝔼 x, (head ℓ a V π hπ).char x * b x)
      (cost K (V.dim - (head ℓ a V π hπ).dim) B a) := by
  apply normalize (w := w)
  · exact (((h.bounds π hπ ho hs).2.2.2 b hb B hB).2 _ hc).1
  · intro ha
    rw [head, _root_.ite_eq_right ha]; simp

include ho in
lemma Quality.normalized_rate_quotient (h : Quality (standard K) ℓ E a V)
    (hc : ∀ᶠ v : FPlace K in cofinite, (↑((v.q : ℝ)^a) : ℂ) * c v = V.char v.arithFrob) :
    Rate (aggregate FPlace.q c) 0 0 (tate ℓ a V.ss)
      (cost K (V.dim - (head ℓ a V.ss π hπ).dim) (Module.finrank ℚ E) a) :=
  normalize (h.rate_quotient π hπ ho hc) (by intro ha; rw [tate, _root_.ite_eq_right ha, Nat.cast_zero])

lemma Quality.normalized_rate (h : Quality (standard K) ℓ E a V)
    (hc : ∀ᶠ v : FPlace K in cofinite, (↑((v.q : ℝ)^a) : ℂ) * c v = V.char v.arithFrob) :
    Rate (aggregate FPlace.q c) 0 0 (tate ℓ a V.ss)
      (cost K (V.dim - tate ℓ a V.ss) (Module.finrank ℚ E) a) :=
  normalize (h.rate hc) (by intro ha; rw [tate, _root_.ite_eq_right ha, Nat.cast_zero])

end Transfer

lemma IsPure.rate (h : Pure ℓ E w V) {c : FPlace K → ℂ}
    (hc : ∀ᶠ v : FPlace K in cofinite, (↑((v.q : ℝ)^((w : ℝ)/2)) : ℂ) * c v = V.char v.arithFrob) :
    Rate (aggregate FPlace.q c) 0 0 (Transfer.tate ℓ (w/2) V.ss)
      (cost K (V.dim - Transfer.tate ℓ (w/2) V.ss) (Module.finrank ℚ E) (w/2)) :=
  h.quality.normalized_rate hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
