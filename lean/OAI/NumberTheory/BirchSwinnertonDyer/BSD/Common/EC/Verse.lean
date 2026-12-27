module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fare

/-!
# Interpolation law with ring coefficient

A convenient generalization of `Crit`, allowing a varying
coefficient (e.g., the smoothing multipliers).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch
open Nat (Primes)

variable {R : Type} [CommRing R] [TopologicalSpace R]

/-- Critical interpolation with varying coefficient. -/
def Verse (E : EC ℚ) (y : E.cofShape → ℤ) (p : Primes) [Algebra ℤ_[p] R]
    (χ : Γ →* R) (S : Finset Primes) (d : R) (z : Γ → E.cofShape → R) : Prop :=
  ∀ (j : Warp p) (f : R →+* ℂ), Test p χ j f →
    E.Pass y j (fun g => f (χ g)) (rinse f z)
      (f d * E.twS S (fun q => f (χ (ratPlace q).arithFrob)))

variable {E : EC ℚ} {y : E.cofShape → ℤ} {p : Primes} [Algebra ℤ_[p] R] {χ : Γ →* R}
variable {S T : Finset Primes} {c d : R} {z w : Γ → E.cofShape → R}

theorem verse_base {b : ℤ_[p]} :
    E.Verse y p χ S (algebraMap _ _ b) z ↔ E.Crit y p χ S b z :=
  forall_congr' fun j => forall_congr' fun f => forall_congr' fun hf => by rw [hf.comm]

theorem Crit.verse {b : ℤ_[p]} (h : E.Crit y p χ S b z) :
    E.Verse y p χ S (algebraMap _ _ b) z :=
  verse_base.mpr h

theorem verse_zero :
    E.Verse y p χ S 0 z ↔ E.Crit y p χ S 0 z := by rw [← verse_base, map_zero]

theorem Verse.zero : E.Verse y p χ S 0 0 := verse_zero.mpr Crit.zero

theorem Verse.add (h : E.Verse y p χ S c z) (g : E.Verse y p χ S d w) :
    E.Verse y p χ S (c + d) (z + w) := by
  intro j f hf
  rw [rinse_add, map_add, add_mul]
  exact (h j f hf).add (g j f hf)

theorem Verse.smul (h : E.Verse y p χ S d z) (r : R) :
    E.Verse y p χ S (r * d) (r • z) := by
  intro j f hf
  rw [rinse_smul, map_mul, mul_assoc]
  exact (h j f hf).smul _

theorem Verse.neg (h : E.Verse y p χ S d z) :
    E.Verse y p χ S (-d) (-z) := by
  simpa using h.smul (-1)

theorem Verse.coin (h : E.Verse y p χ S d z) (hc : Continuous χ)
    (hw : Coin (E.gear p χ) z w) : E.Verse y p χ S d w := by
  obtain ⟨x, rfl⟩ := hw.symm
  simpa only [add_zero] using h.add (verse_zero.mpr (Crit.of_post hc x))

theorem Verse.unsmul (h : E.Verse y p χ S (c * d) (c • z))
    (hn : ∀ j f, Test p χ j f → f c ≠ 0) :
    E.Verse y p χ S d z := by
  intro j f hf
  have g := (h j f hf).smul (f c)⁻¹
  rwa [rinse_smul, map_mul, mul_assoc, inv_smul_smul₀ (hn _ _ hf),
    inv_mul_cancel_left₀ (hn _ _ hf)] at g

/-- Move Euler factors between omission set and interpolation coefficient. -/
theorem verse_fare_diff (hp : p ∈ S) (hs : S ⊆ T) :
    E.Verse y p χ T d z ↔ E.Verse y p χ S (E.fare p χ (T \ S) * d) z :=
  forall_congr' fun j => forall_congr' fun f => forall_congr' fun hf => by
    rw [map_mul, hf.tw_fare hp hs, mul_assoc, mul_left_comm]

theorem verse_fare (hp : p ∈ S) :
    E.Verse y p χ S d z ↔ E.Verse y p χ {p} (E.fare p χ S * d) z := by
  have he : (S \ {p}).erase p = S.erase p := by ext; simp; tauto
  rw [verse_fare_diff (Finset.mem_singleton_self _) (Finset.singleton_subset_iff.mpr hp),
    fare_def, fare_def, he]

theorem Verse.uninsert (hp : p ∈ S) {q : Primes} (hq : q ∉ S)
    (h : E.Verse y p χ (insert q S) d (E.token p χ q • z)) :
    E.Verse y p χ S d z := by
  have he : insert q S \ S = {q} := by
    ext a; by_cases ha : a = q <;> simp [ha, hq]
  have hn : q ≠ p := fun e => hq (e ▸ hp)
  rw [verse_fare_diff hp (Finset.subset_insert ..), he, E.fare_singleton _ hn] at h
  exact h.unsmul fun _ _ hf => hf.token_ne hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
