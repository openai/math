module

public import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius

/-! Single Frobenius, including trivial rings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open _root_.AlgebraicGeometry

variable {R S k : Type*} [CommRing R] [CommRing S] [CommRing k]

lemma fro_char {p : ℕ} (φ : R →+* S) (h : (p : R) = 0) : (p : S) = 0 := by
  rw [← map_natCast φ, h, map_zero]

variable (p : ℕ) [Fact p.Prime]

abbrev fro (h : (p : R) = 0) : R →+* R :=
  Scheme.powMapChar R p h 1

lemma fro_apply (h : (p : R) = 0) (r : R) : fro p h r = r ^ p := by
  rw [Scheme.powMapChar_apply, pow_one]

lemma fro_comp (h : (p : R) = 0) (φ : R →+* S) :
    (fro p (fro_char φ h)).comp φ = φ.comp (fro p h) := by
  ext; simp [fro_apply]

lemma fro_over {s t : k →+* R} {h : (p : R) = 0}
    (φ : R →+* S) (e : (fro p h).comp s = t) :
    (fro p (fro_char φ h)).comp (φ.comp s) = φ.comp t := by
  rw [← RingHom.comp_assoc, fro_comp p h φ, RingHom.comp_assoc, e]

end OAI.NumberTheory.Transcendence
