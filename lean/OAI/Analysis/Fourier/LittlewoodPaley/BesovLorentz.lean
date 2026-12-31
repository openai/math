module

public import Mathlib.Analysis.Fourier.Inversion
public import OAI.Analysis.SequenceSpaces.Lorentz.StrictBound

/-!
# Dyadic frequency bands and the Besov–Lorentz quasinorm

The blocks are defined on vector fields in arbitrary Euclidean dimension.
Convolution makes them insensitive to null-set changes. In particular one can
apply the band estimates to L² classes without choosing a representative.
-/

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

open _root_.MeasureTheory SequenceSpaces.Lorentz
open scoped FourierTransform ENNReal ContDiff lp

/-- A smooth resolution of the identity off the frequency origin.
The annulus may have arbitrary positive inner and finite outer radius. -/
structure DyadicPartition (d : ℕ) where
  symbol : EuclideanSpace ℝ (Fin d) → ℂ
  smooth : ContDiff ℝ ∞ symbol
  annular : ∃ a b : ℝ, 0 < a ∧ ∀ ξ, symbol ξ ≠ 0 → a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b
  partition : ∀ ξ, ξ ≠ 0 → HasSum (fun j : ℤ => symbol ((2 ^ (-j) : ℝ) • ξ)) 1

namespace DyadicPartition

variable {d m : ℕ} (χ : DyadicPartition d)

/-- Convolution with the kernel of the dilated symbol, written in
coordinates before dilation. -/
def block (j : ℤ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin m) :=
  ∫ y, (𝓕⁻ χ.symbol) y •
    WithLp.toLp 2 (fun i => (f (x - (2 ^ (-j) : ℝ) • y) i : ℂ))

/-- The L∞ size of the j-th band with the homogeneous order −1 weight. -/
def band (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (j : ℤ) : ℝ :=
  (2 ^ (-j) : ℝ) * ⨆ x, ‖χ.block j f x‖

/-- The Lorentz ℓ²,ʰ quasinorm of these band sizes. As for the real-valued
supremum, we use this expression where the corresponding bounds and sums exist. -/
def besovLorentzQuasinorm (h : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  size h (decreasingRearrangement (χ.band f))

/-- A nonnegative sequence b which bounds the frequency bands by rank.
For example, b 0 bounds the weighted block at every frequency and point. -/
structure IsBesovLorentzMajorant (h : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (b : ℕ → ℝ) (β : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ b n
  size_lt :
    let weighted := fun n : ℕ => (n + 1 : ℝ) ^ ((1 : ℝ) / 2 - h.toReal⁻¹) * b n
    ∃ hb : Memℓp weighted h, ‖(⟨_, hb⟩ : lp (fun _ : ℕ => ℝ) h)‖ < β
  majorizes : ∀ n (s : Finset ℤ), n < s.card → ∃ j ∈ s, ∀ x,
    let block := ∫ y, (𝓕⁻ χ.symbol) y •
      WithLp.toLp 2 (fun i => (f (x - (2 ^ (-j) : ℝ) • y) i : ℂ))
    (2 ^ (-j) : ℝ) * ‖block‖ ≤ b n

/-- A strict bound on the order −1 Besov–Lorentz quasinorm, stated in
pointwise form so it also entails finiteness. -/
def HasBesovLorentzBound (h : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (β : ℝ) : Prop :=
  ∃ b, χ.IsBesovLorentzMajorant h f b β

theorem hasBesovLorentzBound_iff (h : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) (β : ℝ) :
    χ.HasBesovLorentzBound h f β ↔
      HasStrictBound h (fun j x => (2 ^ (-j) : ℝ) * ‖χ.block j f x‖) β := by
  constructor
  · rintro ⟨b, nn, ⟨hb, small⟩, maj⟩
    exact ⟨b, nn, hb, small, maj⟩
  · rintro ⟨b, nn, hb, small, maj⟩
    exact ⟨b, nn, ⟨hb, small⟩, maj⟩

variable {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}

/-- Almost-everywhere equal fields have identical blocks at every point. -/
theorem block_congr (e : f =ᵐ[volume] g) (j : ℤ) : χ.block j f = χ.block j g := by
  ext1 x
  have h := Measure.quasiMeasurePreserving_smul
    (volume (α := EuclideanSpace ℝ (Fin d))) (by positivity : (2 ^ (-j) : ℝ) ≠ 0)
  have sub := (volume.measurePreserving_sub_left x).quasiMeasurePreserving.comp h
  unfold block
  apply integral_congr_ae
  filter_upwards [sub.tendsto_ae e] with y hy
  change f (x - (2 ^ (-j) : ℝ) • y) = g (x - (2 ^ (-j) : ℝ) • y) at hy
  rw [hy]

theorem band_congr (e : f =ᵐ[volume] g) : χ.band f = χ.band g := by
  ext1 j
  rw [band, band, χ.block_congr e j]

theorem besovLorentzQuasinorm_congr (e : f =ᵐ[volume] g) (h : ℝ≥0∞) :
    χ.besovLorentzQuasinorm h f = χ.besovLorentzQuasinorm h g := by
  rw [besovLorentzQuasinorm, besovLorentzQuasinorm, χ.band_congr e]

theorem hasBesovLorentzBound_congr (e : f =ᵐ[volume] g) (h : ℝ≥0∞) (β : ℝ) :
    χ.HasBesovLorentzBound h f β ↔ χ.HasBesovLorentzBound h g β := by
  simp only [hasBesovLorentzBound_iff, χ.block_congr e]

end DyadicPartition

end

end OAI.Analysis.Fourier
