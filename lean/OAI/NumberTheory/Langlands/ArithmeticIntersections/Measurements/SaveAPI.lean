module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI

/-!
# W:save and record increments

Two copying bounds (integer alphabet with existing digit information; integral box
with coordinate digit information and branch information). They hold also along
the ultrafilter.

We also obtain a width *increment* bound for arbitrary additional records within
one apartment. Since `State.gap` doesn't increase upon adding initial information
or pulling back to another alphabet, one can use this to bound the increment for
any symbol in any state.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory NumberField
open scoped ENNReal RealInnerProductSpace

/-- Absolute octave or other frequency slab. -/
def slab (u : Plane) (a b : ℝ) : Set Plane :=
  {q | |⟪u, q⟫| ∈ Set.Ioo a b}

section
variable {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]

/-- Branch reading of integral values. -/
def Reading.arith {K : Type} [Field K] (σ : K →+* Cp p) (m : ℕ) (y : X → 𝓞 K) : Reading p X :=
  Reading.branch σ m (fun i => algebraMap _ _ (y i))

namespace Spectrum

variable {L : Type} {holds : Book N → Set L → Prop}

/-- Digit depth of an integer signal. -/
def full (S : Spectrum p holds) (a : Apt N) (t : ℝ) (x : L → X)
    (y : X → ℤ) (q : Plane) : ℝ≥0∞ :=
  ⨅ k, S.profile a t x (Reading.digit k (fun i => y i)) q

end Spectrum

end

namespace Window

class SaveLaws [semiOutParam VerticalSystem] : Prop where
  /-- Cost of copying a signal with values in an integer interval of length `M`. -/
  save_int {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {t} {x : L → X} (hx : w.Held s (0,t) x)
      (a : Apt N) (v : Plane) {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
      {M : ℕ} (hM : M ≠ 0) (y : X → ℤ)
      (hint : ∃ c : ℤ, ∀ i, y i ∈ Set.Ico c (c + M))
      {Y : Type} [Finite Y] (z : L → Y) (hz : ∀ i j, y (x i) = y (x j) → z i = z j) :
    w.gap s (w.record (a.atTime t v) z) ≤
    ∫⁻ q in slab u r (p*r),
      ENNReal.ofReal (Real.log M / Real.log p) *
        (ENNReal.ofReal ⟪v,q⟫ - (w.spectrum s).full a t x y q) ∂Λ Plane
  /-- Cost of copying an integral-box signal. -/
  save_box {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {t} {x : L → X} (hx : w.Held s (0,t) x)
      (a : Apt N) (v : Plane) {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
      {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p)
      {ι : Type} [Finite ι] (e : Module.Basis ι ℤ (𝓞 K))
      (m : ℕ) {M : ℕ} (hM : M ≠ 0) (hp : p^m ∣ M) (y : X → 𝓞 K)
      (hbox : ∀ j, ∃ c : ℤ, ∀ i, e.repr (y i) j ∈ Set.Ico c (c + M))
      {Y : Type} [Finite Y] (z : L → Y) (hz : ∀ i j, y (x i) = y (x j) → z i = z j) :
    w.gap s (w.record (a.atTime t v) z) ≤
    ∫⁻ q in slab u r (p*r),
      ENNReal.ofReal (Nat.card ι * Real.log M / Real.log p - m) *
        (ENNReal.ofReal ⟪v,q⟫ - ⨅ j, (w.spectrum s).full a t x
          (fun i => e.repr (y i) j) q) +
      (m : ℝ≥0∞) *
        (ENNReal.ofReal ⟪v,q⟫ - (w.spectrum s).profile a t x (Reading.arith σ m y) q)
      ∂Λ Plane
  /-- Copy an integer signal mod `p^k` via a digit test on one octave. -/
  copy_mod {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
      [Finite L] [Nonempty L]
      (w : Window p N)
      {s : w.State L} {t} {x : L → X} (hx : w.Held s (0,t) x)
      {a : Apt N} {v : Plane} {u : Plane} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r)
      {k : ℕ} {y : X → ℤ}
      (h : ∀ᵐ q ∂Λ Plane, q ∈ slab u r (p*r) → ENNReal.ofReal ⟪v,q⟫ ≤
        (w.spectrum s).profile a t x (Reading.digit k (fun i => y i)) q) :
    w.Held s (a.atTime t v) (fun l => (y (x l) : ZMod (p^k)))

export SaveLaws (save_int save_box copy_mod)
end Window

namespace LocalScene
open Tensor (meanWidth)

open Classical in
class RecordIncrement : Prop where
  records_gap {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
      (c : LocalScene p N)
      {L : Type} [Finite L] (a : Apt N) {s t : Finset Plane} (h : s ⊆ t)
      (hs : ∃ v ∈ s, v.re = 0) (x : L → X) :
    (c.D.records (s.image a.site) x).gap (c.D.records (t.image a.site) x) ≤
    ENNReal.ofReal ((meanWidth t - meanWidth s) * Real.log (Nat.card X))

export RecordIncrement (records_gap)
end LocalScene

/-- Block: copying costs. -/
class SaveAPI [VerticalSystem] : Prop
  extends TestAPI, Window.SaveLaws, LocalScene.RecordIncrement

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
