module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PacketAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Copying; exact digit price on a shell

Definitions of two landmarks of W. Proof of copying from profile laws; interface for
arbitrary shell prices.

In `DigitPriceTheorem`, each row uses a real-valued threshold (positive part understood).
Infinite thresholds are encoded by listing all the truncations as rows. The total joint
colength is by finite exhaustion, so for an infinite threshold this uses all finite
levels together with finite lists of other rows. Allows total price infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable [VerticalSystem]
variable {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
  [Finite L] [Nonempty L]
variable (w : Window p N)

/-- W:copy conclusion. -/
structure Copying (s : w.State L) (t : ℝ) (x : L → X) (a : Apt N) (v : Plane) : Prop where
  digit : w.Held s (a.atTime t v) x ↔
    ∀ i : X, ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ (w.spectrum s).profile a t x
      (Reading.digit 1 (({i} : Set X).indicator 1)) q
  physical : w.Held s (a.atTime t v) x ↔
    ∀ i : X, ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ (w.spectrum s).profile a t x
      (Reading.physical (({i} : Set X).indicator 1)) q

  profile : w.Held s (a.atTime t v) x → ∀ r : Reading p X, r.Valid →
    ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ (w.spectrum s).profile a t x r q

/-- W:copy. -/
def CopyingTheorem : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N L X : Type} [Nontrivial N] [Finite X]
    [Finite L] [Nonempty L] (w : Window p N)
    {s : w.State L} {t : ℝ} {x : L → X} (_ : w.Held s (0,t) x) (a : Apt N) (v : Plane),
    Copying w s t x a v

omit [VerticalSystem] [Nonempty L] [Nontrivial N] in
lemma Window.held_letters {s : w.State L} {x : L → X} {site}
    (h : ∀ i, w.holds s site (x ⁻¹' {i})) : w.Held s site x := by
  have g : w.Free s (⨆ i, w.record site (bitOf (x ⁻¹' {i}))) := w.free_iSup.mpr h
  refine w.held_iff.mpr (g.mono le_rfl fun i => ?_)
  rw [iSup_apply]
  refine (w.c i).D.record_span site _ fun l l' e => ?_
  simpa using e (x l')

theorem copying_of_profile [DigitLaws] [ProfileAPI] : CopyingTheorem := by
  classical
  intro p _ N L X _ _ _ _ w s t x hx a v
  let S := w.spectrum s
  refine ⟨⟨fun h _ => S.profile_site hx h (Reading.valid_digit ..), ?_⟩,
    ⟨fun h _ => S.profile_site hx h (Reading.valid_physical ..), ?_⟩,
    fun h _ => S.profile_site hx h⟩
  · intro h
    refine w.held_letters fun i => (S.digit_copy a v (hx _)).mpr fun q => ?_
    rw [← S.evalDigit_indicator hx, ← S.profile_digit]
    exact h i q
  · intro h
    let := Fintype.ofFinite X
    refine w.held_letters fun i => S.copy (hx _) fun c r hr => ?_
    let y : X → unitBall (Cp p) := ({i} : Set X).indicator 1
    have bit : S.signal t x (fun j => y j) = S.bit t (x ⁻¹' {i}) := by
      rw [Spectrum.signal_def, finsum_eq_sum_of_fintype, Finset.sum_eq_single i]
      · simp [y]
      · intro j _ hj; simp [y,hj]
      simp
    rw [← bit, S.physical_cell hx]
    intro q hq
    exact (ENNReal.ofReal_le_ofReal (hr q hq)).trans (h i q)

open Digit

/-- W:digit. -/
def DigitPriceTheorem : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N D ι : Type} [Nontrivial N] [AddCommGroup D] [Finite D]
    [PPower p D] [Countable ι] (c : LocalScene p N)
    (a : Apt N) (t : ℝ) (r : ι → Row p D) (f : ι → Plane → ℝ)
    (_ : ∀ i, IsDepth (f i)) {v} (_ : v ≠ 0) {b} (_ : 0 < b)
    (_ : ∀ i, ∀ q ∉ slab v b (p*b), f i q ≤ 0),
    (c.D.record (0,t) id ⊔ ⨆ i, c.test a t (r i).reading (f i)).val.price =
      ∫⁻ q, ⨆ s : Finset ι, boxOut p ⊤ (Reading.balls (fun i : s => (r i).reading)
        (fun i => f i q)) ∂Λ Plane

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
