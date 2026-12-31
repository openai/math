module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Shop
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Abode

/-!
# Cash apertures recover profiles by patch tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator Filter

variable {p : ℕ} [Fact p.Prime] {N L M : Type} [Finite L] [Finite M]
variable {X : Type} [Finite X]

theorem Shop.focus [Process] {c : LocalScene p N} {A : Scope c.D.data L}
    (h : Shop c A) (f : L → M) : Shop c (A.focus f) :=
  fun _ hz => A.focus_openTo f (h _ (hz.pull f))

namespace Lens.Shops

open Page

variable [Process] {w : Window p N} {v : Lens w L} (h : v.Shops)
include h

theorem focus (f : L → M) : (v.focus f).Shops := fun n => (h n).focus f

variable [Literal.Helpers]

/-- Held means exactly that one can afford to append the record. -/
theorem held (b) (x : L → X) :
    w.Held v.till b x ↔ v.Pays (fun n => (w.record b x n).val) := by
  rw [w.held_iff]
  exact h.free (fun n => resident_record _ b x)

theorem held_focus (b) (f : L → M) (x : M → X) :
    w.Held (v.focus f).till b x ↔ w.Held v.till b (x ∘ f) := by
  rw [(h.focus f).held, pays_focus, h.held, ← w.pull_record]
  rfl

variable [Nonempty L] [Nontrivial N] [VerticalSystem] [VerticalSystem.Law]
  [ResidentAPI] [DigitLaws] [ProfileAPI]
variable (a : Apt N) {t : ℝ} {r : Reading p X}

/-- Read the spectrum off-center through payments alone. -/
theorem depth (x : L → X) (hr : r.Valid)
    (hx : w.Held v.till (0,t) x) {q} (hq : q ≠ 0) :
    (w.spectrum v.till).profile a t x r q =
      ⨆ d : Patch, ⨆ (_ : (v.focus x).Pays (fun n => (w.test a t r d.depth n).val)), d.val q := by
  have eq (d : Patch) : (v.focus x).Pays (fun n => (w.test a t r d.depth n).val) ↔
      (w.spectrum v.till).Accepts a t x r d.depth := by
    rw [pays_focus, ← window_perfect a t hr]
    exact (h.free fun n => (resident_test _ _ _ hr d).pull x).symm
  simp_rw [eq]
  exact recover hq hr hx

theorem profile_focus [Nonempty M] (f : L → M) (x : M → X) (hr : r.Valid)
    (hx : w.Held v.till (0,t) (x ∘ f)) {q} (hq : q ≠ 0) :
    (w.spectrum (v.focus f).till).profile a t x r q =
      (w.spectrum v.till).profile a t (x ∘ f) r q := by
  rw [(h.focus f).depth a x hr ((h.held_focus ..).mpr hx) hq,
    h.depth a _ hr hx hq]
  simp_rw [pays_focus, Probe.pull_comp]

end Lens.Shops
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
