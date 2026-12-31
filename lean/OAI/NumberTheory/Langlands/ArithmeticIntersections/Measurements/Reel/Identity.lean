module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Axes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SaveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Identity criterion
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}

variable [SaveAPI]

namespace Axes

variable (A : Axes p D) {u v : Plane} {b : ℝ}

lemma held_iff {s : State c.D.data D} (hx : c.Held s (0,t) id)
    (hu : u ≠ 0) (hb : 0 < b) :
    c.Held s (a.atTime t v) id ↔
      ∀ i, ∀ᵐ q ∂Λ Plane, q ∈ slab u b (p*b) →
        ENNReal.ofReal ⟪v,q⟫ ≤ (c.spectrum s).profile a t id (A.row i).reading q := by
  refine ⟨fun h i => .of_forall (fun q _ =>
    (c.spectrum s).profile_site hx h (A.row i).valid_reading q), fun h => ?_⟩
  simp only [A.row_digit] at h
  have each (i) : c.Held s (a.atTime t v) (fun x => A.eqv x i) := by
    have h' := c.window.copy_mod (s := c.constState s) hx hu hb (h i)
    simp [val] at h'
    exact h'
  rw [c.held_iff]
  refine (Scene.record_span _ _ (fun i x => A.eqv x i)
    (fun _ _ h => A.eqv.injective (funext h))).trans ?_
  exact iSup_le fun i => c.held_iff.mp (each i)

end Axes
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
