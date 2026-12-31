module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Bundle.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Paint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Kinematics

/-!
# Shadows of bundles preserve packet colors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


namespace Bundle
variable {a b : Bundle V} {f : b.file.L → a.file.L}

omit [VerticalSystem] in
private lemma exists_cut {I : Type} [Finite I] (r : I → ℕ) :
    ∃ n, (∀ i, r i < n) ∧ ∀ k : ℕ, (∀ i, r i < k) → n ≤ k := by
  classical
  obtain ⟨n,hn⟩ := Finite.exists_le r
  have h : ∃ m, ∀ i, r i < m := ⟨n+1, fun i => Nat.lt_succ_of_le (hn i)⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩

/-- Every realization of a shadow reflects one of the old realizations.
For unfreezing, cut the scales right after the last old scale:
the old raster doesn't use the slower tail, and the translation
uses nothing else. -/
lemma Shadow.reflection (h : a.Shadow b f) {ρ} (hr : b.file.A.Realizes ρ) :
    ∃ r, a.file.A.Realizes r ∧ Mirrors (a.page r) (b.page ρ) f := by
  obtain ⟨_,g,d,ord,fresh,dom⟩ := h
  obtain ⟨n,fast,slow⟩ := exists_cut (ρ ∘ g)
  refine ⟨ρ ∘ g, (fun i j e => hr _ _ (ord i j e)), ?_⟩

  intro Q hQ
  apply (eventually_stitch n _).mpr
  refine Eventually.of_forall fun τ => ?_
  filter_upwards [hQ (d (τ ∘ ρ))] with σ hσ
  let slot := stitch n σ τ ∘ ρ
  refine ⟨_, _, ?_, dom slot⟩
  have eq : slot ∘ g = σ ∘ (ρ ∘ g) := funext fun i => ite_eq_left (fast i)
  have far : d slot = d (τ ∘ ρ) :=
    fresh _ _ (fun j hj => ite_eq_right (slow (ρ j) (fun i => hr _ _ (hj i))).not_gt)
  rw [eq,far]
  exact hσ

/-- Every realization of a shadow retains **all** the colors (on
vertically bounded noncentral cells) of one of the old realizations. -/
lemma Shadow.retains [TestAPI] (h : a.Shadow b f) {ρ} (hr : b.file.A.Realizes ρ) :
    ∃ r, a.file.A.Realizes r ∧ Retains (a.page r) (b.page ρ) f a.port.code := by
  obtain ⟨r,real,mir⟩ := h.reflection hr
  exact ⟨r,real,mir.retains (.of_forall fun σ =>
    (record_mono _ h.1).trans (b.page_axis ρ σ))⟩

end Bundle

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
