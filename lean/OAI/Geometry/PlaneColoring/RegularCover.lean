module

public import Mathlib.Analysis.Complex.Basic

/-!
# Regular covers

We consider regular closed covers of ℂ indexed by six colors.
-/

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring

abbrev Color := Fin 6

/-- A regular six-color cover of the plane. -/
structure Cover where
  region : Color → Set ℂ
  cover : ∀ x, ∃ a, x ∈ region a
  regular : ∀ a, closure (interior (region a)) = region a
  unique : ∀ ⦃x a b⦄, x ∈ interior (region a) → x ∈ interior (region b) → a = b
  proper : ∀ ⦃x y a⦄, x ∈ interior (region a) → y ∈ interior (region a) → dist x y ≠ 1

namespace Cover

instance : CoeFun Cover (fun _ => Color → Set ℂ) := ⟨region⟩

@[ext (iff := false)]
lemma ext {H K : Cover} (h : ∀ a : Color, H a = K a) : H = K := by
  cases H; cases K; congr
  exact funext h

variable (H : Cover)

lemma closed (a : Color) : IsClosed (H a) := H.regular a ▸ isClosed_closure

/-- Translate the viewing frame by `z`; the sets shift by `-z`. -/
def shift (z : ℂ) : Cover where
  region a := Homeomorph.addRight z ⁻¹' H a
  cover x := H.cover (x + z)
  regular a := by rw [← Homeomorph.preimage_interior, ← Homeomorph.preimage_closure, H.regular]
  unique := by
    intro x a b
    rw [← Homeomorph.preimage_interior, ← Homeomorph.preimage_interior]
    exact fun h h' => H.unique h h'
  proper := by
    intro x y a
    rw [← Homeomorph.preimage_interior, ← dist_add_right x y z]
    exact fun h h' => H.proper h h'

@[simp] lemma mem_shift (x z : ℂ) (a : Color) :
    x ∈ H.shift z a ↔ x + z ∈ H a := Iff.rfl

@[simp] lemma shift_zero : H.shift 0 = H := by
  ext; simp

lemma shift_shift (z w : ℂ) : (H.shift z).shift w = H.shift (w + z) := by
  ext; simp [add_assoc]

/-- Agreement of two covers off a given set. -/
def AgreeOff (B : Set ℂ) (H K : Cover) : Prop :=
  ∀ x ∉ B, ∀ a : Color, x ∈ H a ↔ x ∈ K a

/-- Use miss-compact sets as a subbasis. This also makes hit-open sets open
since our sets are regular closed and their interiors partition a dense set. -/
instance topology : TopologicalSpace Cover :=
  TopologicalSpace.generateFrom {s | ∃ a B, IsCompact B ∧ s = {H | Disjoint (H.region a) B}}

end Cover
end OAI.Geometry.PlaneColoring
