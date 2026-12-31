module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Ceiling
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Span image under semilinear maps.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Filter Submodule
open scoped ENNReal

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
variable {p : ℕ} {v : R → ℝ≥0∞}

variable [Module S N] {σ : R →+* S}

def emit (α : M →ₛₗ[σ] N) (X : Submodule R M) : Submodule S N :=
  span S (α '' (X : Set M))

variable {α : M →ₛₗ[σ] N} {X Y : Submodule R M} {x : M}

lemma emit_le {Y : Submodule S N} :
    emit α X ≤ Y ↔ X ≤ Y.comap α :=
  span_le.trans Set.image_subset_iff

lemma mem_emit (α : M →ₛₗ[σ] N) (hx : x ∈ X) : α x ∈ emit α X :=
  subset_span ⟨x, hx, rfl⟩

lemma emit_eq_map [RingHomSurjective σ] :
    emit α X = X.map α :=
  span_eq (X.map α)

lemma emit_mono (h : X ≤ Y) : emit α X ≤ emit α Y :=
  emit_le.mpr (h.trans (emit_le.mp le_rfl))

lemma emit_sup : emit α (X ⊔ Y) = emit α X ⊔ emit α Y := by
  apply eq_of_forall_ge_iff
  simp [emit_le]

lemma emit_span (α : M →ₛₗ[σ] N) (s : Set M) :
    emit α (span R s) = span S (α '' s) := by
  apply eq_of_forall_ge_iff
  simp [emit_le, span_le, Set.image_subset_iff]

lemma emit_single : emit α (R ∙ x) = S ∙ α x := by rw [emit_span, Set.image_singleton]

lemma emit_bot : emit α (⊥ : Submodule R M) = ⊥ :=
  bot_unique (emit_le.mpr bot_le)

lemma emit_id : emit LinearMap.id X = X := by rw [emit_eq_map, Submodule.map_id]

lemma emit_top (h : Function.Surjective α) : emit α (⊤ : Submodule R M) = ⊤ := by
  refine top_unique ?_
  intro x _
  obtain ⟨y, rfl⟩ := h x
  exact mem_emit α mem_top

lemma emit_p (α : M →ₛₗ[σ] N) (h : p • x ∈ X) : p • α x ∈ emit α X := by
  simpa only [map_nsmul] using mem_emit α h
