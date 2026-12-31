module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# Kernel compatibility for a projected label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac


variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]

omit [IsTopologicalGroup H] in
theorem Box.pull_bar (B : Box L) (φ : G →ₜ* H) {s : Set H} (hs : MeasurableSet s) :
    (B.bar hs).pull φ = B.bar (φ.continuous.measurable hs) := rfl

omit [IsTopologicalGroup H] in
theorem Box.pull_profile (B : Box L) (φ : G →ₜ* H) :
    B.profile.pull φ = B.profile := rfl

namespace Tape.Label.Valid

variable [LengthComplete R.G] {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
  (φ : G →ₜ* H) (hφ : Function.Surjective φ)
include hl ht hφ

theorem slotK_post (B : Box L) (w : ℝ) (f : Profile H) :
    (l.post φ).slotK B w f = l.slotK B w (f.pull φ) := by
  symm
  have hv := hl.post φ hφ
  apply eq_of_le_of_rk_ge
  · apply hv.le_slot ht
    intro C hC s hs
    rw [test_post, ← (C.bar hs - f).mass_pull φ hφ]
    exact hl.slot_candidate ht w (f.pull φ) hC (φ.continuous.measurable hs)

  · apply le_of_eq
    apply sub_right_injective (b := rk (⊤ : (t.S B w).Cut))
    dsimp only
    rw [(hv.slot_laws ht B w).rank, (hl.slot_laws ht B w).rank,
      ← (f ⊓ B.profile).mass_pull φ hφ]
    rfl

theorem kernel_post (w : ℝ) (f : Profile H) :
    (l.post φ).kernel w f = l.kernel w (f.pull φ) := by
  simp only [kernel, hl.slotK_post ht φ hφ]

theorem regular_post (f : Profile H) :
    (l.post φ).Regular f ↔ l.Regular (f.pull φ) := by
  simp only [Regular, hl.slotK_post ht φ hφ]

theorem qdeg_post (B : Box L) (w : ℝ) (f : Profile H) :
    (l.post φ).qdeg B w f = l.qdeg B w (f.pull φ) := by
  simp only [qdeg, hl.slotK_post ht φ hφ]

theorem mask_post (B : Box L) (w : ℝ) {s : Set (TimeGroup H)} (hs : MeasurableSet s) :
    (l.post φ).mask B w s = l.mask B w (TimeGroup.map φ ⁻¹' s) := by
  have h : MeasurableSet (TimeGroup.map φ ⁻¹' s) := (TimeGroup.map φ).continuous.measurable hs
  rw [mask, mask, dite_eq_left hs, dite_eq_left h,
    hl.slotK_post ht φ hφ]
  rfl

end Tape.Label.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections
