module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-!
# Postcompose a tape label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open MeasureTheory.Langlands

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r} {G H J : Type}

def post (l : t.Label G) (f : G → H) : t.Label H where
  cell B w s := l.cell B w (f ⁻¹' s)

@[simp] theorem cell_post (l : t.Label G) (f : G → H) (B w s) :
    (l.post f).cell B w s = l.cell B w (f ⁻¹' s) := rfl

theorem test_post (l : t.Label G) (f : G → H) (B C w s) :
    (l.post f).test B C w s = l.test B C w (f ⁻¹' s) := rfl

theorem post_post (l : t.Label G) (f : G → H) (g : H → J) :
    (l.post f).post g = l.post (g ∘ f) := rfl

theorem post_id (l : t.Label G) : l.post id = l := rfl

variable [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [MeasurableSpace H] [TopologicalSpace H]
  [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]

theorem Valid.post' {l : t.Label G} (hl : l.Valid) {f : G → H}
    (hf : MeasureTheory.MeasurePreserving f (haarProb G) (haarProb H)) :
    (l.post f).Valid where
  inter B w _ _ hs ht := hl.inter B w (hf.measurable hs) (hf.measurable ht)
  rank B w s hs := by
    rw [cell_post, hl.rank B w (hf.measurable hs)]
    rw [hf.measureReal_preimage hs.nullMeasurableSet]
  res w _ h hs := hl.res w h (hf.measurable hs)
  rad B _ _ _ hp hw hs := hl.rad B hp hw (hf.measurable hs)

theorem Valid.post {l : t.Label G} (hl : l.Valid) (f : G →ₜ* H) (hf : Function.Surjective f) :
    (l.post f).Valid :=
  hl.post' (haarProb_preserving f hf)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
