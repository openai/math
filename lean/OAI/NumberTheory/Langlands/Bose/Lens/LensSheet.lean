module

public import OAI.NumberTheory.Langlands.Bose.Lens
public import OAI.NumberTheory.Langlands.Bose.MaskSheet

/-! # Sheets through lens composition -/

public section
namespace OAI.NumberTheory.Langlands.Bose.Lens

variable {A : Type} [CommRing A]

@[simp] theorem sheet_nil (b : ℝ) (y : A) : nil.sheet b y = 1 := rfl
@[simp] theorem sheet_cons (m : Mask Space) (l : Lens Space) (b : ℝ) (y : A) :
    (l.cons m).sheet b y = m.sheet b y * l.sheet b y := rfl
@[simp] theorem sheet_append (l k : Lens Space) (b : ℝ) (y : A) :
    (l.append k).sheet b y = l.sheet b y * k.sheet b y := by
  simp only [sheet, append, List.map_append, List.prod_append]

end OAI.NumberTheory.Langlands.Bose.Lens
