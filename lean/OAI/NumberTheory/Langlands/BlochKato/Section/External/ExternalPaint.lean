module

public import OAI.NumberTheory.Langlands.BlochKato.Section.ExternalFrame
public import OAI.NumberTheory.Langlands.BlochKato.Section.FramePaint
public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene

/-!
# Painting external directions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section
namespace External

open ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D} [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E] [CutOK E]
variable (X : External F E) (h : X.Exact)

variable {ι : Type} [Fintype ι] (A : CellFrame E ι) (H : Standard E)

lemma map_frame_score (f : ι → ℝ) :
    (X.rankHom h).mapScore (A.score f) = (X.framer A H).generic.score f := by
  rfl

variable [Fam.BasicAPI] [F.Sound]

omit [CutOK E] in
include h in
lemma standard (hl : F.Localized) : Standard E where
  bot := by rw [← h]; simp
  top := by rw [← h]; simp [F.basic.rk_top]
  focused x := by
    obtain ⟨s,hs,hx⟩ := hl (X.inc x)
    exact ⟨s,hs,fun g hg => X.injective ((X.inc_smul ..).trans (hx g hg))⟩

variable {d : D}

lemma paint_score (hd : 0 ≤ d) (f : ι → ℝ) {M} (hm : (X.framer A H).Splits M) :
    M.paint d ((X.rankHom h).mapScore (A.score f)) =
      (X.framer A H).mix (fun i => twist (f i • d) M) :=
  (X.framer A H).paint_score hm hd f

lemma paint_free (hd : 0 ≤ d) (f : ι → ℝ) :
    F.free.paint d ((X.rankHom h).mapScore (A.score f)) =
      (X.framer A H).panel (fun i => f i • d) :=
  (X.framer A H).paint_free hd f

end External
end Section
end OAI.NumberTheory.Langlands.BlochKato
