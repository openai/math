module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Valid
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Anchor slope laws for emitter tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

namespace ETape.Valid
variable (h : t.Valid) {B : Box L} {w : ℝ}

def coda (hw : B.mass < w) : R.Bundle :=
  ⟨(t.ev B w).range.quot, _, .refl _, (h.ev_sat hw).bundle⟩

def codaProj (hw : B.mass < w) : Mor (t.T w).obj (h.coda hw).obj :=
  (t.ev B w).range.proj

lemma coda_short (hw : B.mass < w) :
    ShortExactA (t.ev B w) (h.codaProj hw) :=
  ⟨(h.ev_sat hw).monic, (t.ev B w).exact_range, (t.ev B w).range.proj_epic⟩

end ETape.Valid

namespace Blend

/-- Pair of broad slope functions. -/
structure Program (L : ℝ) where
  price : ℝ
  slot (B : Box L) (w : ℝ) (hw : B.mass < w) : ℝ → EReal
  coda (B : Box L) (w : ℝ) (hw : B.mass < w) : ℝ → EReal

structure Anchor (a : Program L) (t : ETape P L) : Prop where
  valid : t.Valid
  one : t.mult = 1
  cheap : t.Cheap a.price
  slot {B : Box L} {w} (hw : B.mass < w) (x : ℝ) :
    (t.S B w).tiltSup [] x = a.slot B w hw x
  coda {B : Box L} {w} (hw : B.mass < w) (x : ℝ) :
    (valid.coda hw).tiltSup [] x = a.coda B w hw x


lemma exists_anchor (h : t.Valid) (h1 : t.mult = 1) : ∃ a, Anchor a t := by
  obtain ⟨c,hc⟩ := h.price
  exact ⟨⟨c, fun B w _ => (t.S B w).tiltSup [], fun _ _ hw => (h.coda hw).tiltSup []⟩,
    h, h1, hc, fun _ _ => rfl, fun _ _ => rfl⟩

structure Smooth {I : Type} (U : UFrame I)
    {R : I → Arith} {P : ∀ i, PrimePlaces (R i)}
    (t : ∀ i, ETape (P i) L) : Prop where
  valid (i) : (t i).Valid
  one (i) : (t i).mult = 1
  price : ∃ c, ∀ i, (t i).Cheap c
  slot (B w) : Arith.UI U (fun i => (t i).S B w)
  coda {B : Box L} {w} (hw : B.mass < w) :
    Arith.UI U (fun i => (valid i).coda hw)

end Blend

end OAI.NumberTheory.Langlands.ArithmeticIntersections
