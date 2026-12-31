module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowShadow

/-!
# Compatibility properties of window translation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) {a b c d : ℝ}

/-! ### Compatibility with sliding -/

section

variable {a' b' c' d' t : ℝ}

theorem translateIso_slide (h : width a b = width c d) (e : b + t = d)
    (h' : width a' b' = width c' d') (e' : b' + t = d')
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (X : R.C) :
    (v.shift t).map (v.slide a b a' b' X) ≫ₐ (v.translateIso h' e' X).hom =
      (v.translateIso h e X).hom ≫ₐ v.slide c d c' d' X := by
  have hd : d ≤ d' := e ▸ e' ▸ add_le_add_left hb _
  apply ((v.shift_exact t).map_epic (v.proj_epic a b X)).cancel.mp
  rw [raₐ% (v.proj_translateIso h e X), v.proj_slide hc hd,
    ← Mor.seq_assoc, ← AF.map_seq, v.proj_slide ha hb, AF.map_seq, Mor.seq_assoc,
    v.proj_translateIso, raₐ% (v.shift_trans e e' hb X)]

theorem translate_slide_push (h : width a b = width c d) (e : b + t = d)
    (h' : width a' b' = width c' d') (e' : b' + t = d')
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    {X : R.C} (W : Sb (v.reduce a b X)) :
    v.translate h' X ((v.slide a b a' b' X).push W) =
      (v.slide c d c' d' X).push (v.translate h X W) :=
  v.translate_push_of_comm h e h' e' (v.translateIso_slide h e h' e' ha hb hc X) W

theorem translate_slide_pull (h : width a b = width c d) (e : b + t = d)
    (h' : width a' b' = width c' d') (e' : b' + t = d')
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    {X : R.C} (W : Sb (v.reduce a' b' X)) :
    v.translate h X ((v.slide a b a' b' X).pull W) =
      (v.slide c d c' d' X).pull (v.translate h' X W) :=
  v.translate_pull_of_push h h' (v.translate_slide_push h e h' e' ha hb hc) W

end

/-! ### Specialization on windows -/

variable {v}

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.translate_sp (s : Specialization v) [s.Good]
    (h : width a b = width c d) (A : R.Bundle) (X : A.Cut) :
    v.translate h A.obj (s.sp a b A X) = s.sp c d A X := by
  rw [← s.reduce_shadow_strip h.le, v.translate_sub, s.reduce_shadow_strip le_rfl]

/-! ### Evaluated lengths -/

namespace Eval

variable (p : v.Eval) {X : R.C}

theorem len_translate (h : width a b = width c d) (U : Sb (v.reduce a b X)) :
    p.len (v.translate h X U).obj = p.len U.obj := by
  let L := v.lineBundle (d - b)
  have e : L.rank = 1 := R.rank_unit
  have f : IsoA (v.translate h X U).obj (L.obj ⊗ₒ U.obj) :=
    (v.translateObjIso h (add_sub_cancel b d) U).trans (tBraid _ _)
  rw [← p.eLength_toReal, p.eLength.iso f, p.eLength_toReal,
    p.len_tensor L ((v.isLocal_reduce a b X).of_monic U.incl_monic), e, one_mul]

theorem gap_translate (h : width a b = width c d) (U W : Sb (v.reduce a b X)) :
    p.gap (v.translate h X U) (v.translate h X W) = p.gap U W := by
  rw [gap, gap, ← map_inf, len_translate, len_translate]

theorem dx_translate (h : width a b = width c d) (U W : Sb (v.reduce a b X)) :
    p.dx (v.translate h X U) (v.translate h X W) = p.dx U W := by
  rw [dx, dx, gap_translate, gap_translate]

end Eval

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
