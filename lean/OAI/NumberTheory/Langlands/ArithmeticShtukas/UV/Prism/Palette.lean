module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Paint comparisons as prisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open Cuisine.Tide
open scoped Ac

variable {C D H : Ac} [Abel C] [Abel D] [Abel H]
  [Measured C] [Measured D] [Measured H]
variable {L : AF C H} {R : AF D H} {c : ℝ} {X : C} {Y : D}

def Prism.paints (s : IsoA (L X) (R Y))
    (l : L.Scales c) (hc : 0 < c) (r : R.Scales 1) :
    Prism X Y :=
  have e : Paints L R s ⊤ ⊤ := by
    unfold Paints
    rw [L.sub_top, R.sub_top, s.hom.push_top]
    exact s.hom_isIso.epic.range
  { sees := Paints L R s
    factor := c
    pos := hc
    top := e
    inf := by
      intro _ _ _ _ x y
      unfold Paints
      rw [l.exact.sub_inf, s.hom_isIso.monic.push_inf, r.exact.sub_inf, x, y]
    order := by
      intro _ _ _ _ x y
      rw [← (l.faithful hc).sub_le_sub, ← s.hom_isIso.monic.push_le_push, x, y,
        (r.faithful one_pos).sub_le_sub]
    col := by
      have col (a : Sb X) (b : Sb Y) (h : Paints L R s a b) :
          c * (len C).sb a = (len D).sb b := by
        rw [← r.sb_eq, ← l.sb_mul, ← h, Length.sb_push_monic _ s.hom_isIso.monic]
      intro a b h
      apply add_left_cancel (a := c * (len C).sb a)
      rw [← mul_add, col a b h, Length.sb_add_quot, Length.sb_add_quot]
      simpa only [Length.sb_top] using col _ _ e }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
