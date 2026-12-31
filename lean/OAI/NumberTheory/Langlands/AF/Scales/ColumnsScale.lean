module

public import OAI.NumberTheory.Langlands.AF.Columns
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Column lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

open bipro

variable {C D E : Ac} (F : AF C D) {I J : Type*} [Finite I] [Finite J]

variable [Abel C] [Measured C] [Abel D] [Measured D]
  {F} {r : ℝ} {X : C} {X' : D}

namespace Scales

theorem framed_sb_mul (h : F.Scales r) (a : IsoA (F X) X') (p : Sb X) :
    (len D).sb (F.subVia a p) = r * (len C).sb p :=
  ((len D).sb_push_monic a.hom_monic _).trans (h.sb_mul p)

theorem colVia_mul (h : F.Scales r) (a : IsoA (F X) X') (p : Sb (copies I X)) :
    (len D).sb (F.colVia a p) = r * (len C).sb p :=
  h.framed_sb_mul _ _

theorem columns_mul (h : F.Scales r) (p : Sb (copies I X)) :
    (len D).sb (F.columns p) = r * (len C).sb p :=
  h.framed_sb_mul _ _

end Scales
end OAI.NumberTheory.Langlands.AF
