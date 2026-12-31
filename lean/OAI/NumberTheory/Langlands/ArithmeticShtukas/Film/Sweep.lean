module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
import OAI.CategoryTheory.Langlands.GenRedGap

/-! Bounds on cuts. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N}


namespace Film

variable (f : Film p S F) (z : K p)

lemma cut_top (t) : f.cut z t (⊤ : S.pred X) = ⊤ := by
  unfold cut Still.cut Still.genCut
  rw [(f.view z).app_top,genRed_top]

lemma gap_cut {t} (ht : 0 ≤ t) (x y : S.pred X) :
    gap (f.cut z t x) (f.cut z t y) ≤ t * gap x y := by
  apply ((genRedMono _ _).gap_le (f.view z x) (f.view z y)).trans
  erw [genRedMono_scale,max_eq_left ht,(f.view z).gap_app]

lemma cut_mono (t) : Monotone (f.cut z t (X := X)) :=
  (genRedMono _ _).monotone.comp (f.view z).mono

end Film
end OAI.NumberTheory.Langlands.ArithmeticShtukas
