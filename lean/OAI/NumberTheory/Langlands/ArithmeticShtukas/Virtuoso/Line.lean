module

public import OAI.NumberTheory.Langlands.Low.Dock
public import OAI.NumberTheory.Langlands.Wires.Size

/-!
# Coefficient ranges for passive inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {A : Cloud} {F : TFun A.N (FB C)}
variable [Subsingleton (Eval C)] [A.Central] [Wires.ExtensionKit.{0,0}]
  (L : Low.Dock A F)
variable {t : ℝ} {X Y : A.N}

include L

theorem coeff_range (ht : 0 < t) (g : Mor X Y) :
    (A.W.coeff (A.W.wire.map g) t).range =
      L.cut ht ((win t).map (F.map g)).range := by
  have h : L.cut ht (X := X) ⊤ = ⊤ := (L.link ht).e.app_top
  rw [A.W.coeff_wire, ← Mor.push_top, ← h, ← L.cut_push]
  rw [Mor.push_top]

theorem crk_passive (ht : 0 < t) (g : Mor X Y) :
    A.W.crk t (A.W.wire.map g) = (len C).rk ((win t).map (F.map g)) := by
  rw [Wires.crk, Length.rk, coeff_range L ht, L.len_cut]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Virtuoso
