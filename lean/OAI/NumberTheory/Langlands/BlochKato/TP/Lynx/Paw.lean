module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Lynx.Coat
public import OAI.NumberTheory.Langlands.BlochKato.Price.PairMap
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# A pair of sites coupled to a measured arithmetic tensor category
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx

open Price
open scoped Ac

variable {X : Type} {s : Set X}

/-- Input at y, output at x. Activation certificates inside larger pricing rooms. -/
structure Paw (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [QLinear C]
    (w : ℝ) (D : Room k s) (x y : s) where
  B : TFun C.op (D.toPre.venue y)
  A : TFun C (D.toPre.venue x)
  m : PairMap D.toPre y x B A
  price {S T} (f : Mor S T) : D.h (m.val f) = ((len C).rk f : ℝ) ^ w
  smul {S T} (a : ℚ) (f : Mor S T) : m.val (a • f) = ofQ a • m.val f

abbrev Marked (C : Ac.{0}) [Tensor C] [Abel C] [Measured C] [QLinear C]
    (w : ℝ) (D : Room k (Set.univ : Set X)) (x y : X) :=
  Paw C w D ⟨x, trivial⟩ ⟨y, trivial⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
