module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.BLine.Harm

/-! # Comparison between dynamic and static cuts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime] {X : N}

namespace Film

open BLine

variable (f : Film p S F)

/-- Meet length with a static generic cut, in width d. -/
def ink (x : S.pred X) (y : Sb (gen C (F X))) (z : K p) (d : ℝ) :=
  rk (f.cut z d x ⊓ genRed d y)

structure Warm : Prop where
  cont {X : N} (x : S.pred X) (d : ℝ) :
    ContinuousOn (fun z => f.cut z d x) {z | Good z}
  wpsh {X : N} (x : S.pred X) (y : Sb (gen C (F X)))
      {U : Set (BLine (K p))} (ho : IsOpen U) (hu : U ⊆ punct p)
      {d : K p → ℝ} (hd : HarmOn U d) (hn : ∀ z, pt z ∈ U → 0 ≤ d z) :
    WPSHOn U (fun z => -f.ink x y z (d z))
  sustain {X : N} (x : S.pred X) (y : Sb (gen C (F X))) (h : f.Jump x)
      (b : ℝ) (ha : ∀ A : ℝ, ∃ z, Good z ∧ A < v z ∧ b ≤ rk (f.genCut z x ⊓ y)) :
    ∀ z, Good z → b ≤ rk (f.genCut z x ⊓ y)

end Film
end OAI.NumberTheory.Langlands.ArithmeticShtukas
