module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen.GenMeasure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSize

/-!
# A generic foundation for a wide limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


open Cardinal

structure Found (U : UFrame I) (R : I → Arith) where
  gen : Gen
  complete : LengthComplete gen.G
  q : TFun (GSeq U R) gen.G
  exact : q.toAF.Exact
  rank (P : GSeq U R) :
    Tendsto (fun i => (R i).rank (P.1 i)) U.f (𝓝 (gen.rank (q P)))
  eso : q.toAF.EssSurj
  cuts (P : GSeq U R) : Function.Surjective (fun X => q.sub (U.seqCut P X))
  size (κ) : ℵ₀ ≤ κ → (∀ i, (R i).SizeLE κ) → gen.G.SizeLE (κ ^ #I)

attribute [instance] Found.complete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
