module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic


set_option autoImplicit false
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
open Abelian

structure Over (H : Type) [Field H] [NumberField H]
    (F : Points ℚ) (v h : ℝ) : Prop where
  av : (F.over H).IsAV
  stable : Function.Bijective
    (F.map (f := algebraMap ℚ ℚ) (g := algebraMap ℚ H) (algebraMap ℚ H) (by rfl))
  rank : (F.over H).rank = 1
  sha (C) : Nat.card (Sha (F.over H) C) = 16
  period (X : Arithmetic (F.over H)) : X.Y.period = v ^ 5 / 121
  regulator (X : Arithmetic (F.over H)) : X.Z.regulator = 5 * h
  tors : torsionOrder (F.over H).rational = 1
  dual_tors (X : Arithmetic (F.over H)) : torsionOrder X.dual.D = 1
  tamagawa (X : Arithmetic (F.over H)) (w) : X.Y.tamagawa w = 1
  leading (D) : IsEuler (F.over H) D → D.HasLeading 1 (80 * (v : ℂ)^5 * h / 121)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
