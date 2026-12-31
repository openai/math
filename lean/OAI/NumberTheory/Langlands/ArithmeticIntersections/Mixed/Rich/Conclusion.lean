module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Shadow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Fresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Splitting
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# Countable richness target
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith

structure Conclusion (B : Base) [B.Valid] : Prop where
  /-- Return assertion: any full trimmed strong target (in particular,
  diagonal into a trimmed ultrapower). -/
  casts {S : Arith} [Full S] [Trimmed S] {f : Map B.R S} : f.Strong → Casts f
  splitting : B.R.Splitting
  /-- Includes multiplicative radices: see `Spare.link`. -/
  spare : ∃ v, Spare B v

def Conclusions : Prop :=
  (∀ (B : Base) [B.Valid], Conclusion B) ∧
  (∀ (B : Base) [B.Valid] (c : {x : ℝ // 0 < x}), (B.scale c).Valid)

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
