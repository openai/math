module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Selector

/-!
Constant intertwining.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Studio.Fabric.Op Scale

variable {I : ℕ → Type}

def MUL.coefSteady {B : Type} [Ring B] (coef : Aqp I →+* B) : ℝ →+* B :=
  coef.comp (Aqp.const I)

namespace CX.Roll

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}
  {J L : Type} [Fintype J] [Fintype L]

def Braid (M : Roll F J) (N : Roll F L) (can : Admit I K)
    (C : Matrix J L (F.Op F ∅ 0)) : Prop :=
  ∀ x y E r, can x y E r →
    mcompPay (M.move x y E r) (mcut C (Set.empty_subset _)) (zero_add r).le =
    mcompPay (mcut C (Set.empty_subset _)) (N.move x y E r) (add_zero r).le

lemma Braid.moveAt {M : Roll F J} {N : Roll F L} {can} {C}
    (b : Braid M N can C) {x y E r} (ok : can x y E r)
    {D} (h : F.Covers {seam x y E} D) :
    mcompPay (M.moveAt x y E r h) (mcut C (Set.empty_subset _)) (zero_add r).le =
    mcompPay (mcut C (Set.empty_subset _)) (N.moveAt x y E r h) (add_zero r).le := by
  have t := congrArg (mrestrict · h) (b x y E r ok)
  unfold mcompPay mcut at t
  simp only [mrestrict_mpay, mrestrict_mcomp _ _ h h, mrestrict_mrestrict] at t
  exact t

end CX.Roll

end OAI.NumberTheory.Langlands.BlochKato.TP
