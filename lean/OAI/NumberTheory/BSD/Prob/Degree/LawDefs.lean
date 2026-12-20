module

public import OAI.NumberTheory.BSD.Prob.Degree.Basic
public import OAI.NumberTheory.BSD.Prob.Law.Defs

/-!
# Slope law (definitions)

Use a `Law` reproducing all calls, if any. Exists and is unique when
the degree is `Closed` and the interval has regular endpoints.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR

variable {L : Type*} [RankLat L] (D : Degree L)

def lawBetween (a b : L) : Law :=
  Classical.epsilon fun m : Law => m.call = D.callBetween a b

def lawOn (b : L) : Law := D.lawBetween ⊥ b

def law : Law := D.lawOn ⊤

@[simp] lemma lawBetween_bot (b : L) : D.lawBetween ⊥ b = D.lawOn b := rfl
@[simp] lemma lawOn_top : D.lawOn ⊤ = D.law := rfl

lemma lawBetween_congr {M : Type*} [RankLat M] {E : Degree M}
    {a b : L} {v w : M} (h : D.callBetween a b = E.callBetween v w) :
    D.lawBetween a b = E.lawBetween v w := by rw [lawBetween, lawBetween, h]

lemma lawOn_congr {M : Type*} [RankLat M] {E : Degree M}
    {b : L} {w : M} (h : D.callOn b = E.callOn w) :
    D.lawOn b = E.lawOn w :=
  D.lawBetween_congr h

lemma law_congr {M : Type*} [RankLat M] {E : Degree M}
    (h : D.call = E.call) : D.law = E.law :=
  D.lawOn_congr h

end OAI.NumberTheory.BSD.Degree
