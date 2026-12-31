module

import OAI.NumberTheory.Langlands.LMS.Basic
public import OAI.NumberTheory.Langlands.LMS.Embedding
public import OAI.NumberTheory.Langlands.LMSPull

/-!
# Sign reservoirs in LMS
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S T : LMS C} {A B : Row C} {J : Type}

def SignStock (S : LMS C) (x : J → S A) : Prop :=
  (∀ i, shift 0 (-1) ≤ x i) ∧ (∀ i, x i ≤ shift 0 1) ∧
    (∀ i, dist (x i) 0 ^ 2 = 1) ∧ (∀ i j, i ≠ j → dist (x i) (x j) ^ 2 = 2)

lemma signStock_emb (e : S.Embedding T) (x : J → S A) :
    SignStock T (fun i => e (x i)) ↔ SignStock S x := by
  simp only [SignStock]
  conv_lhs =>
    simp only [← e.map_zero A, ← e.map_shift, e.map_le_map, e.dist_map]

lemma signStock_act (e : A.Iso B) (x : J → S A) :
    SignStock S (fun i => S.act e (x i)) ↔ SignStock S x := by
  simp only [SignStock]
  conv_lhs =>
    simp only [← S.act_zero e, ← S.act_shift, S.act_le_act, S.dist_act]

def Vault (S : LMS C) (J : Type) : Prop :=
  ∃ x : J → S 1, SignStock S x

lemma Vault.cast (h : Vault S J) (e : (1 : Row C).Iso A) :
    ∃ x : J → S A, SignStock S x := by
  obtain ⟨x,h⟩ := h
  exact ⟨_, (signStock_act e x).2 h⟩

lemma Vault.map (h : Vault S J) (e : S.Embedding T) : Vault T J := by
  obtain ⟨x,h⟩ := h
  exact ⟨_, (signStock_emb e x).2 h⟩

lemma Vault.of_pull {U : LMS D} {F : RowFun C D} (h : Vault (U.pull F) J) :
    Vault U J := by
  obtain ⟨x,h⟩ := h
  exact ⟨_, (signStock_act F.unitIso.symm x).2 h⟩
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
