module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Printable
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree

/-! Rational equal-share system generating at a place. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections FundamentalCurve.Toric Arith

variable {R : Arith} {ι κ : Type}

structure Rosette (v : R.Place) (A : R.Bundle) (x : ι → A.Cut) : Prop where
  alive : Alive A
  rational i : A.Rational (x i)
  rank i : rk (x i) = A.rank / Nat.card ι
  covers : Covers ⊤ x
  window a b : Covers ⊤ (fun i => v.canSpec.sp a b A (x i))

namespace Rosette
variable {v : R.Place} {A B : R.Bundle} {x : ι → A.Cut} {y : κ → B.Cut}

lemma equiv (h : Rosette v A x) (e : κ ≃ ι) :
    Rosette v A (fun j => x (e j)) where
  alive := h.alive
  rational _ := h.rational _
  rank _ := by rw [h.rank,Nat.card_congr e]
  covers _ k := h.covers _ (e.surjective.forall.mpr k)
  window a b _ k := h.window a b _ (e.surjective.forall.mpr k)

variable [v.canSpec.Good]


lemma mirror {e : IsoA A.gen B.gen}
    (h : Rosette v A x) (m : v.Mirror A B e) (n : B.Neutral) :
    Rosette v B (fun i => e.hom.push (x i)) := by
  have d : A.rank = B.rank := R.rank_iso e
  refine ⟨⟨n,d ▸ h.alive.pos⟩, fun i => ?_, fun i => ?_, fun z k => ?_, fun a b z k => ?_⟩
  · obtain ⟨_,_,u⟩ := m.hom
    exact u.rational_push (h.rational i)
  · rw [←d, ←h.rank i]
    exact (len _).sb_push_monic e.hom_monic _
  · rw [←e.hom_epic.range, ←Mor.push_top, Mor.push_le_iff]
    exact h.covers _ fun i => Mor.push_le_iff.mp (k i)
  · rw [←(m.printIso a b).hom_epic.range, ←Mor.push_top, Mor.push_le_iff]
    exact h.window _ _ _ fun i => Mor.push_le_iff.mp (by rw [v.canSpec.mirror_sp]; exact k i)

variable [NeutralTensor R]

lemma unit [Unique ι] : Rosette v R.unit (fun _ : ι => ⊤) where
  alive := ⟨NeutralTensor.unit, (show R.unit.rank = 1 from R.rank_unit).symm ▸ one_pos⟩
  rational _ := R.unit.rational_top
  rank _ := by rw [Sb.rk_top,Nat.card_unique,Nat.cast_one,div_one]; rfl
  covers _ h := h default
  window a b _ h := (v.canSpec.sp_top ..).symm.le.trans (h default)

lemma tensor [Finite ι] [Finite κ] (h : Rosette v A x) (k : Rosette v B y) :
    Rosette v (A.tensor B) (fun i : ι × κ => (x i.1).tensor (y i.2)) := by
  have e : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  refine ⟨⟨h.alive.neutral.tensor k.alive.neutral, ?_⟩,
    fun i => (h.rational _).tensor (k.rational _), fun i => ?_,
    h.covers.tensor k.covers, fun a b => ?_⟩
  · rw [e]
    exact mul_pos h.alive.pos k.alive.pos
  · rw [Sb.rk_tensor,h.rank,k.rank,e,Nat.card_prod,Nat.cast_mul,div_mul_div_comm]
  · exact sp_cover _ _ _ _ _ (h.window a b) (k.window a b)

lemma columns {d : ℕ} (E : Fin d → R.Bundle) (U : ∀ j, ι → (E j).Cut)
    [Finite ι] (h : ∀ j, Rosette v (E j) (U j)) :
    Rosette v (colB E) (fun k : Fin d → ι => colBox fun j => U j (k j)) := by
  induction d with
  | zero => exact unit
  | succ d ih =>
    exact ((h 0).tensor (ih (Fin.tail E) (Fin.tail U) (fun j => h j.succ))).equiv
      (Fin.consEquiv (fun _ : Fin (d+1) => ι)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Rosette
