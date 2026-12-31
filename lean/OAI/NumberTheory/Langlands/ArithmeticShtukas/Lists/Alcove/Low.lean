module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fold.Reach
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Chart
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Balance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Alcove
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Low legs through the alcoves
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Alcove

open LatticeModifications

variable {n : ℕ} {Emb : Type} {d : Lists n Emb} {f : Fold d.Leg}

lemma reach (h : d.Alcove f) :
    Fold.Reach (fun _ ↦ false) f (d.highFold 0) := by
  apply Fold.Reach.symm
  exact fold_induction (fun g ↦ Fold.Reach (fun _ ↦ false) (d.highFold 0) g)
    (.refl _ _) (fun _ _ _ _ hr ih ↦ ih.trans (.rotate hr))
    (fun _ _ _ _ hw ih ↦ ih.trans (.wall hw)) h

lemma lowOk (h : d.Alcove f) : d.LowOk f := by
  refine ⟨h.low, ?_⟩
  rw [← d.order_filter_low]
  let P := fun i ↦ !(d.hi i)
  let R := fun i j ↦ d.absPos i < d.absPos j
  have : Std.Irrefl R := ⟨fun _ ↦ lt_irrefl _⟩
  have : Std.Antisymm R := ⟨fun _ _ a b ↦ (lt_asymm a b).elim⟩
  have hz {x} (hx : x ∈ f.order.filter P) : f.turn x = 0 := by
    cases x with
    | inl i => exact h.low i
    | inr i =>
      have hn := (List.mem_filter.mp hx).2
      simp [P] at hn
  have hf : (f.order.filter P).Pairwise R := by
    apply (h.tied.filter _).imp_of_mem
    exact fun hx hy hh ↦ hh ((hz hx).trans (hz hy).symm)
  apply hf.eq_of_mem_iff (d.pairwise_absPos.filter P)
  intro i
  simp only [List.mem_filter, f.mem, d.mem_order]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Alcove
