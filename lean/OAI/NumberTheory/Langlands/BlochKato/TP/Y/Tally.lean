module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Booth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Output
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Coin
import Mathlib.Tactic.LinearCombination

/-!
# Booth lengths from the marked wall formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Slot
open scoped ENNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {ι Δ : Type} [Fintype ι] [Nonempty ι] {b : Booth E X ι}

theorem drop_eq {W L : Submodule E.R X} (fin : E.length W ≠ ⊤) (le : L ≤ W) :
    E.drop W L = E.coin W - E.coin L := by
  rw [E.drop_eq fin le, E.length_submodule,E.length_submodule]
  rfl

/-- Count at wall depth s, with N branches and `N * hz = 1` (`hz` is
spare height). At the endpoint `s = w` (spare width), uses only the
single-branch costs. -/
theorem tally (ok : b.OK) {wall : Δ → ℝ → AddSubgroup X} {r : Rim}
    {v V s w : ℝ} {ad : ℝ → Prop}
    (h : Marked E.dime b.W.toAddSubgroup b.L.toAddSubgroup wall r v ad)
    {η : ι → Δ} (inj : Function.Injective η)
    (wide : r.z = w) (wt : (Fintype.card ι : ℝ) * r.hz = 1)
    (cost : r.f * v = V)
    (ker : ∀ i, (b.K i).toAddSubgroup = b.L.toAddSubgroup ⊔ wall (η i) s)
    (hs : 0 ≤ s) (single : ad s) (all : s < w → ad (Fintype.card ι * s)) :
    b.Count V w s := by
  have le : b.L ≤ ⨅ i, b.K i := le_iInf ok.le
  have l := le.trans ok.meet_le

  have whole : E.drop b.W b.L = V*w := by
    rw [drop_eq ok.fin l, h.full, Rim.full, cost, wide]
  have some (i) : E.drop b.W (b.K i) = V*(s*r.hz) := by
    have tmp := h.joint (fun _ : Unit => η i) (fun _ => s)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hs) (by simpa using single)
    simp [← ker,Rim.basic,cost] at tmp
    rw [drop_eq ok.fin (ok.incl _)]
    exact tmp
  refine ⟨ok,?_,?_⟩
  · rw [whole]
    simp_rw [some, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply le_of_eq
    linear_combination V*s * wt
  · intro lt
    have tmp := h.joint η (fun _ => s) inj (fun _ => hs) (by simpa using all lt)
    simp [← ker,Rim.basic,cost] at tmp
    have right : E.drop b.W (⨅ i, b.K i) = V*s := by
      rw [drop_eq ok.fin ok.meet_le]
      unfold Point.coin
      have eq : (⨅ i, b.K i).toAddSubgroup = ⨅ i, (b.K i).toAddSubgroup := by
        ext
        simp
      rw [eq,tmp]
      linear_combination V*s * wt
    rw [E.drop_chain ok.fin ok.meet_le le, whole,right,mul_sub]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
