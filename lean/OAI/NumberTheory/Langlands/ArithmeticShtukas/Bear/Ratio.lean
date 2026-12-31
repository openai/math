module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Gap test passes to ratios within an anticomplex. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter
open scoped Ac Topology

variable {C : Ac} [Abel C] {n : ℕ}

theorem ratio {X : Vtx n → C} {e : ∀ s t, Edge s t → Mor (X s) (X t)}
    {K : ∀ s, Sb (X s)} {k}
    (full : LayerTest X e (fun _ => ⊤) (fun _ => ⊥) k)
    (inside : LayerTest X e K (fun _ => ⊥) (k+1))
    (dd : diff X e k ≫ₐ diff X e (k+1) = 0) :
    LayerTest X e (fun _ => ⊤) K k := by
  simp only [LayerTest,demand,layerCut,Sb.prodPi_top,top_inf_eq,supply,Sb.prodPi_bot,
    Mor.pull_bot,bot_sup_eq] at *
  have h : (diff X e k).pull (layerCut X K (k+1)) ≤
      layerCut X K k ⊔ (diff X e k).ker := by
    rw [← Mor.pull_push, ← Mor.push_le_iff, Mor.push_pull]
    exact (inf_le_inf_left _ (Mor.range_le_ker_iff.mpr dd)).trans inside
  refine (h.trans <| sup_le_sup le_rfl full).trans ?_
  cases k <;> simp only [layerCut,sup_bot_eq,le_rfl]

theorem quotient_gap
    {X Y : Vtx n → C} {e : ∀ s t, Edge s t → Mor (X s) (X t)}
    {f : ∀ s t, Edge s t → Mor (Y s) (Y t)} {K : ∀ s, Sb (X s)} {k}
    (test : LayerTest X e (fun _ => ⊤) K k)
    (p : ∀ s, Mor (X s) (Y s)) (onto : ∀ s, (p s).Epic)
    (ker : ∀ s, (p s).ker = K s)
    (comm : ∀ s t g, e s t g ≫ₐ p t = p s ≫ₐ f s t g) :
    LayerTest Y f (fun _ => ⊤) (fun _ => ⊥) k := by
  refine (LayerTest.square_on (fun _ => True) (fun s _ => Sq.epi _ (onto s)) ?_ ?_ ?_
    k (by simp)).mp test
  · intro s t _ _ g x y r
    rw [Sq.epi_has] at r ⊢
    rw [← Mor.seq_apply, comm, Mor.seq_apply, r]
  · intro s _
    rw [Sq.epi_pull, Mor.pull_top]
  · intro s _
    rw [Sq.epi_pull, Mor.pull_bot, ker]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
