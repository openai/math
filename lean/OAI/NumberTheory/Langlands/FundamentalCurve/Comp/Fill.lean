module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowMixed

/-! Generating a window by a finite family of cuts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {ι κ : Type*}

def Covers {α : Type*} [Preorder α] (x : α) (f : ι → α) :=
  ∀ z, (∀ i, f i ≤ z) → x ≤ z

section
variable {α β : Type*} [SemilatticeSup α] [OrderBot α] [SemilatticeSup β] [OrderBot β]
  {x : α} {f : ι → α}

lemma covers_top [OrderTop α] [Fintype ι] :
    Covers ⊤ f ↔ Finset.univ.sup f = ⊤ :=
  ⟨fun h => top_unique (h _ fun i => Finset.le_sup (Finset.mem_univ i)),
   fun e _ k => e ▸ Finset.sup_le (fun i _ => k i)⟩

lemma Covers.map [Finite ι] (h : Covers x f)
    (g : α → β) (b : g ⊥ = ⊥) (e : ∀ x y, g (x ⊔ y) = g x ⊔ g y) :
    Covers (g x) (fun i => g (f i)) := by
  classical
  let := Fintype.ofFinite ι
  have m : Monotone g := fun _ _ l => sup_eq_right.mp ((e ..).symm.trans (by rw [sup_eq_right.mpr l]))
  have l : x ≤ Finset.univ.sup f := h _ fun i => Finset.le_sup (Finset.mem_univ i)
  intro z k
  refine (m l).trans ?_

  clear l
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => rw [Finset.sup_empty,b]; exact bot_le
  | @insert i s _ ih => rw [Finset.sup_insert,e]; exact sup_le (k i) ih
end

variable [Finite ι] [Finite κ]

lemma Covers.tensor {C : Ac} [Abel C] [Tensor C] [TensorRightExact C] {X Y : C}
    {U : ι → Sb X} {V : κ → Sb Y}
    (h : Covers ⊤ U) (k : Covers ⊤ V) :
    Covers ⊤ (fun i : ι × κ => (U i.1).tensor (V i.2)) := by
  rw [← Sb.top_tensor_top]
  exact fun _ q => k.map (Sb.tensor ⊤) (Sb.tensor_bot ..) (Sb.tensor_sup _) _ fun j =>
    h.map (·.tensor (V j)) (Sb.bot_tensor ..) (fun _ _ => Sb.sup_tensor ..) _ fun i => q (i,j)

variable {R : Arith} (v : R.Place) (a b : ℝ) (A B : R.Bundle)

lemma cross_cover {U : ι → Sb (v.reduce a b A.obj)}
    (h : Covers ⊤ U) (Y : Sb (v.reduce a b B.obj)) :
    Covers (v.rgt a b A B Y) (fun i => v.lft a b A B (U i) ⊓ v.rgt a b A B Y) := by
  obtain ⟨V,rfl⟩ := v.reduce_image a b Y
  rw [v.via_rgt_image]
  intro z k
  refine (h.map (·.tensor V) (Sb.bot_tensor ..) (fun _ _ => Sb.sup_tensor ..)).map
    (Mor.push _) (Mor.push_bot _) (Mor.push_sup _) _ (fun i => le_trans ?_ (k i))
  refine le_inf ?_ (Mor.push_mono _ (Sb.tensor_mono le_top le_rfl))
  rw [Arith.Place.lft, ← Sb.tensor_top]
  exact Mor.push_mono _ (Sb.tensor_mono le_rfl le_top)

variable {v} (s : Specialization v) [s.Good]

lemma sp_cover {U : ι → A.Cut} {V : κ → B.Cut}
    (h : Covers ⊤ (fun i => s.sp a b A (U i)))
    (k : Covers ⊤ (fun j => s.sp a b B (V j))) :
    Covers ⊤ (fun ij : ι × κ => s.sp a b (A.tensor B) ((U ij.1).tensor (V ij.2))) := by
  simp only [Specialization.sp_tensor]
  rw [← v.rgt_top a b A B]
  exact fun _ q => k.map _ (v.rgt_bot a b A B) (v.rgt_sup a b A B) _ fun j =>
    cross_cover v a b A B h _ _ fun i => q (i,j)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
