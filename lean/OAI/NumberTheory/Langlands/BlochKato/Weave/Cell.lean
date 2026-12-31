module

public import OAI.NumberTheory.Langlands.CellFrame.Blend
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Tensor frame on independent marker cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Weave
open Set

variable {L : Type*} [CompleteLattice L] {ι κ : Type*}
variable (A : CellFrame L ι) (B : CellFrame L κ)

lemma framed_independent [Finite ι] [Ranked L] [CutOK L]
    (unit : rk (⊤ : L) = 1) (x : L)
    (ind : ∀ s, rk (x ⊓ A s) = rk x * rk (A s)) : A.Framed x := by
  refine A.framed_iff.mpr fun i => ?_
  have h : x ⊓ A.cell i = A.proj i x := by
    apply eq_of_le_of_rk_ge (A.inf_le_proj ..)
    have m := rk_sup_add_rk_inf (A.other i) (A.cell i)
    rw [A.other_inf, A.other_sup, rk_bot, unit] at m
    have r := rk_sup_add_rk_inf (A.proj i x) (A.other i)
    have c : Disjoint (A.cell i) (A.other i) :=
      Disjoint.symm (disjoint_iff.mpr (A.other_inf i))
    rw [(c.mono_left <| A.proj_cell i x).eq_bot, rk_bot, A.sup_proj, sup_comm] at r
    have j : rk (x ⊓ A.cell i) = rk x * rk (A.cell i) := ind {i}
    have k : rk (x ⊓ A.other i) = rk x * rk (A.other i) := ind _
    linarith [rk_sup_add_rk_inf x (A.other i), congrArg (rk x * ·) m]
  exact h.ge.trans inf_le_left

variable [Finite ι] [IsModularLattice L] (h : ∀ s, A.Framed (B s))

/-- Joint refinement by the product when the second frame respects the first. -/
def joint (h : ∀ s, A.Framed (B s)) : CellFrame L (ι × κ) where
  toFun s := A.blend (fun i => B (Prod.mk i ⁻¹' s))
  map_top' := by simp; exact A.blend_top
  map_bot' := by simp; exact A.framed_bot
  map_inf' s t := by
    rw [← A.blend_inf]
    exact congrArg A.blend (funext fun i => B.inter ..)
  map_sup' s t := by
    rw [← CellFrame.blend_sup (fun i => h _) (fun i => h _)]
    exact congrArg A.blend (funext fun i => B.union ..)

lemma snd_joint : (joint A B h).push Prod.snd = B :=
  CellFrame.ext (fun s => h s)

lemma fst_joint : (joint A B h).push Prod.fst = A := by
  apply CellFrame.ext
  intro s
  change A.blend (fun i => B {j | i ∈ s}) = A s
  refine (A.framed_blend _).ext (A.framed_part _) fun i => ?_
  rw [A.proj_blend, (A.framed_part _).proj, CellFrame.cell, ← A.inter]
  by_cases hi : i ∈ s
  · rw [inter_eq_right.mpr <| singleton_subset_iff.mpr hi]
    simp [hi]
  · rw [show s ∩ {i} = ∅ by ext; simp; rintro _ rfl; contradiction]
    simp [hi]

lemma joint_cell (i : ι) (j : κ) :
    (joint A B h).cell (i, j) = A.cell i ⊓ B.cell j := by
  change _ = A {i} ⊓ B {j}
  rw [← congrArg (fun C : CellFrame L ι => C {i}) (fst_joint A B h),
      ← congrArg (fun C : CellFrame L κ => C {j}) (snd_joint A B h)]
  rw [CellFrame.push_apply, CellFrame.push_apply, ← CellFrame.inter, CellFrame.cell]
  congr 1
  ext ⟨a, b⟩; simp

lemma joint_other (i : ι) (j : κ) :
    (joint A B h).other (i, j) = A.other i ⊔ B.other j := by
  rw [← congrArg (fun C : CellFrame L ι => C.other i) (fst_joint A B h),
      ← congrArg (fun C : CellFrame L κ => C.other j) (snd_joint A B h)]
  unfold CellFrame.other
  rw [CellFrame.push_apply, CellFrame.push_apply, ← CellFrame.union]
  congr 1
  ext ⟨a, b⟩; simp; tauto

end Weave

end OAI.NumberTheory.Langlands.BlochKato
