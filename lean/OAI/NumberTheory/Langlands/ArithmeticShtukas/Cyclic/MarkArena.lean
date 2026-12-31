module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedStandard
import OAI.NumberTheory.Langlands.LatticeModifications.Naturality

/-!
# The marked arena

Marked cycles with their action satisfy the arena laws.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG AG.Space LatticeModifications Step
open scoped Matrix

universe u

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}
  [ChowBM k] [Biv (Space k)]

section Matrix
variable [ChainOrientation p k n E] [CorrMatrix p k n E] [CorrMatrixLaws p k n E]

open Corr in
private lemma tensor_alt {α : Corr p k A A'} {β : Corr p k B B'} {i j : ℤ}
    (ha : α.HasDegree i) (hb : β.HasDegree j) :
    Corr.tensor α β = thenCorr (Corr.left A β) (Corr.right B' α) := by
  apply CorrMatrixLaws.inj (tensor_degree ha hb)
  · rw [add_comm]
    exact thenCorr_degree (left_degree hb) (right_degree ha)
  ext y x
  obtain ⟨⟨a', b'⟩, rfl⟩ := (Idxs.join ..).surjective y
  obtain ⟨⟨a, b⟩, rfl⟩ := (Idxs.join ..).surjective x
  rw [loc_tensor ha hb, loc_thenCorr (left_degree hb) (right_degree ha),
    Matrix.mul_apply, ← Equiv.sum_comp (Idxs.join A B'), Fintype.sum_prod_type]
  simp [loc_right ha, loc_left hb]

end Matrix

variable [Finite E] {θ : Equiv.Perm E} [Good (pt k)] [MarkActionLaws p k n E]
  {W : Type u} [AddCommGroup W] [Module ℂ W] (ρ : J p k n θ →* Module.End ℂ W)

/-- Marked cycles as arena. -/
def markArena : Arena p k n E θ where
  space := MarkCH ρ
  rotate := MarkCH.rotate ρ
  grade := MarkCH.grade ρ
  rotate_grade h := (MarkCH.rotate_mem ..).mpr h
  act := (MarkCH.act ρ).toAddMonoidHom

/-- Weight at the standard lattice as middle-dimensional cycle. -/
def vacuum [ChowPointAPI k] (φ : W) : (markArena ρ).middle.space [] :=
  ⟨MarkCH.std ρ φ, show _ ∈ (markArena ρ).mid [] by
    rw [Arena.mid_nil]; exact MarkCH.std_mem ..⟩

private lemma mark_rotating : (markArena ρ).toRotating.Law where
  rotate_nil _ x := DFunLike.congr_fun (MarkCH.rotate_nil ρ) x
  rotate_append a b c x :=
    DFunLike.congr_fun (MarkCH.rotate_append (u := a) (v := b) (w := c) ρ) x

variable [ChainOrientation p k n E] [CorrMatrix p k n E] [CorrMatrixLaws p k n E]
  [ProperCancel (Space k)]

private lemma mark_rotate {α : Corr p k A A'} {β : Corr p k (relabel θ B) (relabel θ B')}
    {i j : ℤ} (ha : α.HasDegree i) (hb : β.HasDegree j) :
    MarkCH.rotate ρ A' B' ∘ₗ MarkCH.act ρ (Corr.tensor α (Corr.baseF 1 θ β)) =
      MarkCH.act ρ (Corr.tensor β α) ∘ₗ MarkCH.rotate ρ A B := by
  rw [Corr.tensor_apply, tensor_alt hb ha, MarkCH.act_then, MarkCH.act_then]
  erw [← LinearMap.comp_assoc, MarkCH.rotate_left ρ A' β,
    LinearMap.comp_assoc, MarkCH.rotate_right ρ α B, ← LinearMap.comp_assoc]

lemma markArena_law : (markArena ρ).Law where
  rotating := mark_rotating _
  grade ha hx := MarkCH.act_grade ρ ha hx
  id _ := MarkCH.act_id _
  comp _ _ := MarkCH.act_then ..
  rotate ha hb x := DFunLike.congr_fun (mark_rotate ρ ha hb) x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
