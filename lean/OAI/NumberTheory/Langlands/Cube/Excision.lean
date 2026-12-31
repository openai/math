module

public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.Induct

/-!
# Excising the first vertex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open _root_.CategoryTheory DG
universe u
variable {n : ℕ} {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]

private lemma sh0 {D : DGCat} (A : (tw D).Obj) : tw.sh A 0 = A := by
  cases A with
  | mk X d h =>
    cases X
    simp [tw.sh, tw.Frame.sh]

/-- The initial vertex maps to the punctured cube complex with cone
shifted total. -/
theorem excision (X : Vtx n ⥤ C) :
    ∃ B : (cpx C).Obj, (∀ i, ∃ s ≠ ⊥, B.cell i = X.obj s) ∧
      ∃ (f : (cpx C).Z (cpx.single C (X.obj ⊥)) B) (c : (cpx C).Cone f),
        c.obj = tw.sh (tot X) (1 - n) := by
  let A := tw.sh (tot X) (1 - n)
  let x : Vtx n := ⊥
  have z (i : Vtx n) : A.δ i x = 0 := by
    change _ • (tot X).δ i x = 0
    have h : (tot X).δ i x = 0 := delta_zero X (fun e => by
      have : i = x := e.le.antisymm bot_le
      have := e.codim
      grind)
    rw [h, smul_zero]
  have d : A.shift x - 1 = 0 := by
    change (codim x : ℤ) + _ - _ = _
    simp [x, codim]
  obtain ⟨B,e,t,_,h⟩ := tw.peel_at A x z
  rw [d, sh0] at h
  exact ⟨B, fun i => ⟨_,(e i).property,t i⟩, h⟩

end OAI.NumberTheory.Langlands.Cube
