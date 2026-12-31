module

public import OAI.NumberTheory.Langlands.Cube.Diagram
public import OAI.NumberTheory.Langlands.DG.Cpx

/-!
# Total Koszul complex of a strict cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cube

open _root_.CategoryTheory DG
universe u v
variable {n : ℕ} {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℚ C]
variable (X : Vtx n ⥤ C)

/-- Total Koszul complex, normalized as iterated cofiber. -/
@[instance_reducible] def tot : (cpx C).Obj :=
  cpx.mk (.cube n) X.obj (fun s => codim s) (delta X) (delta_deg X) (delta_sq X)

lemma idx_tot : (tot X).idx = .cube n := rfl
lemma cell_tot (s) : (tot X).cell s = X.obj s := rfl
lemma shift_tot (s) : (tot X).shift s = codim s := rfl
lemma d_tot (s t) : (tot X).d s t = delta X s t := rfl

theorem map_tot {D : Type v} [Category.{0} D] [Preadditive D] [Linear ℚ D]
    (F : C ⥤ D) [F.Additive] :
    (cpx.map F).obj (tot X) = tot (X ⋙ F) := by
  dsimp only [tot, cpx.map, cpx.mk, Functor.comp_obj]
  congr 1
  exact funext fun s => funext (map_delta X F s)

end OAI.NumberTheory.Langlands.Cube
