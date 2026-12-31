module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Frame

/-! # Moving across boosts -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open Double
open scoped Ac

variable {C : TriCat.{0}} {P : Price C} {w : C → ℝ} {t k : ℝ}
    {D : Cloud} (F : Frame D t C)

theorem act_seq {X Y Z : D.N} (f : D.W.Mat X Y) (g : D.W.Mat Y Z) :
    F.act (f ≫ₐ g) = F.act f ≫ F.act g := by
  simp only [Frame.act, Wires.paneCoeff_seq, AF.map_seq, Mor.untri_seq]
  rfl

theorem act_id (X : D.N) : F.act (aid (D.W.wire X)) = 𝟙 _ := by
  simp only [Frame.act, Wires.paneCoeff_aid, AF.map_aid, Mor.untri_aid]
  rfl

variable {F}

theorem sweep (s : F.Sound P w k) {V W : D.N} (f : D.W.Mat V W)
    (h : D.R.stored.Supports ⊥ f) {Y : D.N} {Z : C} (u : F.obj Y ⟶ Z) :
    ∃ a : (F.T V).obj Z ⟶ (F.T W).obj Z,
      F.act (D.R.active.wl Y f) ≫ F.boost W u = F.boost V u ≫ a := by
  obtain ⟨τ, hτ⟩ := s.right f h
  refine ⟨τ.app Z, ?_⟩
  erw [Frame.boost, Frame.boost, ← Category.assoc, hτ,
    Category.assoc, ← τ.naturality, Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
