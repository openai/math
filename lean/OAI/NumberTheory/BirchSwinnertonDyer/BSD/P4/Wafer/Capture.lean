module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Ware
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Shelf

/-!
Capture band square test from guard.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat


private lemma transfer {C : Type*} [Category* C] [Preadditive C]
    {s t u v : Square C} {f : s ⟶ t} {g : u ⟶ v}
    (h : Test g) (a : s ≅ u) (b : t ≅ v) (eq : f ≫ b.hom = a.hom ≫ g) :
    Test f := by
  rw [← Iso.comp_inv_eq b |>.mpr eq.symm]
  exact (h.pre _).post _

private lemma length (n : ℕ) :
    (belt n true).l - (belt n true).k = (belt n false).l - (belt n false).k := by
  ext i
  change (((i+n+1:ℤ):ℝ) - i = ((i+1:ℤ):ℝ) - (i-n:ℤ))
  push_cast
  ring

private lemma width (n : ℕ) (g : Place ℚ →₀ ℝ) (h : g hereInf ≤ n) :
    arch.get (P2.Ctrl.const _ g) ≤ (belt n true).k - (belt n false).k := by
  intro i
  change g hereInf ≤ (i:ℝ) - (i-n:ℤ)
  push_cast
  simpa using h

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem capture {C : Context} (s : Square (Ware C))
    {i : ℝ} {g : Place ℚ →₀ ℝ}
    (h : s.X₁.val.Fenced s.X₃.val s.X₂.val s.X₄.val i g)
    (n : ℕ) (hn : g hereInf ≤ n) :
    Test ((retain n).mapSquare.app ((casesTri C).mapSquare.obj s)) := by
  have B := s.X₄.valid.block
  have a : s.X₁.val.axes C ⊆ s.X₄.val.axes C := (h.xr.live _).trans (h.rm.live _)
  obtain ⟨_,x⟩ := shelve B s.X₁ a
  obtain ⟨_,r⟩ := shelve B s.X₂ (h.rm.live _)
  obtain ⟨_,l⟩ := shelve B s.X₃ (h.lm.live _)
  obtain ⟨_,m⟩ := shelve B s.X₄ .rfl
  have : Nonempty (shelf B).α := ⟨(0:ℤ)⟩
  let F : Fork (shelf B) :=
    ⟨_,_,_,_,_,_,_,_,x,l,r,m, ⟨i,a (.inl (s.X₁.val.mem_leaves.mp h.leaf).1)⟩,
      P2.Ctrl.const _ g, fun _ => h⟩
  refine Test.reflect trade ?_
  have t := (F.guard arch (lower n) (upper n) (width n g hn) (length n)).map (bundle B)
  let e (b : Bool) :
      trade.mapSquare.obj ((win n b).mapSquare.obj ((casesTri C).mapSquare.obj s)) ≅
      (bundle B).mapSquare.obj (F.square arch (belt n b).k (belt n b).l) :=
    Square.isoMk (wrap x n b) (wrap r n b) (wrap l n b) (wrap m n b)
      (wrap_read x r n b s.f₁₂ F.xr) (wrap_read x l n b s.f₁₃ F.xl)
      (wrap_read r m n b s.f₂₄ F.rm) (wrap_read l m n b s.f₃₄ F.lm)
  exact transfer t (e true) (e false) (Square.hom_ext
    (wrap_pass x n) (wrap_pass r n) (wrap_pass l n) (wrap_pass m n))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
