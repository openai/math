module
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow
public import OAI.NumberTheory.Langlands.Price.RankDef
import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.Whisk
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # Underlying Bow; powers and suspension -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open CategoryTheory DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C : DGCat.{0}} [Stable C]
variable {A B A' B' : Enh C C}

/-- The Bow from a given enhanced arrow. -/
@[expose] def castBow (f : A ⟶ B) : Bow C.triCat where
  A := A.h
  T := B.h
  β := (underlying C C).map f
  exactA := A.exact
  exactT := B.exact

lemma castBow_susp (f : A ⟶ B) (P : Price C.triCat) (p : ℝ)
    {X Y} (s : C.triCat.susp X Y) :
    P.rk (p+1) ((castBow f).β.app Y) = P.rk p ((castBow f).β.app X) := by
  obtain ⟨Z,g,t⟩ := (C.bar ⤇ C).triCat.cone f
  have l (X : C.Obj) (p : ℝ) : P.rk p ((castBow f).β.app X) =
      P.D p (A.h.obj X) + P.D (p+1) (B.h.obj X) - P.D (p+1) (Z.h.obj X) :=
    P.rk_cone p ((vert C (K := C.bar) X).exact t)
  rw [l,l,P.D_susp (s.map A.exact), P.D_susp (s.map B.exact), P.D_susp (s.map Z.exact)]

private theorem bow_ext {D : TriCat.{0}} {a b : Bow D}
    (ha : a.A = b.A) (ht : a.T = b.T)

    (he : ∀ X, HEq (a.β.app X) (b.β.app X)) : a = b := by
  cases a; cases b
  cases ha; cases ht
  exact Bow.mk_congr (fun X => eq_of_heq (he X))

private lemma castBow_mul (f : A ⟶ B) (g : A' ⟶ B') :
    castBow f * castBow g = castBow (preMap A g ≫ postMap B' f) := by
  refine bow_ext (A'.comp_h A).symm (B'.comp_h B).symm ?_
  intro X
  rw [Bow.mul_beta, (castBow g).β.naturality]
  change HEq (atV g (A.ob X) ≫ B'.h.map (atV f X)) (atV (preMap A g ≫ postMap B' f) X)
  rw [atV_comp, atV_postMap, atV_preMap]


private lemma castBow_pow_succ (f : A ⟶ B) (j : ℕ) :
    ∃ (A B : Enh C C) (g : A ⟶ B), castBow f ^ (j + 1) = castBow g := by
  induction j with
  | zero => exact ⟨A,B,f,pow_one _⟩
  | succ j ih =>
    obtain ⟨A',B',g,h⟩ := ih
    rw [pow_succ,h,castBow_mul]
    exact ⟨_,_,_,rfl⟩

lemma castBow_pow_susp (f : A ⟶ B) (P : Price C.triCat) (j : ℕ) (p : ℝ)
    {X Y} (s : C.triCat.susp X Y) :
    P.rk (p+1) ((castBow f ^ j).β.app Y) = P.rk p ((castBow f ^ j).β.app X) := by
  cases j with
  | zero =>
    rw [pow_zero]
    change P.rk (p+1) (𝟙 Y) = P.rk p (𝟙 X)
    rw [P.rk_id,P.rk_id,P.r_susp s]
  | succ n =>
    obtain ⟨_,_,g,h⟩ := castBow_pow_succ f n
    rw [h]
    exact castBow_susp g P p s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
