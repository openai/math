module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.ExistBasic
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# ℚ-linearity of fabric categories
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac
set_option autoImplicit false

private theorem qTest {C : Ac} [Tensor C]
    (h : ∀ n : ℕ, 0 < n → ∃ f, n • f = aid (tUnit C)) :
    QLinear C := by
  constructor
  intro X n hn
  obtain ⟨f,hf⟩ := h n hn
  let e := tLUnit X
  let m := f ▷ₐ X
  have hm : n • m = aid _ :=
    ((map_nsmul ((tRight X).mapHom ..) n f).symm.trans (congrArg _ hf)).trans
      ((tRight X).map_aid _)
  let g := e.inv ≫ₐ m ≫ₐ e.hom
  have hg : n • g = aid X := by
    calc
      _ = e.inv ≫ₐ (n • m) ≫ₐ e.hom :=
        (map_nsmul ((Mor.preHom e.inv).comp (Mor.postHom e.hom)) n m).symm
      _ = _ := by rw [hm, Mor.aid_seq, e.inv_hom]
  refine ⟨g,?_,?_⟩
  · calc
      _ = n • (aid X ≫ₐ g) := map_nsmul (Mor.postHom g) n (aid X)
      _ = _ := by rw [Mor.aid_seq, hg]
  · calc
      _ = n • (g ≫ₐ aid X) := map_nsmul (Mor.preHom g) n (aid X)
      _ = _ := by rw [Mor.seq_aid, hg]

namespace Fabric

variable {R : Ac.{0}} [Tensor R] [Rows R] (F : Fabric R)

class Rational : Prop where
  exists_div (n : ℕ) : 0 < n → ∃ f, F.permit F.unit f F.unit ∧ n • f = aid _

instance [F.Rational] : QLinear F.C := by
  apply qTest
  intro n hn
  obtain ⟨f,h,hf⟩ := Rational.exists_div (F := F) n hn
  let g := F.mkArrow (A := 1) (B := 1) f h
  exact ⟨g, F.faithful ((map_nsmul (F.forget.mapHom ..) n g).trans hf)⟩

end Fabric
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
