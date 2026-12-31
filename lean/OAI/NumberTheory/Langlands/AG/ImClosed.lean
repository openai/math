module

public import OAI.NumberTheory.Langlands.AG.ImIdeal
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Compatibility of the image ideal with closed immersions -/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z W : Space k} {f : X ⟶ Y}

lemma imIdeal.defines (h : ClosedImm f) : (imIdeal f).Defines f where
  mono := h.defines.mono
  mem y := by
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg (fun I => I.val x) (pull_imIdeal f)
    · intro hy
      apply (h.defines.mem y).mpr
      have hi : h.ideal ≤ imIdeal f :=
        (le_imIdeal _ _).mpr ((h.defines.lift _).mp ⟨𝟙 _, Category.id_comp _⟩)
      exact bot_unique ((hi y).trans hy.le)

lemma QIdeal.Defines.imIdeal_eq {I : QIdeal Y} (h : I.Defines f) :
    imIdeal f = I :=
  (imIdeal.defines h.closedImm).unique h

lemma ClosedImm.pull_imIdeal (h : ClosedImm f)
    {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z} (sq : IsPullback a b f g) :
    (imIdeal f).pull g = imIdeal b :=
  ((imIdeal.defines h).pull sq).imIdeal_eq.symm

@[simp] lemma imIdeal_zeros (I : QIdeal Y) :
    imIdeal I.zeros.ι = I :=
  I.defines_zeros.imIdeal_eq

end OAI.NumberTheory.Langlands.AG
