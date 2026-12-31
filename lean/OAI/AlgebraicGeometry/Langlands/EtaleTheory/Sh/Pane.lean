module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Border
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Extension by zero and finite images
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

namespace Sh

variable [IntegralBC] {U V X Y Z : Spc} [IsScheme X] [IsScheme U]
variable {g : V ⟶ U} {i : V ⟶ Y} {j : U ⟶ X} {f : Y ⟶ X}
variable {A : Sh etale V} {B : Sh etale Y} {C : Sh etale X}

lemma Extension.finite_image (b : B.Extension i A) (sq : IsPullback i g f j) (hf : FiniteMap f) :
    (B.image f 0).Extension j (A.image g 0) := by
  constructor
  · intro q hq
    constructor
    intro x y
    refine IntegralBC.detect hf.integralMap B (fun p hp => ?_)
    have := b.support p (fun h => hq ?_)
    · exact Subsingleton.elim ..
    · obtain ⟨t,rfl⟩ := h
      rw [← hp]
      change (t.map (i ≫ f)).Hit j
      rw [sq.w]
      exact ⟨t.map g,rfl⟩
  · exact Iso.trans ⟨_,IntegralBC.base hf.integralMap B sq 0⟩ (b.iso.image g 0)

lemma pane_iso (b : B.Extension i A) (c : C.Extension j (A.image g 0))
    (sq : IsPullback i g f j) (hf : FiniteMap f) (hj : Immersion j) :
    C.Iso (B.image f 0) :=
  (border hj).unique c (b.finite_image sq hf)

lemma pane (b : B.Extension i A) (c : C.Extension j (A.image g 0))
    (sq : IsPullback i g f j) (hf : FiniteMap f) (hj : Immersion j)
    (v : X ⟶ Z) (n) : (C.image v n).Iso (B.image (f ≫ v) n) :=
  ((pane_iso b c sq hf hj).image v n).trans
    ⟨_,(IntegralBC.acyclic hf.integralMap B).composeImage v n⟩

lemma pane_H (b : B.Extension i A) (c : C.Extension j (A.image g 0))
    (sq : IsPullback i g f j) (hf : FiniteMap f) (hj : Immersion j)
    (n) : Nonempty (C.H n ≃+ B.H n) := by
  obtain ⟨a,e⟩ := pane_iso b c sq hf hj
  exact ⟨(AddEquiv.ofBijective _ (e.H n)).trans
    (AddEquiv.ofBijective _ ((IntegralBC.acyclic hf.integralMap B).H n))⟩

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
