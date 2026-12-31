module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Stencil
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location

/-!
# Closed support annihilation for cup product
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

namespace Sh

variable [IntegralBC] {Z U X : Spc} [IsScheme X]
variable {i : Z ⟶ X} {j : U ⟶ X} {A B C : Sh etale X}

lemma mask_surj (hi : ClosedImm i) (A : Sh etale X) : (A.mask i).Surjective := by
  intro p x
  by_cases h : ∃ q, Pt.map q i = p
  · obtain ⟨q,rfl⟩ := h
    refine ⟨((A.pull i).review i).pt q x, ?_⟩
    apply (IntegralBC.review_closed hi (A.pull i) q).injective
    exact DFunLike.congr_fun (congrArg (·.pt q) (A.review_adjoint i (A.pull i).id)) _
  · exact ⟨0,(IntegralBC.supported hi.finiteMap.integralMap _ _ p h).allEq _ _⟩

lemma focus_closed (hi : ClosedImm i) (hj : OpenImm j)
    (cover : ∀ x, x ∈ Set.range (ptMap i) ∨ x ∈ Set.range (ptMap j))
    (A : Sh etale X) : Focus (A.mask i) j := by
  refine ⟨mask_surj hi _,fun p hp => ?_⟩
  rcases cover p.loc with h|h
  · obtain ⟨q,rfl⟩ := etale.lift_integral hi.finiteMap.integralMap p h
    exact A.mask_inj _ _
  · exact (hp (etale.lift_lft hj.etale.smooth.locallyFinitePresentation.locallyFiniteType p h)).elim

variable {r s t : ℕ}

lemma Pair.cup_zero (p : A.Pair B C) (hi : ClosedImm i) (hj : OpenImm j)
    (cover : ∀ x, x ∈ Set.range (ptMap i) ∨ x ∈ Set.range (ptMap j))
    (e : r+s=t) {a b} (ha : A.pullH i r a = 0) (hb : B.pullH j s b = 0) :
    p.cup e a b = 0 := by
  have := hj.mono
  refine (focus_closed hi hj cover A).vanish p e (etChart hj.etale) ?_ hb
  apply ((IntegralBC.acyclic hi.finiteMap.integralMap (A.pull i)).H r).injective
  rw [map_zero,AddMonoidHom.comp_apply,A.mask_reviewH,ha]

lemma stencil_closed (hi : ClosedImm i) (hj : OpenImm j)
    (cover : ∀ x, x ∈ Set.range (ptMap i) ∨ x ∈ Set.range (ptMap j))
    (z : B.R.cycles s) (h : (B.pullR j).f s z = 0) : Stencil i z :=
  ⟨_,j,etChart hj.etale,h,focus_closed hi hj cover⟩

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
