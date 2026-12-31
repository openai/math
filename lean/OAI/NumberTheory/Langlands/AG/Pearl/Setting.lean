module

public import OAI.NumberTheory.Langlands.AG.Pearl.Calibration
public import OAI.NumberTheory.Langlands.AG.EG

public import OAI.NumberTheory.Langlands.AG.Affine
public import OAI.NumberTheory.Langlands.AG.Locally
public import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.RingProperty

/-!
# Changing ambient spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl
open Space

variable {k : Type} [Field k] {X Y U V : Space k}

structure Setting (i : U ⟶ X) (s : Set X.Pt) : Prop where
  ci : ClosedImm i
  fp : FinitePresentation i
  range : Set.range (ptMap i) = s

variable {i : U ⟶ X} {s : Set X.Pt}

namespace Setting

open Langlands

lemma closed (h : Setting i s) : IsClosed s :=
  h.range ▸ h.ci.pt.isClosed_range

lemma base (h : Setting i s) {j : V ⟶ Y} {f : V ⟶ U} {g : Y ⟶ X}
    (sq : IsPullback f j i g) : Setting j (ptMap g ⁻¹' s) :=
  ⟨h.ci.base sq,h.fp.base sq,h.range ▸ sq.flip.range_ptMap⟩

open GD

abbrev dmap (f : U ⟶ X) : Map (discrete U) (discrete X) f :=
  fromDiscrete _ f

lemma ambient (h : Setting i s) (r : RegAtlas X) :
    WK.Ambient (dmap i) s := by
  have sq : IsPullback i (𝟙 _) (𝟙 _) i := IsPullback.of_vert_isIso (by simp)
  exact ⟨r,show Flat (𝟙 _) from (OpenImm.of_isIso _).locally _,h.ci,h.fp.locallyFinitePresentation,sq,h.range⟩

variable (D : WK.DGroup k)

def lift (h : Setting i s) (r : RegAtlas X) : D.val (discrete U) ≃ WK s :=
  (D.lift (h.ambient r)).trans WK.discrete.toEquiv

lemma criterion (h : Setting i s) {j : V ⟶ Y} {f : V ⟶ U} {g : Y ⟶ X}
    (sq : IsPullback f j i g) (hg : Flat g) (rx : RegAtlas X) (ry : RegAtlas Y) :
    Function.Bijective (D.pull (dmap f) (hg.base sq.flip)) ↔
    Function.Bijective (WK.pull g (Set.Subset.refl (ptMap g ⁻¹' s))) := by
  refine bij_iff (lift D h rx).bijective (lift D (h.base sq) ry).bijective (fun x => ?_)
  exact (congrArg WK.forget (D.lift_pull (h.ambient rx) ((h.base sq).ambient ry)
    (dmap f) (dmap g) _ hg sq sq.w .rfl x)).trans (WK.forget_pullG ..)

lemma excise [WK.EGAPI k] (h : Setting i s) {j : U ⟶ Y} {g : Y ⟶ X}
    (sq : IsPullback (𝟙 _) j i g) (hg : Flat g) (rx : RegAtlas X) (ry : RegAtlas Y) :
    Function.Bijective (WK.pull g (Set.Subset.refl (ptMap g ⁻¹' s))) := by
  obtain ⟨D⟩ := WK.EGAPI.nonempty (k := k)
  refine (criterion D h sq hg rx ry).mp ?_
  rw [show D.pull (dmap (𝟙 U)) (hg.base sq.flip) = id from funext (D.pull_refl _)]
  exact Function.bijective_id

end Setting

end Pearl
end OAI.NumberTheory.Langlands.AG
