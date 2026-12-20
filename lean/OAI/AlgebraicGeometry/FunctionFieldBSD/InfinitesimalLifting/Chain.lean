module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.TBundle

/-! # Chain rule in bundle notation. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

open Bundle Scheme Hom

attribute [local implicit_reducible] Tan

variable {S T U X Y Z : Scheme.{0}}
  {u : S ⟶ T} {f : X ⟶ S} {g : Y ⟶ T} {h : Z ⟶ U}
  {i : X ⟶ Y} {j : X ⟶ Z}

def post (a : Y ⟶ Z) (v : T ⟶ U) (k : a ≫ h = g ≫ v)
    (e : i ≫ a = j) : ((Tan g).pull i).Hom ((Tan h).pull j) where
  app x := dPt a v k (by rw [← pt.pt_comp, e])
  natural _ _ _ := dPt_tangentMap ..

lemma postIso {a : Y ⟶ Z} {v : T ⟶ U} (p : IsPullback a g h v)
    (e : i ≫ a = j) : (post a v p.w e).IsIso :=
  fun _ => bijective_dPt_of_isPullback p _

lemma chain {a : Y ⟶ Z} {v : T ⟶ U} {w : S ⟶ U} (k : a ≫ h = g ≫ v)
    (e : i ≫ a = j) (b : i ≫ g = f ≫ u) (c : j ≫ h = f ≫ w) :
    (post a v k e).comp (diff _ _ b) = diff _ _ c := by
  refine Bundle.Hom.ext fun x t => ?_
  change dPt a v k _ (dPt _ _ b rfl t) = dPt _ _ c rfl t
  apply Tangent.dualPt_injective
  rw [dPt_dualPt,dPt_dualPt,dPt_dualPt, ← pt.pt_comp,e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
