module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Normal

/-! # Morphism of deformation problems -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Emb

open Bundle

attribute [local implicit_reducible] Tan

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)

structure Map (e : Emb s) where
  Y : d.Y ⟶ e.Y
  X : d.X ⟶ e.X
  Z : d.Z ⟶ e.Z
  sq : d.i ≫ Y.hom = X.hom ≫ e.i
  red : Z.hom ≫ e.red.hom = d.red.hom ≫ X.hom

namespace Map

variable {d} {e : Emb s} (m : d.Map e)

lemma le : e.i.ker.comap m.Y.hom ≤ d.i.ker := by
  rw [← IdealSheafData.comap_eq_bot_iff, ← IdealSheafData.comap_comp,
    m.sq, IdealSheafData.comap_eq_bot_iff]
  apply le_ker_comp

lemma sqj : d.j ≫ m.Y.hom = m.Z.hom ≫ e.j := by
  rw [j, j, Category.assoc, m.sq, ← Category.assoc, ← m.red, Category.assoc]

lemma comm {R : Type} [CommRing R] (x : d.Z.X.pt R) :
    m.Y.hom.pt (d.j.pt x) = e.j.pt (m.Z.hom.pt x) := by
  rw [← pt.pt_comp, m.sqj, pt.pt_comp]

def dT : d.T.Hom (e.T.pull m.Z.hom) :=
  diff _ (𝟙 _) (by rw [m.Z.over, Category.comp_id])

def dP : d.P.Hom (e.P.pull m.Z.hom) where
  app x := dPt _ (𝟙 _) (by rw [m.Y.over, Category.comp_id]) (m.comm x)
  natural _ _ _ := dPt_tangentMap _ _ _ _ _ _ _ _

def dE : d.E.Hom (e.E.pull m.Z.hom) where
  app x := D.push _ m.le (m.comm x)
  natural φ h v := D.pushMap _ m.le (m.comm _) (m.comm _) φ
    (by rw [← pt.pt_map, h]) (by rw [← pt.pt_map, ← pt.pt_map, h]) v

variable {R : Type} [CommRing R] [IsLocalRing R] (x : d.Z.X.pt R)

lemma deriv_sq (v : d.T.fiber x) :
    e.deriv.app (m.Z.hom.pt x) (m.dT.app x v) = m.dP.app x (d.deriv.app x v) := by
  change dPt _ _ e.jsq rfl (dPt _ (𝟙 _) (by rw [m.Z.over, Category.comp_id]) rfl v) =
    dPt _ (𝟙 _) (by rw [m.Y.over, Category.comp_id]) (m.comm x) (dPt _ _ d.jsq rfl v)
  apply Tangent.dualPt_injective
  rw [dPt_dualPt, dPt_dualPt, dPt_dualPt, dPt_dualPt, ← pt.pt_comp, ← pt.pt_comp, m.sqj]

lemma jac_sq (v : d.P.fiber x) :
    e.Jacob.app (m.Z.hom.pt x) (m.dP.app x v) = m.dE.app x (d.Jacob.app x v) := by
  apply D.ext
  intro a _ ha
  have hy := D.mem_push _ m.le (d.j.pt x).support a (by
    rw [← pt.support_pt, m.comm]
    exact ha)
  refine Eq.trans ?_ (D.raw_push _ m.le (m.comm x) _ a ha hy).symm
  exact dPt_raw _ (𝟙 _) (by rw [m.Y.over, Category.comp_id]) (m.comm x) v a

lemma aug_sq (v : d.E.fiber x) : e.aug.app (m.Z.hom.pt x) (m.dE.app x v) = d.aug.app x v := by
  have he : m.Y.hom.rawMap e.eps = d.eps := by
    rw [eps, eps, ← comp_spCoord, m.Y.over]
  refine (D.raw_push _ m.le (m.comm x) v e.eps (e.eps_mem _)
    (by rw [he]; exact d.eps_mem _)).trans ?_
  change D.raw _ _ v = D.raw d.eps (d.eps_mem _) v
  simp only [he]

def dN : d.N.Hom (e.N.pull m.Z.hom) :=
  (e.aug.pull m.Z.hom).lift (m.dE.comp d.aug.incl)
    (fun x v => (m.aug_sq x v.val).trans (show d.aug.app x v.val = 0 from v.property))

lemma normal_sq (v : d.P.fiber x) :
    e.normal.app (m.Z.hom.pt x) (m.dP.app x v) = m.dN.app x (d.normal.app x v) :=
  Subtype.ext (m.jac_sq x v)

end Map

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
