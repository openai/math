module

public import OAI.NumberTheory.Langlands.ED.Tower
public import OAI.NumberTheory.Langlands.ED.Origin

/-! # Width lines on the division tower -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

/-- Origin of the tower. -/
noncomputable def TE.origin [Curve] (d : Type) : TE d (CommAlgCat.of K0 K0) := fun _ => 0

/-- Width-indexed lines, rigidified at the origin. -/
class LineData [Curve] [OriginData] where
  L {d : Type} [Fintype d] (W : Width d) : QC.Line (TE d)
  frame {d : Type} [Fintype d] (W : Width d) : (L W).Frame (TE.origin d)
  unitIso (d : Type) [Fintype d] : QC.unit (TE d) ≅ (L (0 : Width d)).sheaf
  mulIso {d : Type} [Fintype d] (W V : Width d) :
    (L W).sheaf.tensor (L V).sheaf ≅ (L (W + V)).sheaf
  evalIso {d : Type} [Fintype d] (x : d → GaussRat) :
    (QC.pull (TE.eval x)).obj theta.sheaf ≅ (L (Width.sq x)).sheaf
  pullIso {d d' : Type} [Fintype d] [Fintype d'] (T : Matrix d d' GaussRat) (W : Width d) :
    (QC.pull (TE.change T)).obj (L W).sheaf ≅ (L (W.pull T)).sheaf
  boxIso {d d' : Type} [Fintype d] [Fintype d'] (W : Width d) (V : Width d') :
    QC.tensor
      ((QC.pull (TE.restrict (d' := d ⊕ d') Sum.inl)).obj (L W).sheaf)
      ((QC.pull (TE.restrict (d' := d ⊕ d') Sum.inr)).obj (L V).sheaf) ≅
    (L (W.sum V)).sheaf

end OAI.NumberTheory.Langlands.ED
