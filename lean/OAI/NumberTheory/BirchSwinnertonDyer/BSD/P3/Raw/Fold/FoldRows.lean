module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Subdivision.SubdivLimit

/-!
Formal faces preserve exact squares and rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits Stars SharedCat

namespace Fold

variable {n : Node} {live : Set ℝ}
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasLimitsOfSize.{0,0} D] [AB5StarOfSize.{0,0} D]
variable {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : n.Site live ⥤ C}
  (A : Fold F X) (B : Fold F Y)

lemma rowSES {I : Type*} [Finite I] {W : I → n.Site live ⥤ C}
    (T : ∀ i, Fold F (W i))
    (hX : Regular X (n.base live)) (hW : ∀ i, Subdivision (W i))
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Y} (h : RowSES f g) :
    RowSES (fun i => A.go (T i) (f i)) (fun i => (T i).go B (g i)) := by
  let p := Parts.pi W
  let E := Fold.choose ((Subdivision.pi hW).post F)
  apply RowSES.of (E.parts T p)
  rw [← go_lift, ← go_desc]
  exact A.isSES E B hX (h p)

lemma binarySES {W W' : n.Site live ⥤ C}
    (T : Fold F W) (T' : Fold F W')
    (hX : Regular X (n.base live)) (hW : Subdivision W) (hW' : Subdivision W')
    {f : X ⟶ W} {g : X ⟶ W'} {u : W ⟶ Y} {v : W' ⟶ Y}
    (h : BinarySES f g u v) :
    BinarySES (A.go T f) (A.go T' g) (T.go B u) (T'.go B v) := by
  let p := BinSum.std W W'
  have hs : Subdivision p.pt :=
    (hW.prod hW').transport (biprod.isoProd W W').symm
  let E := Fold.choose (hs.post F)
  apply BinarySES.of (T.binary T' p E)
  rw [← go_binaryLift, ← go_binaryDesc]
  exact A.isSES E B hX (h p)

lemma square {m m' k : Node} {Y : k.Site live ⥤ C}
    {W : m.Site live ⥤ C} {W' : m'.Site live ⥤ C}
    (B : Fold F Y) (T : Fold F W) (T' : Fold F W')
    (hX : Regular X (n.base live)) (hW : Subdivision W) (hW' : Subdivision W')
    {i : n ≤ m} {i' : n ≤ m'} {j : m ≤ k} {j' : m' ≤ k}
    (f : X ⟶ (narrow i).obj W) (g : X ⟶ (narrow i').obj W')
    (u : W ⟶ (narrow j).obj Y) (v : W' ⟶ (narrow j').obj Y)
    (h : ∀ a, BinarySES (f.app a) (g.app a) (u.app (upSite i a)) (-v.app (upSite i' a))) :
    BinarySES (A.map T i f) (A.map T' i' g) (T.map B j u) (-T'.map B j' v) := by
  rw [← T.map_narrowTo B i, ← T'.map_narrowTo B i']
  let B' := B.narrowTo (i.trans j)
  let L := T.narrowTo i
  let R := T'.narrowTo i'
  change BinarySES (A.go L f) (A.go R g) (L.go B' _) (-R.go B' _)
  rw [← go_neg]
  exact A.binarySES B' L R hX (hW.restrict (Node.ok_mono i))
    (hW'.restrict (Node.ok_mono i')) (.of_app h)

end Fold

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
