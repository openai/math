module

public import OAI.NumberTheory.Langlands.AG.DenseImage
public import OAI.NumberTheory.Langlands.AG.GenericDimension

import OAI.NumberTheory.Langlands.AG.Reduced

/-! # Closing up graphs -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {K : CommAlgCat.{0} k}
variable {X Y U : Space k} {x : X ⟶ Spec K}

lemma refine_dense (hK : IsField K) (hs : FiniteType x) (hr : Reduced X)
    (hi : IrreducibleSpace X.Pt) {f : Y ⟶ X} (hf : FiniteType f)
    {j : U ⟶ X} (ho : OpenImm j) (hne : Nonempty U.Pt)
    {i : U ⟶ Y} (sq : IsPullback i (𝟙 _) f j) :
    ∃ (Z : Space k) (l : Z ⟶ Y), ClosedImm l ∧ Reduced Z ∧ IrreducibleSpace Z.Pt ∧
      dim Z = dim X ∧ ∃ a : U ⟶ Z, IsPullback a (𝟙 _) (l ≫ f) j := by
  have := (hf.comp hs).representable.scheme
  obtain ⟨Z,a,l,e,hd,hz,hl⟩ := exists_dense_image (ho.reduced hr) i
  have := ho.pt.irreducibleSpace
  have := irreducible_denseRange hd
  have h := hl.finiteMap.proper
  have sq' : IsPullback a (𝟙 _) (l ≫ f) j :=
    (isPullback_dense_id hd hz h.separated (ho.base sq.flip) e).paste_vert sq
  have D := (ho.base sq'.flip).dim_eq (h.finiteType.comp (hf.comp hs)) hK hne
  exact ⟨_,_,hl,hz,this,D.symm.trans (ho.dim_eq hs hK hne),_,sq'⟩

variable {P : Space k} {p : P ⟶ Spec K}

/-- Take the closure of the graph of U → P, where U is a nonempty open of X. -/
lemma dense_graph (hK : IsField K) (hx : Proper x) (hr : Reduced X)
    (hi : IrreducibleSpace X.Pt) (hp : FiniteType p) (hs : Separated p)
    {u : U ⟶ X} (hu : OpenImm u) (hne : Nonempty U.Pt)
    {t : U ⟶ P} (w : u ≫ x = t ≫ p) :
    ∃ (Y : Space k) (i : U ⟶ Y) (a : Y ⟶ X) (b : Y ⟶ P),
      Reduced Y ∧ IrreducibleSpace Y.Pt ∧
      Proper b ∧ a ≫ x = b ≫ p ∧ dim Y = dim X ∧
      DenseRange (ptMap i) ∧ IsPullback i (𝟙 _) a u ∧ i ≫ b = t := by
  have := hp.representable.scheme
  have := (hx.pb_snd p).finiteType.representable.scheme
  obtain ⟨Y,i,l,e,hd,hY,hl⟩ := exists_dense_image (hu.reduced hr) (pb.lift _ _ w)
  let a := l ≫ pb.fst x p
  let b := l ≫ pb.snd x p
  have ha : Separated a := hl.immersion.separated.comp (hs.pb_fst _)
  have hb : Proper b := hl.finiteMap.proper.comp (hx.pb_snd _)
  have wi : i ≫ a = u := by simp only [a, ← Category.assoc, e]; rfl
  have sq := isPullback_dense_id hd hY ha hu wi
  have := hu.pt.irreducibleSpace
  have := irreducible_denseRange hd
  have D := (hu.base sq.flip).dim_eq (hb.finiteType.comp hp) hK hne
  exact ⟨_,_,_,_, hY, this, hb, by simp only [a, b, Category.assoc, pb.condition],
    D.symm.trans (hu.dim_eq hx.finiteType hK hne), hd, sq, by simp only [b, ← Category.assoc, e]; rfl⟩

end OAI.NumberTheory.Langlands.AG
