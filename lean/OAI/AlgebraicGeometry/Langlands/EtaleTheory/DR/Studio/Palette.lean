module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Deck
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Square
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Frames
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm.Framed
import OAI.NumberTheory.Langlands.AG.Coordinates

/-! # Choice of affine covers with coordinates and line frames -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space QC Gm

variable {K : Type} [CommRing K] {X : Spc} {u : X ⟶ spec K}

lemma Studio.find [QcSepScheme X] (h : Smooth u) (L : Line X) :
    ∃ (P : Family X), Studio P ∧ Nonempty (Frames L P) ∧
      ∀ (n : ℕ) (w : P.Word (n+1)), HasSquare (P.base w ≫ u) := by
  have step (p : X.Pt) :
      ∃ (U : Spc) (f : U ⟶ X), OpenImm f ∧ p ∈ Set.range (ptMap f) ∧
        IsAffine U ∧ Nonempty (Window L f) ∧ HasSquare (f ≫ u) := by
    obtain ⟨A,x,hx,hp,⟨b⟩⟩ := L.isLine.exists_chart_basis p
    let e := Window.ofPoint (L:=L) (x:=x) ⟨b.equivFun.trans (.funUnique ..)⟩
    rw [← range_ptMap_ofPoint] at hp
    obtain ⟨q,rfl⟩ := hp
    have sm : Smooth (ofPoint x ≫ u) := hx.etale.smooth.comp h
    obtain ⟨_,_,y,f,hy,hq,hf,g⟩ := sm.coordinates q
    rw [← range_ptMap_ofPoint] at hq
    obtain ⟨r,rfl⟩ := hq
    exact ⟨_,_,hy.comp hx,⟨r,ptMap_comp ..⟩,IsAffine.spec _,⟨e.res _ rfl⟩,
      _,⟨⟨f,hf,g.symm⟩⟩⟩
  obtain ⟨P,d,m⟩ := Deck.find _ step
  refine ⟨P,d.studio (fun i => (m i).1),⟨⟨fun i => (m i).2.1.some⟩⟩,fun _ w => ?_⟩
  rw [← P.over w 0]
  exact (m _).2.2.res (d.leg w 0).etale

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
