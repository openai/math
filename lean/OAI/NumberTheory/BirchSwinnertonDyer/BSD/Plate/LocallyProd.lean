module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP

/-!
# Zariski locally trivial products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.Plate

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace GeoOps

open Sch

variable {X Y : Sch R}

lemma target_local (u : X ⟶ Y) (P : MorphismProperty Scheme) [IsZariskiLocalAtTarget P]
    (h : ∀ {k} [Field k] {a : R →+* k} (y : Y.pt a),
      ∃ (W Z : Sch R) (j : W ⟶ Y) (v : Z ⟶ W) (f : Z ⟶ X),
        IsOpenImmersion j.scheme.left ∧ y ∈ Set.range (j.app a) ∧
        PtPullback f v u j ∧ P v.scheme.left) :
    P u.scheme.left := by
  have aux (y : Y.scheme.left) :
      ∃ (W : Scheme) (j : W ⟶ Y.scheme.left), IsOpenImmersion j ∧ y ∈ Set.range j ∧
        P (pullback.snd u.scheme.left j) := by
    obtain ⟨_,_,_,y,rfl⟩ := exists_support_field y
    obtain ⟨W,Z,j,v,f,hj,hy,sq,hv⟩ := h y
    refine ⟨_, j.scheme.left, hj, (j.range_app_local y).mp hy,
      (P.cancel_left_of_respectsIso sq.scheme.isoPullback.hom _).mp ?_⟩
    rwa [IsPullback.isoPullback_hom_snd]
  choose W j hj hr hp using aux
  exact IsZariskiLocalAtTarget.of_openCover
    (.mkOfCovers _ W j (fun y => ⟨y,hr y⟩) hj) hp

end GeoOps

namespace QP


variable {X Y Z W : QP R} {a : R →+* S} {b : R →+* T} {k : Type} [Field k] {e : R →+* k}


/-- Zariski locally on the base isomorphic to a product with `Z`. -/
structure LocallyProd (u : X ⟶ Y) (Z : QP R) : Prop where
  chart {k : Type} [Field k] {a : R →+* k} (y : Y.space.pt a) :
    ∃ (W : QP R) (j : W ⟶ Y) (f : W.prod Z ⟶ X),
      IsOpenImmersion j.hom.scheme.left ∧ y ∈ Set.range (j.hom.app a) ∧
      PB f (prodFst W Z) u j

namespace LocallyProd

variable {u : X ⟶ Y}

lemma prop (h : LocallyProd u Z) (P : MorphismProperty Scheme)
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (k : P Z.space.scheme.hom) : P u.hom.scheme.left := by
  apply GeoOps.target_local
  intro _ _ _ y
  obtain ⟨W,j,f,hj,hy,sq⟩ := h.chart y
  exact ⟨_,_,_,_,_,hj,hy,sq,prop_prodFst P k⟩

lemma smooth (h : LocallyProd u Z) : Smooth u.hom.scheme.left :=
  h.prop @Smooth Z.smooth

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

lemma dim (h : LocallyProd u Z) {n : ℕ} (k : Z.Dim n) :
    SmoothOfRelativeDimension n u.hom.scheme.left :=
  h.prop (@SmoothOfRelativeDimension n) k


lemma bc (h : LocallyProd u Z) (a : R →+* S) :
    LocallyProd (u.bc a) (Z.bc a) where
  chart {_} _ {b} y := by
    obtain ⟨W,j,f,hj,hy,sq⟩ := h.chart (a := b.comp a) y
    exact ⟨W.bc a, j.bc a, f.bc a,
      j.prop_bc @IsOpenImmersion hj a, hy, sq.bc a⟩


lemma pb (h : LocallyProd u Z) {A B : QP R} {p : A ⟶ X} {q : A ⟶ B} {v : B ⟶ Y}
    (sq : PB p q u v) : LocallyProd q Z where
  chart y := by
    obtain ⟨W,j,f,hj,hy,t⟩ := h.chart (v.hom.app _ y)
    have s := fiberSmooth j v inferInstance
    let D := fiberProd j v s
    let l : D ⟶ W := fiberFst s
    let i : D ⟶ B := fiberSnd s
    have a : PB l i j v := fiberSquare s
    let r := l.prod (𝟙 Z)
    have b : PB r (prodFst D Z) (prodFst W Z) l :=
      Sch.PtPullback.of (GeoOps.prodHom_left l.hom Z.space).pb.flip
    have w : (r ≫ f) ≫ u = (prodFst D Z ≫ i) ≫ v := by
      rw [Category.assoc, t.comm, ← Category.assoc, b.comm, Category.assoc,
        a.comm, Category.assoc]
    let g := sq.isPullback.lift _ _ w
    refine ⟨D,i,g,a.prop @IsOpenImmersion hj,?_,?_⟩
    · obtain ⟨z,hz⟩ := hy
      obtain ⟨d,-,hd⟩ := a.lift z y hz
      exact ⟨d,hd⟩
    · refine Sch.PtPullback.of <| .of_right ?_
        (congrArg Hom.hom (sq.isPullback.lift_snd _ _ w)) sq.pb
      rw [← comp_hom, sq.isPullback.lift_fst, ← a.w]
      exact b.pb.paste_horiz t.pb


end LocallyProd

lemma PB.reparam {p : W ⟶ X} {q : W ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}
    (h : PB p q u v) {A : QP R} (e : A ≅ W) :
    PB (e.hom ≫ p) (e.hom ≫ q) u v :=
  Sch.PtPullback.of <| h.pb.of_iso ((toSch R).mapIso e.symm) (.refl _) (.refl _) (.refl _)
    (congrArg Hom.hom (e.inv_hom_id_assoc p).symm)
    (congrArg Hom.hom (e.inv_hom_id_assoc q).symm) rfl rfl

lemma LocallyProd.fiber_iso {u : X ⟶ Y} (h : LocallyProd u Z) (e : Z ≅ W) :
    LocallyProd u W where
  chart y := by
    obtain ⟨A,j,f,hj,hy,sq⟩ := h.chart y
    let g : A.prod W ≅ A.prod Z :=
      (prodFunctor R).mapIso (Iso.prod (Iso.refl A) e.symm)
    exact ⟨A,j,g.hom ≫ f,hj,hy,sq.reparam g⟩

lemma locallyProd_fst (X Y : QP R) : LocallyProd (prodFst X Y) Y where
  chart y := by
    refine ⟨X,𝟙 X,𝟙 _,inferInstance,⟨y,rfl⟩,Sch.PtPullback.of ?_⟩
    exact IsPullback.of_horiz_isIso ⟨rfl⟩

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
