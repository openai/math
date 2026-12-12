module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.AlgebraicGeometry.ZilberPink.AG.NormalBC
import OAI.AlgebraicGeometry.ZilberPink.AG.Spaces
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceNormalization

/-!
# Lift to a qbar normalization
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Scheme

private lemma generic_iff {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) : IsDominant f ↔ f (genericPoint X) = genericPoint Y := by
  rw [_root_.AlgebraicGeometry.isDominant_iff, DenseRange, dense_iff_closure_eq]
  have h := (genericPoint_spec X).image f.continuous
  rw [image_univ] at h
  rw [← h, ← (genericPoint_spec Y)]
  rw [← inseparable_iff_closure_eq, inseparable_iff_eq]

private lemma dominates {X Y Z : Scheme.{0}}
    [IrreducibleSpace X] [IrreducibleSpace Y] [IrreducibleSpace Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyQuasiFinite g] (h : IsDominant (f ≫ g)) :
    IsDominant f := by
  rw [generic_iff, Hom.comp_apply] at h
  rw [generic_iff]
  by_contra ne
  have lt : f (genericPoint X) < genericPoint Y := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes _, fun h => ne ((genericPoint_specializes _).antisymm h).eq.symm⟩
  have := g.strictMono_of_locallyQuasiFinite lt
  rw [h] at this
  exact this.not_ge (genericPoint_specializes _)

private lemma lift_generic {X Y : Scheme.{0}} [_root_.AlgebraicGeometry.IsIntegral X]
    [IrreducibleSpace Y] (hn : Modularity.LLC.Surface.IsNormal X)
    (f : X ⟶ Y) [IsDominant f] :
    ∃ g, g ≫ (Y.ptRes (genericPoint Y)).hom.fromNormalization = f := by
  let x := genericPoint X
  let y := genericPoint Y
  have e : f x = y := (generic_iff f).mp inferInstance
  have llp := Modularity.LLC.Surface.generic_llp hn (X.ptRes x)
    (pt.support_ptRes x) (by rw [pt.evalOs'_ptRes]; exact res_surjective x)
  let p := (Y.ptRes y).hom
  have sq : (Sp.map (f.mapRes' x y e) ≫ p.toNormalization) ≫ p.fromNormalization =
      (X.ptRes x).hom ≫ f := by
    rw [Category.assoc, Hom.toNormalization_fromNormalization]
    exact (congrArg pt.hom (f.pt_ptRes' x y e)).symm
  obtain ⟨g,-,hg⟩ := llp.lift sq
  exact ⟨g,hg⟩

variable {X Y : Type} [Var X] [Var Y] [QForm Y] {f : X → Y}

private lemma qzi : ZI (univ : Set Y) ↔ IrreducibleSpace (qmodel Y).X := by
  rw [defined_univ.zi_iff, qsch_univ, irreducibleSpace_def]
  rfl

theorem Morph.factor_normal (hf : Morph f)
    (hi : Function.Injective f) (hd : zcl (range f) = univ)
    (hx : ZI (univ : Set X)) (hn : NormalVar X) :
    ∃ (N : Type) (_ : Var N) (_ : QForm N) (q : N → Y) (g : X → N),
      ZI (univ : Set N) ∧ NormalVar N ∧ QMorph q ∧ MorphWith @IsFinite q ∧
        OpenImm g ∧ zcl (range g) = univ ∧ q ∘ g = f := by
  have hy : ZI (univ : Set Y) := by
    rw [← hd, ← image_univ]
    exact (hx.image hf).zcl
  have := zi_univ_iff.mp hx
  have := zi_univ_iff.mp hy
  have := qzi.mp hy
  have := isIntegral_of_irreducibleSpace_of_isReduced (model X).X
  have := hf.isDominant_iff.mpr hd
  let y := genericPoint (qmodel Y).X
  let p := ((qmodel Y).X.ptRes y).hom
  have fin := p.finite_fromNormalization (qmodel Y).π
    (((qmodel Y).π.fpAt y).essFiniteType_res)
  have : IsSFT p.fromNormalization := ⟨⟩
  let B : SchFT qbar := .mk _ (p.fromNormalization ≫ (qmodel Y).π)
  have : _root_.AlgebraicGeometry.IsIntegral B.X :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsIntegral p.normalization)
  let N := QSpace B
  have zir : ZI (univ : Set N) := qzi.mpr (inferInstanceAs (IrreducibleSpace B.X))
  have nor : NormalVar N := normalVar_of_qform p.normal_normalization
  let a : qmodel N ⟶ qmodel Y := ⟨p.fromNormalization,rfl⟩
  have hq := qmorph_qonPts a
  have pb := hq.comm.pb
  rw [arrow_qonPts] at pb
  have fin' := MorphismProperty.of_isPullback (P := @IsFinite) pb fin
  obtain ⟨k,hk⟩ := lift_generic hn (hf.arrow.hom ≫ (qcart Y).hom)
  obtain ⟨l,-,e⟩ := pb.exists_lift k _ hk
  let b : model X ⟶ model N := ⟨l, by
    rw [← hq.morph.arrow.over, ← Category.assoc, e, hf.arrow.over]⟩
  have eq : qonPts a ∘ onPts b = f := by
    ext
    simp only [Function.comp_apply]
    rw [← hq.morph.onPts_arrow, ← onPts_comp, show _ ≫ _ = hf.arrow from SFT.Hom.ext e,
      hf.onPts_arrow]
  have := zi_univ_iff.mp zir
  have dense : zcl (range (onPts b)) = univ := by
    rw [← (morph_onPts b).isDominant_iff, arrow_onPts]
    exact dominates l hq.morph.arrow.hom (by rw [e]; infer_instance)
  rw [← eq] at hi
  exact ⟨N,inferInstance,inferInstance,_,_,zir,nor,hq,.of_morph _ fin',
    (morph_onPts b).openImm_of_normal hi.of_comp dense hx nor,dense,eq⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
