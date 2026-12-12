module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.AlgebraicGeometry.ZilberPink.AG.Radicial
import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceNormalization
import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Injective dominant morphism with normal target
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Scheme.pt

variable {X Y : Type} [Var X] [Var Y] {f : X → Y}

private lemma cancel_llp {A B C : Scheme.{0}} (j : A ⟶ B) (g : B ⟶ C)
    [IsDominant j] [_root_.AlgebraicGeometry.IsReduced B] (h : IntegralLLP (j ≫ g)) :
    IntegralLLP g := by
  apply IntegralLLP.mk
  intro Z i hi a e
  obtain ⟨r,hj,hr⟩ := h.lift (a := j ≫ a) (i := i) (b := 𝟙 C) (by simp [e])
  refine ⟨r, ext_of_isDominant_of_isSeparated i (by simp [hr,e]) j ?_, hr⟩
  rwa [← Category.assoc]

lemma Morph.isDominant_iff (hf : Morph f) :
    IsDominant hf.arrow.hom ↔ zcl (range f) = univ := by
  rw [_root_.AlgebraicGeometry.isDominant_iff, DenseRange, dense_iff_closure_eq,
    ← sch_range, closure_sch hf.zk_range, ← sch_zcl, ← sch_univ]
  exact (show _ from ⟨fun h => by
    rw [← zc_zcl.zk.preimage_sch, h, sch_univ, preimage_univ], congrArg sch⟩)

private lemma llp (hf : Morph f) [IsDominant hf.arrow.hom]
    [UniversallyInjective hf.arrow.hom] [IrreducibleSpace (model X).X]
    [_root_.AlgebraicGeometry.IsIntegral (model Y).X]
    (hn : NormalVar Y) : IntegralLLP hf.arrow.hom := by
  let x := genericPoint (model X).X
  let p := (model X).X.ptRes x
  have : IsDominant p.hom := by
    rw [_root_.AlgebraicGeometry.isDominant_iff]
    intro z
    apply (genericPoint_specializes z).mem_closed isClosed_closure
    apply subset_closure
    exact ⟨_,support_ptRes x⟩
  apply cancel_llp p.hom
  let y := hf.arrow.hom.pt p
  have : IsDominant y.hom := inferInstanceAs (IsDominant (p.hom ≫ hf.arrow.hom))
  apply Modularity.LLC.Surface.generic_llp hn y (Modularity.LLC.Surface.generic_support y)
  rw [← Set.range_eq_univ, range_evalOs', ← coe_evalField]
  dsimp [y, p]
  have := (model Y).π.charZero_residueField (hf.arrow.hom x)
  rw [evalField_pt_ptRes]
  exact Set.range_eq_univ.mpr (hf.arrow.hom.surjective_mapRes_of_universallyInjective x)

/-- An injective morphism with Zariski dense image from an irreducible variety
to a normal variety is an open immersion. -/
lemma Morph.openImm_of_normal (hf : Morph f) (hi : Function.Injective f)
    (hd : zcl (range f) = univ) (hx : ZI (univ : Set X)) (hn : NormalVar Y) :
    OpenImm f := by
  have := zi_univ_iff.mp hx
  have := zi_univ_iff.mp (hd ▸ (show ZI (range f) from
    image_univ ▸ hx.image hf).zcl)
  have := isIntegral_of_irreducibleSpace_of_isReduced (model Y).X
  have := hf.universallyInjective hi
  have := hf.isDominant_iff.mpr hd
  have := (IntegralLLP.iff_isIso _).mp (llp hf hn)
  have := LocallyQuasiFinite.of_injective hf.arrow.hom.injective
  refine MorphWith.of_morph hf ?_
  rw [← hf.arrow.hom.toNormalization_fromNormalization]
  infer_instance

lemma Morph.isoMorph_of_normal (hf : Morph f) (hb : Function.Bijective f)
    (hx : ZI (univ : Set X)) (hn : NormalVar Y) :
    IsoMorph f :=
  (hf.openImm_of_normal hb.1 (by rw [hb.2.range_eq,zcl_univ]) hx hn).imm.isoMorph hb.2

end OAI.AlgebraicGeometry.ZilberPink.AG
